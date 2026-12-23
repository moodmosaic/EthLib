import Property.Execution.Range
import EthLib.Execution.Network.Snap
import EthLib.Execution.Network.SnapRange

/-!
# The account range that a node serves, against a model from snap.md

`servesAccountRange` judges an AccountRange answer for its GetAccountRange request.

The model here is written from the two sections of snap.md, on the numbers of the hashes.

The states are small, so every rule is decided by a plain search.

The proof of an answer is left to the range check of the requester, which runs here too.
-/

open Hedgehog Support EthLib EthLib.Base
open EthLib.Serialization.Rlp
open EthLib.Execution.Trie
open EthLib.Execution.Network
open EthLib.Cryptography.Hash.Keccak (keccak256)

namespace ExecutionProperty

/-- An account of a state: the hash of its address, and its four fields. -/
structure ServedAccount where
  /-- The hash of the address, 32 bytes. -/
  hash : RangeKey
  /-- The nonce. -/
  nonce : Nat
  /-- The balance. -/
  balance : Nat
  /-- The storage root, or none for the root of the empty trie. -/
  storageRoot : Option ByteArray
  /-- The code hash, or none for the hash of empty code. -/
  codeHash : Option ByteArray

/-- The bytes of a number, the first the most significant, with no leading zero. -/
def minimalBytes (n : Nat) : ByteArray := bytesOf ((natKey n).data.toList.dropWhile (· == 0))

/-- The root of the empty trie and the hash of empty code, as snap.md gives them. -/
def emptyRootBytes : ByteArray :=
  (unhex? "56e81f171bcc55a6ff8345e692c0f86e5b48e01b996cadc001622fb5e363b421").getD .empty

/-- The hash of empty code. -/
def emptyCodeBytes : ByteArray :=
  (unhex? "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470").getD .empty

/-- The body of an account in slim form, written here from the section "Data format" of snap.md.

The root of the empty trie and the hash of empty code are the empty byte string. -/
def ServedAccount.slim (a : ServedAccount) : Item :=
  .list [.bytes (minimalBytes a.nonce), .bytes (minimalBytes a.balance),
    .bytes (a.storageRoot.getD .empty), .bytes (a.codeHash.getD .empty)]

/-- The value of an account in the state trie: the RLP of its four fields in full. -/
def ServedAccount.full (a : ServedAccount) : ByteArray :=
  enc (.list [.bytes (minimalBytes a.nonce), .bytes (minimalBytes a.balance),
    .bytes (a.storageRoot.getD emptyRootBytes), .bytes (a.codeHash.getD emptyCodeBytes)])

/-- An account as an entry of an AccountRange answer. -/
def ServedAccount.entry (a : ServedAccount) : RangeEntry Item := ⟨hashOf a.hash, a.slim⟩

/-- An account as a report shows it. -/
def ServedAccount.text (a : ServedAccount) : String := s!"{hex a.hash}:{hex (enc a.slim)}"

/-- The fields of an account: small or large numbers, with or without storage and code. -/
def genServedAccount (hash : RangeKey) : Gen ServedAccount := do
  let nonce ← Gen.frequency [(2, pure 0), (2, Gen.nat (.constant 1 300)), (1, pure (2 ^ 64 - 1))]
  let balance ← Gen.frequency [(1, pure 0), (2, Gen.nat (.constant 1 127)),
    (2, genNatBits 256)]
  let storageRoot ← Gen.frequency [(1, pure none), (1, some <$> genBytesN 32)]
  let codeHash ← Gen.frequency [(1, pure none), (1, some <$> genBytesN 32)]
  pure ⟨hash, nonce, balance, storageRoot, codeHash⟩

/-- A state: accounts of distinct hashes of one style, by increasing hash. -/
def genServedState : Gen (RangeStyle × List ServedAccount) := do
  let style ← genRangeStyle
  let keys ← Gen.frequency [(1, pure []), (2, Gen.list (.constant 1 2) (genRangeKey style)),
    (8, Gen.list (.linear 2 12) (genRangeKey style))]
  let distinct := (sortedEntries (keys.map fun key => (key, ByteArray.empty))).map Prod.fst
  pure (style, ← distinct.mapM genServedAccount)

/-- What is done to the answer of an honest node. -/
inductive AnswerChange where
  /-- Nothing. -/
  | none
  /-- An account is left out. -/
  | drop (index : Nat)
  /-- The body of an account is changed. -/
  | body (index : Nat)
  /-- The account before the starting hash comes first. -/
  | before
  /-- The next account of the state is added at the end. -/
  | more
  /-- An account that the state does not hold is added. -/
  | stranger (hash : RangeKey)
  /-- Two accounts change places. -/
  | swap (index : Nat)
  /-- An account is written twice. -/
  | twice (index : Nat)
  /-- No account at all. -/
  | clear
  /-- The accounts up to the limit hash, and the two after it. -/
  | twoPast
  deriving Repr

/-- The kind of a change of an answer. -/
def AnswerChange.kind : AnswerChange → String
  | .none => "none"
  | .drop _ => "an account left out"
  | .body _ => "a body changed"
  | .before => "the account before the starting hash"
  | .more => "the next account added"
  | .stranger _ => "an account of no state"
  | .swap _ => "two accounts swapped"
  | .twice _ => "an account twice"
  | .clear => "no account"
  | .twoPast => "two accounts past the limit hash"

/-- A GetAccountRange request against a state, and an answer to it. -/
structure ServeCase where
  /-- The accounts of the state, by increasing hash. -/
  state : List ServedAccount
  /-- Whether the node has the state of the root that the request names. -/
  hasState : Bool
  /-- The starting hash. -/
  start : RangeKey
  /-- The limit hash. -/
  limit : RangeKey
  /-- The soft limit of the answer, in bytes. -/
  responseBytes : Nat
  /-- What is done to the answer. -/
  change : AnswerChange

instance : Repr ServeCase where
  reprPrec c _ := s!"state {" ".intercalate (c.state.map (·.text))} hasState {c.hasState} \
    start {hex c.start} limit {hex c.limit} bytes {c.responseBytes} change {reprStr c.change}"

/-- The accounts of a state from a starting hash on, by a plain search. -/
def fromStart (state : List ServedAccount) (start : RangeKey) : List ServedAccount :=
  state.filter fun account => keyNat start ≤ keyNat account.hash

/-- The answer of a node that follows snap.md, as go-ethereum serves it.

It sends the accounts from the starting hash on, in order.

It stops after the account that reaches the soft limit in bytes, or the limit hash.

So it sends one account at least when any lies from the starting hash on.

The size of an account is taken as its hash and its body. -/
def honestAnswer (state : List ServedAccount) (start limit : RangeKey) (responseBytes : Nat) :
    List ServedAccount :=
  let step (acc : List ServedAccount × Nat × Bool) (account : ServedAccount) :=
    let (sent, size, stopped) := acc
    if stopped then acc
    else
      let size := size + 32 + (enc account.slim).size
      (sent ++ [account], size,
        responseBytes ≤ size || keyNat limit ≤ keyNat account.hash)
  ((fromStart state start).foldl step ([], 0, false)).1

/-- The rule of snap.md that an answer breaks, or none.

- Without the state of the root, the node returns an empty reply.
- The accounts are consecutive accounts of the trie, from the starting hash on.
- The node returns one account at least, when any lies from the starting hash on.
- The limit hash is the hash after which the node stops: one account past it at most.

The text asks for the account past the limit hash only when none lies before it.

It is silent on that account after others, which go-ethereum sends; the model lets it pass. -/
def brokenRule (c : ServeCase) (accounts : List (RangeKey × Item)) (proofSent : Bool) :
    Option String :=
  if !c.hasState then
    if accounts.isEmpty ∧ !proofSent then none else some "no state: not the empty reply"
  else
    let wanted := (fromStart c.state c.start).map fun account => (account.hash, account.slim)
    let consecutive := accounts.length ≤ wanted.length &&
      (accounts.zip wanted).all fun (a, b) => a.1.data == b.1.data && a.2 == b.2
    let past := (accounts.filter fun (hash, _) => keyNat c.limit < keyNat hash).length
    if !consecutive then some "not the consecutive accounts from the starting hash"
    else if accounts.isEmpty ∧ !wanted.isEmpty then some "no account"
    else if 1 < past then some "two accounts past the limit hash"
    else none

/-- A request against a state, and an answer: mostly the honest one, or one change of it. -/
def genServeCase : Gen ServeCase := do
  let (style, state) ← genServedState
  let hasState ← Gen.frequency [(6, pure true), (1, pure false)]
  let start ← Gen.frequency [(3, genStart style (state.map fun a => (a.hash, .empty))),
    (1, pure (natKey 0))]
  -- The limit: the end of the key space, a key, a key beside one, or the start itself.
  let limit ← Gen.frequency [(2, pure (natKey (2 ^ 256 - 1))),
    (5, genStart style (state.map fun a => (a.hash, .empty))), (1, pure start)]
  let responseBytes ← Gen.frequency [(1, pure 0), (3, Gen.nat (.constant 1 400)),
    (3, pure 1000000)]
  let index := Gen.nat (.constant 0 11)
  let change ← Gen.frequency [(8, pure AnswerChange.none), (1, AnswerChange.drop <$> index),
    (1, AnswerChange.body <$> index), (1, pure .before), (2, pure .more),
    (1, AnswerChange.stranger <$> genRangeKey style), (1, AnswerChange.swap <$> index),
    (1, AnswerChange.twice <$> index), (1, pure .clear), (1, pure .twoPast)]
  pure ⟨state, hasState, start, limit, responseBytes, change⟩

/-- The accounts that a case answers with: the honest answer, changed. -/
def ServeCase.answer (c : ServeCase) : List (RangeKey × Item) :=
  let honest := if c.hasState then honestAnswer c.state c.start c.limit c.responseBytes
    -- A node without the state that answers all the same sends what it would with the state.
    else if c.change matches .none then []
    else honestAnswer c.state c.start c.limit c.responseBytes
  let sent := honest.map fun account => (account.hash, account.slim)
  let at_ (index : Nat) : Nat := index % max 1 sent.length
  match c.change with
  | .none => sent
  | .drop index => sent.eraseIdx (at_ index)
  | .body index => sent.modify (at_ index) fun (hash, _) =>
      (hash, .list [.bytes ⟨#[1]⟩, .bytes ⟨#[2]⟩, .bytes .empty, .bytes .empty])
  | .before =>
    match (c.state.filter fun a => keyNat a.hash < keyNat c.start).getLast? with
    | some account => (account.hash, account.slim) :: sent
    | none => sent
  | .more =>
    match (fromStart c.state c.start).drop sent.length with
    | account :: _ => sent ++ [(account.hash, account.slim)]
    | [] => sent
  | .stranger hash =>
    let entry : RangeKey × Item := (hash, .list [.bytes .empty, .bytes ⟨#[9]⟩, .bytes .empty,
      .bytes .empty])
    ((sent ++ [entry]).toArray.qsort fun a b => keyNat a.1 < keyNat b.1).toList
  | .swap index =>
    let i := at_ index
    match sent[i]?, sent[i + 1]? with
    | some a, some b => (sent.set i b).set (i + 1) a
    | _, _ => sent.reverse
  | .twice index =>
    let i := at_ index
    sent.take (i + 1) ++ sent.drop i
  | .clear => []
  | .twoPast =>
    let wanted := fromStart c.state c.start
    ((wanted.filter fun a => keyNat a.hash ≤ keyNat c.limit) ++
      (wanted.filter fun a => keyNat c.limit < keyNat a.hash).take 2).map fun account =>
        (account.hash, account.slim)

/-- An AccountRange answer passes the rule of EthLib exactly when it breaks no rule of snap.md.

The state holds up to 12 accounts, and the node has it or not.

The request names a starting hash, a limit hash and a soft limit in bytes.

The honest answer is the one of a node that stops at the soft limit or at the limit hash.

The answer is then changed: an account left out, changed, added, moved or doubled, or none.

The model reads snap.md on the numbers of the hashes, and the two verdicts are equal.

An honest answer comes with the proof that snap.md asks for, built by py-trie.

The range check of the requester accepts it, and says whether an account follows. -/
def accountRangeServed (oracle : Oracle) : Property IO := propertyM do
  let c ← forAll genServeCase
  let proofSent ← forAll Gen.bool
  pure do
    let words := c.state.map fun account => pairWord (account.hash, account.full)
    let rootAnswer ← oracle.ask (["trieproof", hex c.start] ++ words)
    let some rootBytes := unhex? ((rootAnswer.splitOn " ").headD "") | failWith "no root"
    let stateRoot := hashOf rootBytes
    -- The node has the state of one root, and the request names it or another.
    let accountsAt : AccountsByRoot := fun root =>
      if root = stateRoot then some (c.state.map (·.entry)) else none
    let asked := if c.hasState then stateRoot else hashOf (natKey 1)
    let accounts := c.answer
    let entries := accounts.map fun (hash, body) => (⟨hashOf hash, body⟩ : RangeEntry Item)
    -- The proof of snap.md: the starting hash and the last account, or none for the whole state.
    let wholeState := keyNat c.start = 0 ∧ accounts.length = c.state.length
    let lastNodes ← match accounts.getLast? with
      | some (hash, _) => nodesOf <$> oracle.ask (["trieproof", hex hash] ++ words)
      | none => pure []
    let proof := if !proofSent ∨ wholeState ∨ !c.hasState then []
      else nodesOf rootAnswer ++ lastNodes
    let anyProof : List ByteArray := if proofSent then [⟨#[0x80]⟩] else []
    let verdict := brokenRule c accounts (if c.hasState then !proof.isEmpty else proofSent)
    let served := servesAccountRange accountsAt asked (hashOf c.start) (hashOf c.limit) entries
      (if c.hasState then proof else anyProof)
    annotate s!"answer: {" ".intercalate (accounts.map fun (h, b) => s!"{hex h}:{hex (enc b)}")}"
    annotate s!"the model: {verdict.getD "serves"}; EthLib: {served}"
    let wanted := fromStart c.state c.start
    let inside := wanted.filter fun a => keyNat a.hash ≤ keyNat c.limit
    label s!"change: {c.change.kind}"
    label s!"the model: {verdict.getD "serves"}"
    coverMin 20 "the answer passes" verdict.isNone
    coverMin 1 "the node has no state, and sends the empty reply" (!c.hasState && verdict.isNone)
    coverMin 3 "the node has no state, and answers all the same" (!c.hasState && verdict.isSome)
    coverMin 2 "the answer stops at the soft limit" (verdict.isNone && c.hasState &&
      !accounts.isEmpty && accounts.length < inside.length)
    coverMin 3 "no account between the two hashes, and the first one past the limit hash"
      (verdict.isNone && c.hasState && inside.isEmpty && accounts.length = 1)
    coverMin 1 "an account past the limit hash after others" (verdict.isNone && c.hasState &&
      !inside.isEmpty && accounts.length = inside.length + 1)
    coverMin 1 "refused: two accounts past the limit hash"
      (verdict == some "two accounts past the limit hash")
    coverMin 5 "refused: not the consecutive accounts from the starting hash"
      (verdict == some "not the consecutive accounts from the starting hash")
    coverMin 2 "refused: no account" (verdict == some "no account")
    coverMin 3 "no account from the starting hash on, and none sent" (verdict.isNone &&
      c.hasState && wanted.isEmpty && !c.state.isEmpty)
    coverMin 3 "the starting hash is past the limit hash" (c.hasState &&
      keyNat c.limit < keyNat c.start && !wanted.isEmpty)
    coverMin 3 "the limit hash is the hash of an account" (c.hasState &&
      c.state.any (·.hash.data == c.limit.data))
    coverMin 5 "the starting hash is the hash of an account" (c.hasState &&
      c.state.any (·.hash.data == c.start.data))
    coverMin 3 "the whole state, with no proof" (verdict.isNone && c.hasState && wholeState &&
      !c.state.isEmpty)
    served === verdict.isNone
    -- The requester: an answer that passes, with its proof, is a true range of the state trie.
    if verdict.isNone ∧ c.hasState ∧ (proofSent ∨ wholeState) then
      let follows := match accounts.getLast? with
        | some (hash, _) => c.state.any fun a => keyNat hash < keyNat a.hash
        | none => false
      let result := verifyAccountRange stateRoot (hashOf c.start) entries proof
      annotate s!"the range check: {repr result}"
      -- No account and no proof reads as the reply of a node without the state.
      let expected : RangeAnswer := if accounts.isEmpty ∧ proof.isEmpty then .noState
        else if follows then .more else .toEnd
      match result with
      | .ok answer => answer === expected
      | .error _ => failWith "the range check refuses the answer of an honest node"

end ExecutionProperty
