import Property.Execution.ForgedRange

/-!
# One trie, two checks

`verifyRange` and `verifyProof` each say what the trie of a root holds, from its nodes.

Here both read the same nodes, and each answer is held to the other, with no model between them.

The proof of one key is the nodes that `verifyProof` asks for by their hashes, one after another.

The tries are those that Appendix D builds, and those with one or two nodes that it never builds.
-/

open Hedgehog Support EthLib EthLib.Base
open EthLib.Serialization.Rlp
open EthLib.Execution.Trie
open EthLib.Cryptography.Hash.Keccak (keccak256)

namespace ExecutionProperty

/-- What the check of one key says of a key, given each node that it asks for.

A range proof is a set of nodes, and the proof of one key is the nodes of its path in order.

The check names the hash of the node that it misses, and the node of that hash is added.

So no reader of nodes stands between the two checks. -/
def askKey (nodes : List (Hash32 × ByteArray)) (rootHash : Hash32) (key : ByteArray) :
    Nat → List ByteArray → Except ProofError (Option ByteArray)
  | 0, proof => verifyProof keccak256 rootHash false key proof
  | fuel + 1, proof =>
    match verifyProof keccak256 rootHash false key proof with
    | .error (.missingNode (some digest)) =>
      match nodes.find? fun (hash, _) => hash.toArray == digest.data with
      | some (_, encoded) => askKey nodes rootHash key fuel (proof ++ [encoded])
      | none => .error (.missingNode (some digest))
    | result => result

/-- What the check of one key says, as a report shows it. -/
def readingText (reading : Except ProofError (Option ByteArray)) : String :=
  match reading with
  | .ok (some value) => s!"the value {hex value}"
  | .ok none => "no value"
  | .error error => s!"a refusal, {errorName error}"

/-- What is done to the claim that the proofs of the keys show. -/
inductive ShownChange where
  /-- Nothing: the claim holds each key that its proof shows, with the value shown. -/
  | none
  /-- An entry is left out. -/
  | drop (index : Nat)
  /-- A value is changed. -/
  | value (index : Nat)
  /-- A key whose proof shows no value is added. -/
  | fake (index : Nat)
  deriving Repr

/-- One node to reshape: the reshaping, the key, the node on its path, and the free slot. -/
abbrev ReshapeChoice := Reshape × Nat × Nat × Nat

/-- A reshaping, with the key, the node and the slot that it takes.

Half the draws empty a leaf, and the six other reshapings share the rest. -/
def genReshapeChoice : Gen ReshapeChoice :=
  let kind := Gen.frequency [(6, pure Reshape.emptyLeaf), (6, Gen.element [.leafUnderExtension,
    .sparseBranch, .splitExtension, .otherHold, .branchValue, .stranger])]
  Gen.zip kind (Gen.zip (Gen.nat (.constant 0 40))
    (Gen.zip (Gen.nat (.constant 0 40)) (Gen.nat (.constant 0 15))))

/-- The keys of a list, each once, in increasing order. -/
def distinctKeys (keys : List RangeKey) : List RangeKey :=
  (sortedEntries (keys.map fun key => (key, ByteArray.empty))).map Prod.fst

/-- The range check and the check of one key say the same of one trie, from the same nodes.

The trie is the one that Appendix D builds for some entries, written node by node here.

No node, one node or two are then reshaped into nodes that Appendix D never builds:

- A leaf with an empty value, which sets no key.
- A leaf under an extension, or under a branch of one child.
- An extension cut in two, or a child held the other way from its size.
- A branch with a value, or an item that is no node in a free slot of a branch.

Both checks get every node of that trie, and no other word about it.

The check of one key reads every key of the trie, the start and the two ends of the key space.

It also reads the neighbours of the start, of a reshaped key and of the last entry.

A few more keys share a prefix with a key of the trie, with one nibble repeated after it.

The claim holds the first keys from a start on that those proofs show, each with the value shown.

Now and then an entry is then left out, a value changed, or a key with no value added.

The check of one key refuses exactly the keys whose path enters a node out of shape.

A leaf with an empty value and a branch with a value are apart: it reads both, as no key.

When the range check accepts the claim:

- The proof of each entry shows the value of the entry.
- The proof of each other key between the two ends shows no value, and none is refused.
- With no key after the range, the proof of each later key shows no value, and none is refused.
- With a key after the range, the proof of a later key shows a value.
  A node out of shape after the last end is the exception: the range check opens no node there.
  For a leaf with an empty value that exception is a finding, which `emptyLeafAfter` holds.

A claim that the proof of each key shows is refused only over a node out of shape that is read:

- Between the two ends, where the range check builds each subtree from the entries.
- On the path of an end, except a leaf with an empty value, which is read as no key there. -/
def twoChecks : Property IO := propertyM do
  let c ← forAll genRangeCase
  let reshapes ← forAll (Gen.frequency [(2, pure []),
    (5, Gen.list (.constant 1 1) genReshapeChoice),
    (2, Gen.list (.constant 2 2) genReshapeChoice)])
  let prefixLength ← forAll (Gen.frequency [(2, Gen.nat (.constant 0 6)),
    (1, Gen.nat (.constant 58 63))])
  let startAt ← forAll (Gen.nat (.constant 0 11))
  let count ← forAll (Gen.frequency [(5, pure 100), (2, pure 1), (3, Gen.nat (.constant 1 20)),
    (1, pure 0)])
  let index := Gen.nat (.constant 0 40)
  let change ← forAll (Gen.frequency [(8, pure ShownChange.none), (1, ShownChange.drop <$> index),
    (1, ShownChange.value <$> index), (1, ShownChange.fake <$> index)])
  let drawn ← forAll (Gen.list (.constant 0 3) (Gen.zip index (Gen.zip (Gen.nat (.constant 0 63))
    (Gen.nat (.constant 0 15)))))
  pure do
    let trie : Trie := ⟨false, c.trie⟩
    let .ok rootHash := root keccak256 trie | failWith "no root"
    let built := builtNode (c.trie.map fun (key, value) => (nibblesOf key, value)) 0
    -- The writer here builds the trie of EthLib.
    hexV (keccak256 built.encoding) === hexV rootHash
    let keyAt (at_ : Nat) : RangeKey :=
      (c.trie[at_ % max 1 c.trie.length]?.map Prod.fst).getD (natKey 0)
    -- Each reshaping takes one of the nodes on the path of its key that it fits.
    --
    -- A second node on the path of the first, or below it, could put the first back in shape.
    --
    -- So the second is kept only when neither lies on the path of the other.
    let (forged, mets) := reshapes.foldl (fun (state : Forged × List (Reshape × List Nibble))
        (kind, target, choice, slot) =>
      let (node, mets) := state
      let path := nibblesOf (keyAt target)
      let fits := (List.range 12).filter fun depth =>
        (reshapeAt kind node path [] depth slot).2.isSome
      match fits[choice % max 1 fits.length]? with
      | some depth =>
        match reshapeAt kind node path [] depth slot with
        | (reshaped, some pre) =>
          if mets.any fun (_, other) => other.isPrefixOf pre || pre.isPrefixOf other then state
          else (reshaped, mets ++ [(kind, pre)])
        | _ => state
      | none => state) (built, [])
    -- The nodes that both checks get: every node of the trie that its parent holds by hash.
    let encodings := forged.encoding :: forged.hashedBelow
    let forgedRoot := keccak256 forged.encoding
    let nodes := encodings.map fun encoded => (keccak256 encoded, encoded)
    let read (key : RangeKey) : Except ProofError (Option ByteArray) :=
      askKey nodes forgedRoot key 70 []
    let target := keyAt ((reshapes.head?.map fun choice => choice.2.1).getD 0)
    let filled (path : List Nibble) (fill : Nat) : RangeKey :=
      bytesOf (packPairs (path.map (·.val) ++ List.replicate (64 - path.length) (fill % 16)))
    let padded (key : RangeKey) (kept fill : Nat) : RangeKey :=
      filled ((nibblesOf key).take kept) fill
    let near (key : RangeKey) : List RangeKey :=
      [natKey (keyNat key - 1), natKey (keyNat key + 1)]
    -- The start: beside the first reshaped key, at that key, at zero, or the one of the case.
    --
    -- Or the first key under the first node out of shape, or the first key past that node.
    let firstMet := mets.head?.map Prod.snd
    let start := if startAt = 0 then padded target (prefixLength + 1) 0x0
      else if startAt = 1 then padded target (prefixLength + 1) 0xf
      else if startAt ≤ 4 then natKey 0 else if startAt = 5 then target
      else if startAt = 6 then natKey (keyNat target + 1)
      else if startAt = 7 then (firstMet.map (filled · 0x0)).getD c.start
      else if startAt = 8 then
        (firstMet.map fun pre => natKey (keyNat (filled pre 0xf) + 1)).getD c.start
      else c.start
    -- The keys that the check of one key reads.
    let asked := distinctKeys (c.trie.map Prod.fst ++ [start, target, natKey 0,
      natKey (2 ^ 256 - 1)] ++ near start ++ near target ++
      drawn.map fun (at_, kept, fill) => padded (keyAt at_) kept fill)
    let shown := asked.map fun key => (key, read key)
    -- The claim: the first keys from the start on whose proofs show a value, with those values.
    let honest := (shown.filterMap fun (key, reading) =>
      match reading with
      | .ok (some value) => if keyNat start ≤ keyNat key then some (key, value) else none
      | _ => none).take count
    let at_ (place : Nat) : Nat := place % max 1 honest.length
    let entries := match change with
      | .none => honest
      | .drop place => honest.eraseIdx (at_ place)
      | .value place => honest.modify (at_ place) fun (key, value) => (key, value ++ ⟨#[1]⟩)
      | .fake place =>
        let free := shown.filter fun (key, reading) =>
          keyNat start ≤ keyNat key && !(reading matches .ok (some _))
        match free[place % max 1 free.length]? with
        | some (key, _) => sortedEntries (honest ++ [(key, ⟨#[7]⟩)])
        | none => honest
    let last := entries.getLast?.map fun (key, _) => keyNat key
    -- The neighbours of the last entry are read too.
    let beside := match entries.getLast? with
      | some (key, _) => (distinctKeys (near key)).filter fun (other : RangeKey) =>
          !asked.any (·.data == other.data)
      | none => []
    let shown := shown ++ beside.map fun key => (key, read key)
    let result := verifyRange keccak256 forgedRoot (hashOf start)
      (entries.map fun (key, value) => (hashOf key, value)) encodings
    annotate s!"trie: {forged.text}"
    let metText := mets.map fun (kind, pre) => kind.name ++ " at " ++ nibblesText pre
    annotate s!"out of shape: {", ".intercalate metText}"
    annotate s!"claim: start {hex start} entries {showWrites entries}"
    annotate s!"EthLib: {repr result}"
    -- The keys between the two ends whose proof does not show what the claim says.
    let inRange (key : RangeKey) : Bool :=
      keyNat start ≤ keyNat key && last.all (keyNat key ≤ ·)
    let against := shown.filter fun (key, reading) => inRange key &&
      match entries.find? (·.1.data == key.data), reading with
      | some (_, value), .ok (some found) => found.data != value.data
      | some _, _ => true
      | none, .ok none => false
      | none, _ => true
    let agrees := against.isEmpty
    -- The keys after the last entry, and what their proofs show.
    let later := shown.filter fun (key, _) => last.any (· < keyNat key)
    let valueAfter := later.any fun (_, reading) => reading matches .ok (some _)
    let notAbsentAfter := later.filter fun (_, reading) => !(reading matches .ok none)
    -- Where each node out of shape lies against the range.
    let places := mets.map fun (kind, pre) => (kind, placeByRange (keyNat start) last pre)
    let isRead := places.any fun (kind, place) =>
      place == "between the ends" || (place == "on an end" && kind != .emptyLeaf)
    let outOfShapeAfter := places.any fun (_, place) => place == "after the last key"
    -- The keys whose path enters a node out of shape that the check of one key cannot read.
    let unreadable (key : RangeKey) : Bool := mets.any fun (kind, pre) =>
      kind != .emptyLeaf && kind != .branchValue && pre.isPrefixOf (nibblesOf key)
    let refused := shown.filter fun (_, reading) => !reading.toOption.isSome
    let accepted := result.toOption.isSome
    let more := result.toOption == some true
    -- Coverage: the tries, the claims, and where the nodes out of shape lie.
    coverMin 10 "the trie is in shape" mets.isEmpty
    coverMin 2 "two nodes are out of shape" (mets.length = 2)
    classify "the trie holds no key" c.trie.isEmpty
    for kind in [Reshape.leafUnderExtension, .sparseBranch, .splitExtension, .otherHold,
        .emptyLeaf, .branchValue, .stranger] do
      classify s!"out of shape: {kind.name}" (mets.any (·.1 == kind))
    for place in ["on an end", "between the ends", "before the start", "after the last key"] do
      coverMin 1 s!"a leaf with an empty value, {place}" (places.contains (.emptyLeaf, place))
      classify s!"a branch with a value, {place}" (places.contains (.branchValue, place))
      classify s!"an item that is no node, {place}" (places.contains (.stranger, place))
    coverMin 2 "a leaf with an empty value on an end, and no entry"
      (places.contains (.emptyLeaf, "on an end") && entries.isEmpty)
    coverMin 2 "a leaf with an empty value on an end, and entries"
      (places.contains (.emptyLeaf, "on an end") && !entries.isEmpty)
    let changed := showWrites entries != showWrites honest
    label (match changed, change with
      | true, .drop _ => "claim: an entry left out"
      | true, .value _ => "claim: a value changed"
      | true, .fake _ => "claim: a key with no value added"
      | _, _ =>
        if entries.isEmpty then "claim: no entry" else "claim: the keys that the proofs show")
    coverMin 20 "the proofs show the claim" agrees
    coverMin 12 "the proofs do not show the claim" !agrees
    coverMin 6 "the proof of a key under a node out of shape is refused" !refused.isEmpty
    -- Coverage: the answers of the two checks, side by side.
    coverMin 17 "accepted, and the proofs show the claim" (accepted && agrees)
    coverMin 6 "accepted, no key follows, and no later key has a value"
      (accepted && !more && !later.isEmpty)
    coverMin 2 "accepted, a key follows, and a later key has a value" (more && valueAfter)
    classify "accepted, a key follows, and no later key has a value" (more && !valueAfter)
    coverMin 4 "accepted over a leaf with an empty value on an end"
      (accepted && places.contains (.emptyLeaf, "on an end"))
    coverMin 9 "accepted over a node out of shape that the range check does not read"
      (accepted && !mets.isEmpty && !isRead)
    coverMin 12 "refused, and the proofs do not show the claim" (!accepted && !agrees)
    coverMin 2 "refused though the proofs show the claim: a node out of shape is read"
      (!accepted && agrees)
    if more && !valueAfter then
      for (kind, place) in places do
        if place == "after the last key" then
          label s!"a key follows by the range check alone: {kind.name}"
    if !accepted && agrees then
      for (kind, place) in places do
        if place == "between the ends" || (place == "on an end" && kind != .emptyLeaf) then
          label s!"refused though the proofs show the claim: {kind.name}, {place}"
    label (match result with
      | .ok true => "EthLib: accepts, a key follows"
      | .ok false => "EthLib: accepts"
      | .error (.proof inner) => s!"EthLib: refuses, proof, {errorName inner}"
      | .error error => s!"EthLib: refuses, {errorName error}")
    -- The check of one key refuses a key exactly under a node out of shape that it cannot read.
    for (key, reading) in shown do
      if unreadable key && reading.toOption.isSome then
        failWith s!"the proof of {hex key} under a node out of shape shows {readingText reading}"
      if !unreadable key && !reading.toOption.isSome then
        failWith s!"the proof of {hex key} under no node out of shape shows \
          {readingText reading}"
    match result with
    | .ok follows =>
      -- An accepted range holds what the proof of each key between its ends shows.
      if let some (key, reading) := against.head? then
        failWith s!"the range is accepted, and the proof of {hex key} shows {readingText reading}"
      if follows then
        -- A key follows: the proof of a later key shows a value, or a node out of shape is there.
        if !valueAfter && !outOfShapeAfter then
          failWith "a key follows the range, and the proof of no later key shows a value"
      -- No key follows: the proof of each later key shows no value.
      else if let some (key, reading) := notAbsentAfter.head? then
        failWith s!"no key follows the range, and the proof of {hex key} shows \
          {readingText reading}"
    | .error error =>
      -- A claim that the proofs show is refused only over a node out of shape that is read.
      if agrees && !isRead then
        failWith s!"the range check refuses a range that the proof of each key shows: \
          {errorName error}"

/-- A leaf with an empty value after the last end is no key after the range: this fails.

The trie holds two keys, and the leaf of the second is then written with an empty value.

The two keys part at their first byte, or at their last one after 31 bytes that they share.

The check of one key shows the first key with its value, and no value for any later key.

So the range from zero with the first key as its one entry is true, and no key follows it.

`verifyRange` accepts that range, and says that a key follows.

The leaf is held by its hash, or it lies inside a branch that the range check decodes. -/
def emptyLeafAfter : Property IO := propertyM do
  let stem ← forAllWith hex (genBytesN 31)
  let low ← forAll (Gen.nat (.constant 0 254))
  let high ← forAll (Gen.nat (.constant (low + 1) 255))
  let deep ← forAll Gen.bool
  let value ← forAllWith hex genRangeValue
  pure do
    let keyOf (byte : Nat) : RangeKey :=
      if deep then stem ++ ⟨#[UInt8.ofNat byte]⟩ else ⟨#[UInt8.ofNat byte]⟩ ++ stem
    let (first, second) := (keyOf low, keyOf high)
    let built := builtNode [(nibblesOf first, value), (nibblesOf second, value)] 0
    let path := nibblesOf second
    -- The leaf of the second key, wherever its path ends, gets the empty value.
    let some depth := (List.range 12).find? fun depth =>
        (reshapeAt .emptyLeaf built path [] depth).2.isSome
      | failWith "the path of the second key ends at no leaf"
    let (forged, met) := reshapeAt .emptyLeaf built path [] depth
    let leaf := Forged.leaf (path.drop (met.getD []).length) .empty
    let encodings := forged.encoding :: forged.hashedBelow
    let forgedRoot := keccak256 forged.encoding
    let nodes := encodings.map fun encoded => (keccak256 encoded, encoded)
    annotate s!"trie: {forged.text}"
    annotate s!"nodes: {" ".intercalate (encodings.map hex)}"
    coverMin 15 "the leaf is held by its hash" (leaf.isHashed .canonical)
    coverMin 15 "the leaf lies inside a branch on the path of the last end"
      (!leaf.isHashed .canonical)
    -- What the check of one key shows: the first key, and nothing after it.
    proofAnswer (askKey nodes forgedRoot first 70 []) === hex value
    for later in [second, natKey (keyNat first + 1), natKey (keyNat second - 1),
        natKey (keyNat second + 1), natKey (2 ^ 256 - 1)] do
      proofAnswer (askKey nodes forgedRoot later 70 []) === "absent"
    -- The range from zero with the first key alone: no key follows it.
    let result := verifyRange keccak256 forgedRoot (hashOf (natKey 0)) [(hashOf first, value)]
      encodings
    annotate s!"EthLib: {repr result}"
    result.toOption === some false

end ExecutionProperty
