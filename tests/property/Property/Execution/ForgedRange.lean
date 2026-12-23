import Property.Execution.Forged
import Property.Execution.Range

/-!
# Range proofs of tries with one node that Appendix D never builds

A range proof of a trie that EthLib builds never shows the check a node out of shape.

Here the trie of some entries is written node by node, and one node is then reshaped.

The reshaped trie holds the same keys and values, under another root.

The check must refuse it wherever it reads the reshaped node.

Wherever it does not, it must judge the range as it does for the trie in shape.
-/

open Hedgehog Support EthLib EthLib.Base
open EthLib.Serialization.Rlp
open EthLib.Execution.Trie
open EthLib.Cryptography.Hash.Keccak (keccak256)

namespace ExecutionProperty

/-- The node that Appendix D builds for entries whose paths have one length, from a level on.

It is written here from the three cases of the composition `c`, apart from EthLib's. -/
partial def builtNode (entries : List (List Nibble × ByteArray)) (level : Nat) : Forged :=
  match entries with
  | [] => .broken "no node" (.bytes .empty)
  | [(path, value)] => .leaf (path.drop level) value
  | (first, _) :: _ =>
    -- The run of nibbles that every path shares from the level on.
    let run := (((first.drop level).zipIdx.takeWhile fun (nibble, index) =>
      entries.all fun (path, _) => path[level + index]? == some nibble).map Prod.fst)
    if !run.isEmpty then .extension run .canonical (builtNode entries (level + run.length))
    else
      .branch ((List.finRange 16).filterMap fun (nibble : Nibble) =>
        let below := entries.filter fun (path, _) => path[level]? == some nibble
        if below.isEmpty then none else some (nibble, .canonical, builtNode below (level + 1)))
        .empty

/-- What is done to one node on the path of a key. -/
inductive Reshape where
  /-- A leaf gives its first nibble to an extension above it. -/
  | leafUnderExtension
  /-- A leaf gives its first nibble to a branch of one child above it. -/
  | sparseBranch
  /-- An extension of two nibbles or more is cut in two extensions. -/
  | splitExtension
  /-- The parent holds the node the other way: by hash though short, or inside though long. -/
  | otherHold
  /-- A leaf loses its value, and a leaf with the empty value sets no key. -/
  | emptyLeaf
  /-- A branch gets a value, though no key of 32 bytes ends at a branch. -/
  | branchValue
  /-- An empty slot of a branch gets an item that is no node. -/
  | stranger
  deriving Repr, BEq

/-- The name of a reshaping, for the labels. -/
def Reshape.name : Reshape → String
  | .leafUnderExtension => "an extension onto a leaf"
  | .sparseBranch => "a branch of one child"
  | .splitExtension => "an extension onto an extension"
  | .otherHold => "a child held the other way"
  | .emptyLeaf => "a leaf with an empty value"
  | .branchValue => "a branch with a value"
  | .stranger => "an item that is no node"

/-- A trie with the node at a depth of a path reshaped, and the path where the check meets it.

The path is none when the node at that depth has no such reshaping, and the trie is unchanged.

- An extension that holds a node that is no branch inside it is met at the extension.
- An extension that holds such a node by hash is met at the node.
- A branch of one child is met at the branch.
- A short child by hash is met at the child, and a long child inside its parent at the parent.
- A leaf with an empty value is met at the leaf, and a branch with a value at the branch.
- An item that is no node is met at its slot, the one of the free slots that `slot` counts to.
-/
partial def reshapeAt (kind : Reshape) (node : Forged) (path pre : List Nibble) (depth : Nat)
    (slot : Nat := 0) : Forged × Option (List Nibble) :=
  if depth = 0 then
    match kind, node with
    | .emptyLeaf, .leaf rest value =>
      if value.isEmpty then (node, none) else (.leaf rest .empty, some pre)
    | .branchValue, .branch children value =>
      if value.isEmpty then (.branch children ⟨#[7]⟩, some pre) else (node, none)
    | .stranger, .branch children value =>
      let free := (List.finRange 16).filter fun (nibble : Nibble) =>
        !children.any (·.1 == nibble)
      match free[slot % max 1 free.length]? with
      | some nibble =>
        let item := Forged.broken "a list of one item" (.list [.bytes ⟨#[0x20]⟩])
        (.branch (children ++ [(nibble, .canonical, item)]) value, some (pre ++ [nibble]))
      | none => (node, none)
    | .leafUnderExtension, .leaf (nibble :: rest) value =>
      let child := Forged.leaf rest value
      (.extension [nibble] .canonical child,
        some (if child.isHashed .canonical then pre ++ [nibble] else pre))
    | .sparseBranch, .leaf (nibble :: rest) value =>
      (.branch [(nibble, .canonical, .leaf rest value)] .empty, some pre)
    | .splitExtension, .extension (nibble :: second :: rest) hold child =>
      let inner := Forged.extension (second :: rest) hold child
      (.extension [nibble] .canonical inner,
        some (if inner.isHashed .canonical then pre ++ [nibble] else pre))
    | _, _ => (node, none)
  else
    match node with
    | .extension segment hold child =>
      let deeper := pre ++ segment
      if depth = 1 ∧ kind == .otherHold then
        if child.isHashed hold then (.extension segment .inside child, some pre)
        else (.extension segment .byHash child, some deeper)
      else
        let (reshaped, met) :=
          reshapeAt kind child (path.drop segment.length) deeper (depth - 1) slot
        (.extension segment hold reshaped, met)
    | .branch children value =>
      match path with
      | nibble :: rest =>
        match children.find? (·.1 == nibble) with
        | some (_, hold, child) =>
          let (reshaped, held, met) :=
            if depth = 1 ∧ kind == .otherHold then
              if child.isHashed hold then (child, Hold.inside, some pre)
              else (child, Hold.byHash, some (pre ++ [nibble]))
            else
              let (reshaped, met) :=
                reshapeAt kind child rest (pre ++ [nibble]) (depth - 1) slot
              (reshaped, hold, met)
          (.branch (children.map fun entry =>
            if entry.1 == nibble then (nibble, held, reshaped) else entry) value, met)
        | none => (node, none)
      | [] => (node, none)
    | _ => (node, none)

/-- Every node of a trie that its parent holds by hash, as the bytes of a proof. -/
partial def Forged.hashedBelow : Forged → List ByteArray
  | .extension _ hold child =>
    (if child.isHashed hold then [child.encoding] else []) ++ child.hashedBelow
  | .branch children _ => children.flatMap fun (_, hold, child) =>
    (if child.isHashed hold then [child.encoding] else []) ++ child.hashedBelow
  | _ => []

/-- The size in bytes of each leaf of a trie. -/
partial def Forged.leafSizes : Forged → List Nat
  | .leaf path value => [(enc (Forged.leaf path value).item).size]
  | .extension _ _ child => child.leafSizes
  | .branch children _ => children.flatMap fun (_, _, child) => child.leafSizes
  | _ => []

/-- Where the keys under a path lie against a range, on the numbers of the keys.

The keys under a path are those from the path with zeros after it to the path with `f` after it.

The range runs from the start to the last key, or to the end of the key space with no last key.
-/
def placeByRange (start : Nat) (last : Option Nat) (pre : List Nibble) : String :=
  let width := 16 ^ (64 - pre.length)
  let low := pre.foldl (fun n nibble => n * 16 + nibble.val) 0 * width
  let high := low + width - 1
  if (low ≤ start ∧ start ≤ high) ∨ last.any (fun key => low ≤ key ∧ key ≤ high) then "on an end"
  else if high < start then "before the start"
  else if last.any (· < low) then "after the last key"
  else "between the ends"

/-- A range of a trie with one node out of shape is refused exactly where the check reads it.

The trie is the one that Appendix D builds for the entries, written node by node here.

Its root is the root of EthLib, so the writer here and EthLib build the same trie.

One node on the path of a key is then reshaped, which keeps every key and value:

- A leaf under an extension, or under a branch of one child.
- An extension cut in two.
- A child held the other way from its size.

The claim is a true range of the entries, with every node of the reshaped trie as its proof.

It starts at the start of the case, at zero, or at a prefix of the key with zeros or `f` after it.

- The check reads the reshaped node, on an end of the range or between the ends: it refuses.
- The reshaped node lies before the start or after the last key: the check never reads it.
  It then accepts the true range as it does for the trie in shape.
-/
def reshapedRange : Property IO := propertyM do
  let c ← forAll genRangeCase
  let kind ← forAllWith Reshape.name
    (Gen.element [.leafUnderExtension, .sparseBranch, .splitExtension, .otherHold])
  let target ← forAll (Gen.nat (.constant 0 40))
  let choice ← forAll (Gen.nat (.constant 0 40))
  let inShape ← forAll (Gen.frequency [(7, pure false), (1, pure true)])
  let prefixLength ← forAll (Gen.frequency [(2, Gen.nat (.constant 0 6)),
    (1, Gen.nat (.constant 58 63))])
  let startAt ← forAll (Gen.nat (.constant 0 5))
  let count ← forAll (Gen.frequency [(3, pure 100), (2, pure 1), (2, Gen.nat (.constant 1 20))])
  pure do
    if c.trie.isEmpty then return
    let trie : Trie := ⟨false, c.trie⟩
    let .ok rootHash := root keccak256 trie | failWith "no root"
    let obj := c.trie.map fun (key, value) => (nibblesOf key, value)
    let built := builtNode obj 0
    -- The writer here builds the trie of EthLib.
    hexV (keccak256 built.encoding) === hexV rootHash
    let (key, _) := c.trie[target % c.trie.length]!
    let path := nibblesOf key
    -- The node to reshape: one of those on the path that the reshaping fits, by its depth.
    let fits := (List.range 12).filter fun depth => (reshapeAt kind built path [] depth).2.isSome
    let (reshaped, met) := match fits[choice % max 1 fits.length]? with
      | some depth => if inShape then (built, none) else reshapeAt kind built path [] depth
      | none => (built, none)
    -- The start: the one of the case, or a prefix of the key with zeros or `f` after it.
    let padded (fill : UInt8) : RangeKey :=
      let kept := path.take (prefixLength + 1)
      let filled := kept.map (·.val) ++ List.replicate (64 - kept.length) (fill.toNat % 16)
      bytesOf (packPairs filled)
    let start := if startAt = 0 then padded 0x00 else if startAt = 1 then padded 0xff
      else if startAt ≤ 3 then natKey 0 else c.start
    -- A true claim: the first keys from the start on, one at least where the trie has one.
    let entries := (c.trie.filter fun (k, _) => keyNat start ≤ keyNat k).take count
    let last := entries.getLast?.map fun (k, _) => keyNat k
    let truth := claimTruth c.trie start entries
    let nodes := reshaped.encoding :: reshaped.hashedBelow
    let result := verifyRange keccak256 (keccak256 reshaped.encoding) (hashOf start)
      (entries.map fun (k, value) => (hashOf k, value)) nodes
    annotate s!"reshaped: {reshaped.text}"
    annotate s!"claim: start {hex start} entries {showWrites entries}"
    annotate s!"met at: {met.map nibblesText}"
    annotate s!"EthLib: {repr result}"
    let place := met.map (placeByRange (keyNat start) last)
    let read := place == some "on an end" || place == some "between the ends"
    for name in [Reshape.leafUnderExtension, .sparseBranch, .splitExtension, .otherHold] do
      coverMin 2 s!"{name.name}, on an end" (kind == name && place == some "on an end")
      classify s!"{name.name}, between the ends" (kind == name && place == some "between the ends")
    coverMin 2 "the reshaped node lies between the ends" (place == some "between the ends")
    coverMin 1 "the reshaped node lies before the start" (place == some "before the start")
    coverMin 1 "the reshaped node lies after the last key" (place == some "after the last key")
    coverMin 8 "the trie is in shape" met.isNone
    coverMin 3 "the trie holds a leaf of 31 bytes" (built.leafSizes.contains 31)
    coverMin 3 "the trie holds a leaf of 32 bytes" (built.leafSizes.contains 32)
    label (if entries.isEmpty then "claim: no entry" else if entries.length = c.trie.length then
      "claim: the whole trie" else "claim: a part of the trie")
    label (match result with
      | .ok more => if more then "EthLib: accepts, a key follows" else "EthLib: accepts"
      | .error (.proof inner) => s!"EthLib: refuses, proof, {errorName inner}"
      | .error error => s!"EthLib: refuses, {errorName error}")
    let some follows := truth | failWith "the claim of the case is not true"
    if read then
      match result with
      | .ok _ => failWith "a range over a node that Appendix D never builds is accepted"
      | .error _ => pure ()
    else
      match result with
      | .ok more => more === follows
      | .error _ => failWith "a true range is refused, and the check reads no node out of shape"

end ExecutionProperty
