import Hedgehog
import Support
import Property.Networking.Common
import Property.Networking.Records
import EthLib.Networking.Discv5.Exchange
import EthLib.Networking.Discv5.Node

/-!
# The discv5 node and its FINDNODE answers, on generated runs

Two nodes of `Discv5/Node.lean` talk over a network that loses, repeats and damages packets.

A node may also forget what it keeps.

The rules are those of §Sessions of `discv5-theory.md`.

The record of a handshake follows the Handshake Message Packet of `discv5-wire.md` too.

A table of signed records answers a FINDNODE.

The answer is held to §FINDNODE Request and §NODES Response of `discv5-wire.md`.
-/

open Hedgehog Support EthLib EthLib.Networking NetworkingProperty
open EthLib.Serialization.Rlp (Item)
open EthLib.Cryptography.Secp256k1 (Fn Point)

namespace NetworkingProperty.Discovery

/-! ## Two nodes -/

/-- The record that a node sends of itself. -/
inductive Sends where
  /-- Its own record. -/
  | own
  /-- The signed record of another key. -/
  | foreign
  /-- Its own record with one bit of the signature changed. -/
  | unsigned
  deriving Repr, DecidableEq

/-- One node: its key, its record, and what it holds of the other node. -/
structure Side where
  secret : Nat
  /-- The sequence number of its record. -/
  seq : UInt64
  sends : Sends
  /-- Whether it holds the public key of the other node. -/
  knows : Bool
  /-- The sequence number that it holds of the other's record, 0 with no record. -/
  held : UInt64
  deriving Repr

/-- The two nodes of a run. -/
structure Pair where
  a : Side
  b : Side
  /-- Whether every nonce ends in the same 8 bytes, so that only the counters keep them apart. -/
  sameTail : Bool
  deriving Repr

/-- A node that holds the other's key or not, and with it a number around the other's own. -/
def genSide (secret : Nat) (seq other : UInt64) : Gen Side := do
  let sends ← Gen.frequency [(4, pure Sends.own), (1, pure .foreign), (1, pure .unsigned)]
  let knows ← Gen.frequency [(3, pure true), (1, pure false)]
  let held ← Gen.element [0, other - 1, other, other + 1]
  pure { secret, seq, sends, knows, held := if knows then held else 0 }

/-- Two nodes of two keys, with sequence numbers at both ends of their range. -/
def genPair : Gen Pair := do
  let (x, y) ← Gen.zip genSecret genSecret
  let y := if y = x then (if x = 1 then 2 else x - 1) else y
  let numbers : Gen UInt64 := Gen.element [0, 1, 7, 0xffffffffffffffff]
  let (seqA, seqB) ← Gen.zip numbers numbers
  pure { a := ← genSide x seqA seqB, b := ← genSide y seqB seqA, sameTail := ← Gen.bool }

/-- The record of a key, signed. -/
def signedRecord (secret : Nat) (seq : UInt64) : Option Enr.Enr :=
  (Enr.makeRecordV4 (Fin.ofNat _ secret) seq []).toOption

/-- The node ID of a node, and the bytes of the record that it sends. -/
def Side.identity (s : Side) : Option (Discv5.NodeId × ByteArray) := do
  let own ← signedRecord s.secret s.seq
  let id ← (Enr.nodeId own).toOption
  match s.sends with
  | .own => pure (id, ← own.encode.toOption)
  | .foreign =>
    let other ← signedRecord (if s.secret = 1 then 2 else s.secret - 1) s.seq
    pure (id, ← other.encode.toOption)
  | .unsigned => pure (id, Records.Break.apply own (.signature 5))

/-- A request starts with a byte 1, and its answer is the same bytes after a byte 2.

So an answer gets no answer. -/
def reply (plaintext : ByteArray) : Option ByteArray :=
  if plaintext.data[0]? == some 1 then some (plaintext.set! 0 2) else none

/-- The UDP endpoint of a node. -/
def endpointOf (a : Bool) : Discv5.Endpoint := ⟨⟨#[10, 0, 0, if a then 1 else 2]⟩, 30303⟩

/-- A node as `Node.lean` takes it. -/
def nodeOf (self other : Side) (id otherId : Discv5.NodeId) (record : ByteArray) :
    Discv5.LocalNode where
  staticKey := Fin.ofNat _ self.secret
  nodeId := id
  record := record
  enrSeq := self.seq
  publicKeyOf peer := if self.knows && peer == otherId then some (publicOf other.secret) else none
  knownSeq peer := if peer == otherId then self.held else 0
  answer := reply

/-- The random values of a step: new ones at each step.

With `sameTail` the tail of the nonce never changes, as from a source of random bytes that fails.

Only the counter of a session then keeps its nonces apart. -/
def randomsOf (sameTail : Bool) (step : Nat) : Discv5.Randoms where
  maskingIv := Base.ByteOrder.toBE 16 (step + 1)
  nonceTail := if sameTail then Vector.replicate 8 0 else Base.ByteOrder.toBE 8 (step + 1)
  idNonce := Base.ByteOrder.toBE 16 (step + 1)
  ephemeralKey := Fin.ofNat _ (step + 2)

/-- The two nodes, the packets on their way, and each key with the nonces it sealed under. -/
structure Net where
  nodeA : Discv5.LocalNode
  nodeB : Discv5.LocalNode
  stateA : Discv5.NodeState := .empty
  stateB : Discv5.NodeState := .empty
  toA : List ByteArray := []
  toB : List ByteArray := []
  sealed : List (ByteArray × Vector UInt8 12) := []
  /-- The time, in milliseconds. -/
  now : Nat := 0
  /-- The steps that the two nodes have taken. -/
  steps : Nat := 0
  /-- Whether every nonce ends in the same 8 bytes. -/
  sameTail : Bool := false

/-- The random values of the next step. -/
def Net.randoms (net : Net) : Discv5.Randoms := randomsOf net.sameTail net.steps

/-- One of the two nodes. -/
def Net.node (net : Net) (a : Bool) : Discv5.LocalNode := if a then net.nodeA else net.nodeB

/-- What one of the two nodes keeps. -/
def Net.state (net : Net) (a : Bool) : Discv5.NodeState := if a then net.stateA else net.stateB

/-- The packets on their way to a node. -/
def Net.queue (net : Net) (toA : Bool) : List ByteArray := if toA then net.toA else net.toB

/-- The network with other packets on their way to a node. -/
def Net.withQueue (net : Net) (toA : Bool) (queue : List ByteArray) : Net :=
  if toA then { net with toA := queue } else { net with toB := queue }

/-- The key under which a node keeps what it holds of the other. -/
def Net.peerKey (net : Net) (a : Bool) : Discv5.SessionCacheKey :=
  ⟨(net.node !a).nodeId, endpointOf !a⟩

/-- The session that a node holds with the other. -/
def Net.session (net : Net) (a : Bool) : Option Discv5.Session :=
  (net.state a).session? (net.peerKey a)

/-- Whether the two nodes hold one session, each on its side of it. -/
def Net.agree (net : Net) : Bool :=
  match net.session true, net.session false with
  | some x, some y => x.keys == y.keys && x.initiator != y.initiator
  | _, _ => false

/-- Whether a node has a request that nothing has answered. -/
def Net.pending (net : Net) (a : Bool) : Bool :=
  ((net.state a).requests[endpointOf !a]?).isSome

/-- What a node keeps, as lists. -/
def view (s : Discv5.NodeState) :
    List (Discv5.SessionCacheKey × Discv5.Session × Nat) ×
      List (Discv5.SessionCacheKey × Discv5.SentChallenge) ×
      List (Discv5.Endpoint × Discv5.Request) :=
  (s.sessions.toList, s.challenges.toList, s.requests.toList)

/-- The step of a node enters the network: its state, and the packets that it sends.

No packet is over 1280 bytes, and no key seals two packets under one nonce.

When `strict`, the other node reads the header of each packet. -/
def Net.take (net : Net) (a strict : Bool) (unknown : ByteArray)
    (out : Discv5.NodeState × List ByteArray) : TestT IO (Net × List ByteArray) := do
  let (state, packets) := out
  let mut sealed := net.sealed
  for bytes in packets do
    ensure (bytes.size ≤ Discv5.MAX_PACKET_SIZE) s!"a packet of {bytes.size} bytes is sent"
    match Discv5.Packet.decode (net.node !a).nodeId bytes with
    | .error _ => ensure (!strict) s!"the other node does not read the header of {hex bytes}"
    | .ok packet =>
      -- A WHOAREYOU is sealed under no key.
      if packet.header.authdata.flag != 1 then
        -- A node seals under its session with the other node, and without one under a new key.
        let key := match state.session? (net.peerKey a) with
          | some s => if s.initiator then s.keys.initiatorKey else s.keys.recipientKey
          | none => unknown
        ensure (!sealed.contains (key, packet.header.nonce))
          s!"the key {hex key} seals two packets under the nonce {hexv packet.header.nonce}"
        sealed := (key, packet.header.nonce) :: sealed
  let net := { net with sealed, steps := net.steps + 1 }
  pure (if a then { net with stateA := state, toB := net.toB ++ packets }
    else { net with stateB := state, toA := net.toA ++ packets }, packets)

/-- A node takes bytes from the endpoint of the other. -/
def Net.receive (net : Net) (toA strict : Bool) (bytes : ByteArray) :
    TestT IO (Net × List ByteArray) :=
  net.take toA strict .empty (Discv5.receivePacket (net.node toA) net.randoms net.now
    (net.state toA) (endpointOf !toA) bytes)

/-- A node sends a request of a size to the other. -/
def Net.send (net : Net) (fromA : Bool) (size : Nat) : TestT IO (Net × List ByteArray) :=
  let unknown : ByteArray := ⟨(Base.ByteOrder.toBE 16 (2 ^ 120 + net.steps)).toArray⟩
  let plaintext : ByteArray := ⟨#[1] ++ Array.replicate size (UInt8.ofNat net.steps)⟩
  net.take fromA true unknown (Discv5.sendRequest (net.node fromA) net.randoms net.now
    (net.state fromA) (net.peerKey fromA) (Discv5.sessionKey unknown) plaintext)

/-- Every packet on its way arrives, the oldest first and node B before node A, a bounded time.

`check` reads the packets that each arrival sends. -/
def Net.drain (net : Net)
    (check : Bool → Net → ByteArray → List ByteArray → TestT IO Unit) : Nat → TestT IO Net
  | 0 => pure net
  | fuel + 1 =>
    match net.toB, net.toA with
    | bytes :: rest, _ => do
      let (net, packets) ← { net with toB := rest }.receive false true bytes
      check false net bytes packets
      net.drain check fuel
    | [], bytes :: rest => do
      let (net, packets) ← { net with toA := rest }.receive true true bytes
      check true net bytes packets
      net.drain check fuel
    | [], [] => pure net

/-- The packet at a place among those on their way to a node, and the others.

With none on its way to that node, the packet is one on its way to the other node. -/
def Net.pick (net : Net) (toA : Bool) (place : Nat) :
    Option (Bool × ByteArray × List ByteArray) :=
  let toA := if (net.queue toA).isEmpty then !toA else toA
  let queue := net.queue toA
  if queue.isEmpty then none
  else some (toA, queue[place % queue.length]!, queue.eraseIdx (place % queue.length))

/-- A handshake packet carries the record of its sender where the two texts ask for it.

Step 3 of the theory asks for it when the `enr-seq` of the challenge is lower.

The wire text asks for it when `enr-seq` is zero, and lets it out when the numbers match.

Past the number of the sender the two texts differ, and both are taken.

`arrived` is the packet that the node answers: the rule is read from its `enr-seq`. -/
def recordRule (seq : UInt64) (node peer : Discv5.LocalNode) (arrived : ByteArray)
    (packets : List ByteArray) : TestT IO Unit := do
  let .ok challenge := Discv5.readWhoareyou node.nodeId arrived | pure ()
  for bytes in packets do
    if let .ok packet := Discv5.Packet.decode peer.nodeId bytes then
      if let .handshake _ _ _ record := packet.header.authdata then
        classify "a handshake with the record of its sender" !record.isEmpty
        classify "a handshake without a record" record.isEmpty
        if challenge.enrSeq == 0 || challenge.enrSeq < seq then
          ensure (record == node.record) "a handshake leaves out the record that was asked for"
        else if challenge.enrSeq == seq then
          ensure record.isEmpty "a handshake carries the record that the other node holds"

/-- The record rule on the packets that a node sends when a packet arrives. -/
def Pair.recordRule (pair : Pair) (toA : Bool) (net : Net) (arrived : ByteArray)
    (packets : List ByteArray) : TestT IO Unit :=
  Discovery.recordRule (if toA then pair.a.seq else pair.b.seq) (net.node toA) (net.node !toA)
    arrived packets

/-- A step of the network. -/
inductive Step where
  /-- A node sends a request of this size. -/
  | request (fromA : Bool) (size : Nat)
  /-- The packet at this place on its way to a node arrives. -/
  | deliver (toA : Bool) (place : Nat)
  /-- It arrives and stays on its way, to arrive again. -/
  | again (toA : Bool) (place : Nat)
  /-- It is lost. -/
  | lose (toA : Bool) (place : Nat)
  /-- It arrives with one bit changed. -/
  | damage (toA : Bool) (place bit : Nat)
  /-- Bytes of no node arrive. -/
  | noise (toA : Bool) (bytes : ByteArray)
  /-- A WHOAREYOU that mirrors the nonce of no request arrives. -/
  | stray (toA : Bool) (counter : Nat)
  /-- Time passes, in milliseconds. -/
  | wait (ms : Nat)
  /-- A node forgets its sessions, its challenges and its requests. -/
  | forget (a : Bool)
  /-- The network goes quiet past the handshake timeout, then carries one small request through.
  -/
  | settle (fromA : Bool) (size : Nat)
  deriving Repr

/-- The network with no packet on its way. -/
def Net.quiet (net : Net) : Net := { net with toA := [], toB := [] }

/-- A request in a session that both nodes hold takes two packets, and no challenge. -/
def Net.exchange (net : Net) (fromA : Bool) : TestT IO Net := do
  let (net, sent) ← net.send fromA 3
  let [request] := sent | failWith "a request in a session is not one packet"
  let (net, answers) ← net.quiet.receive (!fromA) true request
  let [answer] := answers | failWith "a request in a session does not get one packet back"
  ensure (answer.size != Discv5.MIN_PACKET_SIZE) "a request in a session gets a challenge"
  let (net, more) ← net.quiet.receive fromA true answer
  ensure more.isEmpty "an answer in a session gets a packet back"
  ensure (!net.pending fromA) "an answer in a session leaves its request waiting"
  pure net

/-- The step `settle`: after a quiet time, one small request is carried through.

It is answered in the session that both nodes hold, or after one handshake.

A handshake whose record does not verify is refused, even from a node whose key is held. -/
def Net.settle (net : Net) (pair : Pair) (fromA : Bool) (size : Nat) : TestT IO Net := do
  let (self, other) := if fromA then (pair.a, pair.b) else (pair.b, pair.a)
  -- No packet is left on its way, and every challenge runs out.
  let net := { net.quiet with now := net.now + Discv5.HANDSHAKE_TIMEOUT }
  let held := net.agree
  let (net, sent) ← net.send fromA size
  ensure (sent.length == 1) "a small request is not sent"
  let net ← net.drain pair.recordRule 12
  ensure (net.toA.isEmpty && net.toB.isEmpty) "the two nodes do not go quiet"
  -- The handshake carries the record when the other node holds none, or an older one.
  let carried := other.held == 0 || other.held < self.seq
  classify "a quiet request in the session that both hold" held
  classify "a quiet request after a handshake" (!held && !(carried && self.sends != .own))
  classify "a quiet request whose handshake is refused" (!held && carried && self.sends != .own)
  if held then
    ensure (!net.pending fromA) "a request in a session that both nodes hold is not answered"
    ensure net.agree "the two nodes lose the session that both held"
  else if carried && self.sends != .own then
    ensure (net.pending fromA) "a handshake whose record does not verify is answered"
    ensure (!net.agree) "a handshake whose record does not verify gives a session"
    return net
  else
    ensure (!net.pending fromA) "a request is not answered after a handshake"
    ensure net.agree "the two nodes do not hold one session after a handshake"
  -- Either node now reaches the other in two packets.
  let net ← net.exchange fromA
  net.exchange !fromA

/-- A packet on its way to a node arrives, and stays on its way when it is to arrive again. -/
def Net.arrive (net : Net) (pair : Pair) (toA : Bool) (place : Nat) (again : Bool) :
    TestT IO Net := do
  let some (toA, bytes, rest) := net.pick toA place | pure net
  let net := if again then net else net.withQueue toA rest
  let (net, packets) ← net.receive toA true bytes
  pair.recordRule toA net bytes packets
  pure net

/-- A step on the two nodes. -/
def Net.step (net : Net) (pair : Pair) : Step → TestT IO Net
  | .request fromA size => (·.1) <$> net.send fromA size
  | .deliver toA place => net.arrive pair toA place false
  | .again toA place => net.arrive pair toA place true
  | .lose toA place =>
    pure (match net.pick toA place with
      | some (toA, _, rest) => net.withQueue toA rest
      | none => net)
  | .damage toA place bit => do
    let some (toA, bytes, rest) := net.pick toA place | pure net
    let i := bit % (bytes.size * 8)
    let bad := bytes.set! (i / 8) (bytes[i / 8]! ^^^ ((1 : UInt8) <<< UInt8.ofNat (i % 8)))
    let before := net.state toA
    let (net, packets) ← (net.withQueue toA rest).receive toA false bad
    pair.recordRule toA net bad packets
    -- A WHOAREYOU is not authenticated, so a damaged one may still start a handshake.
    if (Discv5.Packet.decode (net.node toA).nodeId bytes).toOption.any
        (·.header.authdata.flag != 1) then
      let after := net.state toA
      ensure (after.sessions.toList == before.sessions.toList) "a damaged packet changes a session"
      ensure (after.requests.toList == before.requests.toList) "a damaged packet meets a request"
      ensure (packets.all (·.size == Discv5.MIN_PACKET_SIZE))
        "a damaged packet gets more than a challenge back"
    pure net
  | .noise toA bytes => do
    let before := net.state toA
    let (net, packets) ← net.receive toA false bytes
    ensure (packets.isEmpty && view (net.state toA) == view before)
      "bytes of no node change a node, or get a packet back"
    pure net
  | .stray toA counter => do
    -- The tail of a nonce of the two nodes is zero or a small number, so this is of no request.
    let nonce : Vector UInt8 12 :=
      (Base.ByteOrder.toBE 4 counter : Vector UInt8 4) ++ (Vector.replicate 8 0xff : Vector UInt8 8)
    let .ok (bytes, _) := Discv5.makeWhoareyou (net.node toA).nodeId net.randoms.maskingIv
      nonce net.randoms.idNonce 0 | failWith "makeWhoareyou"
    let before := net.state toA
    let (net, packets) ← net.receive toA false bytes
    ensure (packets.isEmpty && view (net.state toA) == view before)
      "a WHOAREYOU for no request changes a node, or gets a packet back"
    pure net
  | .wait ms => pure { net with now := net.now + ms }
  | .forget a => pure (if a then { net with stateA := .empty } else { net with stateB := .empty })
  | .settle fromA size => net.settle pair fromA size

/-- Bytes of no node: any, and of the sizes at the two ends of a packet. -/
def genNoise : Gen ByteArray :=
  Gen.frequency [(3, genBytes (.linear 0 80)),
    (1, Gen.element [62, 63, 1280, 1281] >>= fun n => genBytes (.singleton n))]

/-- The size of a request: small, or near the most that one packet holds. -/
def genSize : Gen Nat :=
  Gen.frequency [(6, Gen.nat (.linear 0 40)), (1, Gen.nat (.constant 1050 1240))]

/-- Two nodes on a network that loses, repeats, reorders and damages their packets.

At every step, no packet is over 1280 bytes, and no key seals twice under one nonce.

A damaged message or handshake changes no session and meets no request.

After a quiet time, one request is answered, in one session that both nodes hold. -/
def nodes : StateMachine Pair Step Net IO where
  initState := genPair
  transitions pair := Gen.frequency ([
    (6, Gen.zipWith Step.request Gen.bool genSize),
    (10, Gen.zipWith Step.deliver Gen.bool (Gen.nat (.constant 0 3))),
    (4, Gen.zipWith Step.again Gen.bool (Gen.nat (.constant 0 3))),
    (2, Gen.zipWith Step.lose Gen.bool (Gen.nat (.constant 0 3))),
    (3, do pure (.damage (← Gen.bool) (← Gen.nat (.constant 0 3))
      (← Gen.frequency [(3, Gen.nat (.linear 0 1100)), (1, Gen.nat (.constant 0 10239))]))),
    (1, Gen.zipWith Step.noise Gen.bool genNoise),
    (1, Gen.zipWith Step.stray Gen.bool (Gen.nat (.constant 0 3))),
    (2, Step.wait <$> Gen.element [1, 500, 999, 1000, 1001]),
    (1, Step.forget <$> Gen.bool)] ++
    (if pair.a.knows then [(2, Step.settle true <$> Gen.nat (.linear 0 40))] else []) ++
    (if pair.b.knows then [(2, Step.settle false <$> Gen.nat (.linear 0 40))] else []))
  apply pair _ := pair
  preconditions pair
    -- A node without the key of the other cannot start a handshake.
    | .settle fromA _ => if fromA then pair.a.knows else pair.b.knows
    | _ => true
  initSut pair := do
    let (some (idA, recordA), some (idB, recordB)) := (pair.a.identity, pair.b.identity)
      | throw (IO.userError "a node has no record")
    pure { nodeA := nodeOf pair.a pair.b idA idB recordA,
           nodeB := nodeOf pair.b pair.a idB idA recordB, sameTail := pair.sameTail }
  applySut net pair _ step := net.step pair step
  invariants net _ := do
    classify "two sessions that do not agree" (!net.agree &&
      (net.session true).isSome && (net.session false).isSome)
    classify "both nodes have challenged the other" (!net.stateA.challenges.isEmpty &&
      !net.stateB.challenges.isEmpty)

/-! ## The answer to a FINDNODE -/

/-- A node that others know: its node ID and its signed record. -/
structure Known where
  id : Discv5.NodeId
  record : Item

/-- The nodes of the keys 1 to 40, with a record each. -/
def knownNodes : Array Known :=
  (Array.range 40).filterMap fun i => do
    let r ← signedRecord (i + 1) 1
    let id ← (Enr.nodeId r).toOption
    let item ← (Serialization.Rlp.decode (← r.encode.toOption)).toOption
    pure { id, record := item }

/-- Distances: those where most nodes are, the two ends, some past the end, and repeats. -/
def genDistances : Gen (List Nat) :=
  Gen.frequency [(1, pure 0), (8, Gen.nat (.constant 1 6))] >>= fun n =>
    Gen.list (.singleton n) (Gen.frequency [(6, Gen.nat (.constant 252 256)),
      (2, pure 0), (1, Gen.element [1, 251, 257, 300])])

/-- The table of a node after it sees others, and its answer to a FINDNODE.

The table keeps each node in the bucket of its distance, once, and 16 to a bucket at most.

The answer has the nodes that answered a PING, at the distances asked for, and 16 at most.

The node that asked takes the answer, whole and cut into NODES messages.

The reference reads each message as it was written. -/
def findnode (known : Thunk (Array Known)) (oracle : Oracle) : Property IO := propertyM do
  let seen ← forAll (Gen.frequency [(1, Gen.nat (.linear 0 40)), (2, Gen.nat (.constant 60 140))]
    >>= fun n => Gen.list (.singleton n) (Gen.zip (Gen.nat (.constant 0 39))
      (Gen.frequency [(4, pure true), (1, pure false)])))
  let distances ← forAll genDistances
  let (perMessage, limit) ← forAll (Gen.zip (Gen.nat (.constant 1 5)) (Gen.nat (.constant 0 20)))
  let requestId ← forAllWith hex (genBytes (.linear 0 8))
  pure do
    let known := known.get
    let some own := known[0]? | failWith "no node"
    -- The node sees the others in turn; a full bucket drops its oldest node every other time.
    let table := seen.foldl (init := Discv5.Table.empty own.id) fun table (i, verified) =>
      match known[i]? with
      | none => table
      | some node =>
        let entry : Discv5.Entry := { id := node.id, record := node.record, verified }
        match table.insert entry with
        | .updated next => next
        | .full oldest => if i % 2 == 0 then table.evict oldest.id entry else table
    let entries := table.buckets.toList.flatMap (·.entries)
    for (bucket, i) in table.buckets.toList.zipIdx do
      ensure (bucket.entries.length ≤ Discv5.K_BUCKET_SIZE) s!"bucket {i} holds over 16 nodes"
      ensure (bucket.entries.all fun e => Discv5.logDistance own.id e.id == i + 1)
        s!"bucket {i} holds a node of another distance"
    ensure ((entries.map (·.id)).eraseDups.length == entries.length) "the table holds a node twice"
    classify "a full bucket" (table.buckets.toList.any (·.entries.length == Discv5.K_BUCKET_SIZE))
    -- The answer, against the nodes of the table read by their distance.
    let result := Discv5.findnodeResult own.record table distances
    let asked := (if distances.contains 0 then [own.record] else []) ++
      (entries.filter fun e =>
        e.verified && distances.contains (Discv5.logDistance own.id e.id)).map (·.record)
    classify "more nodes than the limit of 16" (asked.length > 16)
    classify "no node to give" asked.isEmpty
    result.length === min 16 asked.length
    ensure (result.all asked.contains) "the answer has a node that was not asked for"
    ensure (result.eraseDups.length == result.length) "the answer has a node twice"
    if distances.contains 0 then
      ensure (result.head? == some own.record) "the own record is not first"
    ensure (Discv5.nodesMatch own.id distances result) "the node that asked refuses the answer"
    -- The answer cut into NODES messages.
    if positive : 0 < perMessage then
      let messages := Discv5.splitNodes requestId result perMessage positive
      messages.length === max 1 ((result.length + perMessage - 1) / perMessage)
      let groups := messages.filterMap fun
        | .nodes id total group =>
          if id == requestId && total.toNat == messages.length then some group else none
        | _ => none
      ensure (groups.length == messages.length) "a message is not a NODES with the total"
      ensure (groups.all (·.length ≤ perMessage)) "a message holds more records than asked"
      ensure (groups.flatten == result) "the messages do not hold the answer in order"
      let wire ← messages.mapM fun m =>
        match m.encode with
        | .ok bytes => pure bytes
        | .error _ => failWith "a NODES message has no encoding"
      let kept := Discv5.acceptNodes limit (.findnode requestId distances) messages
      (kept.map fun m => answer (m.encode.mapError fun _ => ())) === (wire.take limit).map hex
      for (m, bytes) in messages.zip wire do
        ensure (bytes.size + 16 + 23 + 32 + 16 ≤ Discv5.MAX_PACKET_SIZE)
          "a NODES message of at most 5 records does not fit one packet"
        s!"{m.type} {hex (rlp (.list m.fields))}" === (← oracle.ask ["discv5_msg", hex bytes])

/-- The properties of this module that hold. -/
def passing (oracle : Oracle) (cases : Nat) : List (String × Property IO) :=
  let known := Thunk.mk fun _ => knownNodes
  [("discv5: two nodes on a network that loses and damages packets (StateMachine)",
      (nodes.property (.linear 1 40)).withTests cases),
   ("discv5: the answer to a FINDNODE, whole and cut into NODES messages",
      (findnode known oracle).withTests cases)]

end NetworkingProperty.Discovery
