import Hedgehog
import Support
import Property.Networking.Common
import Property.Networking.Wire
import EthLib.Networking.Libp2p.MplexSession
import EthLib.Networking.Libp2p.YamuxSession

/-!
# Sessions as state machines: yamux, mplex and RLPx frames

These are the `StateMachine` tests of the layer.

The transitions are fixed by a specification, so they are one type.

A model written from the specification runs beside EthLib.

A yamux or mplex connection has two ends, and EthLib keeps the table of one end.

So the system under test is two tables, and every frame is sent by one and received by the other.

The model is one table of the connection, written from the source, which knows nothing of ends.
-/

open Hedgehog Support EthLib EthLib.Networking NetworkingProperty
open EthLib.Networking.Libp2p

namespace NetworkingProperty.Streams

/-! ## yamux -/

/-- A yamux stream of the connection: who opened it, and what each end has sent. -/
structure YStream where
  id : Nat
  clientOpened : Bool
  acked : Bool := false
  finClient : Bool := false
  finServer : Bool := false
  rstClient : Bool := false
  rstServer : Bool := false
  /-- The bytes that the client may still send. -/
  windowClient : Nat := 262144
  /-- The bytes that the server may still send. -/
  windowServer : Nat := 262144
  deriving Repr, BEq

/-- Both directions are closed: a FIN each way, or a RST of either end. -/
def YStream.finished (s : YStream) : Bool :=
  s.rstClient || s.rstServer || (s.finClient && s.finServer)

/-- A frame on the connection, from one end. -/
structure YFrame where
  fromClient : Bool
  /-- 0 data, 1 window update, 2 ping, 3 go away. -/
  kind : Nat
  syn : Bool
  ack : Bool
  fin : Bool
  rst : Bool
  id : Nat
  length : Nat
  deriving Repr, BEq

/-- The model: the open streams of the connection, and the highest ID that each end opened.

A stream leaves once both of its directions are closed, and its ID never opens again. -/
structure YModel where
  streams : List YStream := []
  maxClient : Nat := 0
  maxServer : Nat := 0
  deriving Repr

/-- The open stream of an ID. -/
def YModel.find (m : YModel) (id : Nat) : Option YStream := m.streams.find? (·.id == id)

/-- The highest ID that the opener of an ID, by its parity, has opened: odd IDs are the client's. -/
def YModel.mark (m : YModel) (id : Nat) : Nat := if id % 2 == 1 then m.maxClient else m.maxServer

/-- Whether an ID named a stream that has left the table: it is not open, and its end opened it. -/
def YModel.left (m : YModel) (id : Nat) : Bool := id != 0 && (m.find id).isNone && id ≤ m.mark id

/-- The stream after a frame that its writer may send, or none for one it may not send.

Written from "Message Flow", "Flow Control" and "StreamID Field" of the yamux specification.

EthLib reads a new StreamID as one above every ID that its writer opened. -/
def yStep (m : YModel) (f : YFrame) : Option YStream := do
  if f.id = 0 then none
  let s ← if f.syn then
      -- A new stream takes a new ID of its opener's parity: odd for the client.
      if (f.id % 2 == 1) != f.fromClient || f.id ≤ m.mark f.id then none
      else some ({ id := f.id, clientOpened := f.fromClient } : YStream)
    else m.find f.id
  let opener := s.clientOpened == f.fromClient
  -- The end that did not open the stream answers with ACK or RST before anything else.
  if !s.acked && !opener && !f.ack && !f.rst then none
  if f.ack && (s.acked || opener) then none
  let s := if f.ack then { s with acked := true } else s
  let finSent := if f.fromClient then s.finClient else s.finServer
  let s ← if f.kind = 0 then
      -- Data: none after FIN, and no more than the window.
      let window := if f.fromClient then s.windowClient else s.windowServer
      if (finSent && f.length > 0) || window < f.length then none
      else some (if f.fromClient then { s with windowClient := window - f.length }
        else { s with windowServer := window - f.length })
    else
      -- A window update lets the other end send more.
      some (if f.fromClient then { s with windowServer := s.windowServer + f.length }
        else { s with windowClient := s.windowClient + f.length })
  if f.fin && finSent then none
  let s := if f.fin then
      (if f.fromClient then { s with finClient := true } else { s with finServer := true })
    else s
  pure (if f.rst then
      (if f.fromClient then { s with rstClient := true } else { s with rstServer := true })
    else s)

/-- The model after a frame: a frame that may not be sent changes nothing.

A new stream raises the highest ID of its opener, and a finished stream leaves. -/
def yApply (m : YModel) (f : YFrame) : YModel :=
  if f.kind ≥ 2 then m
  else match yStep m f with
    | none => m
    | some s =>
      let others := m.streams.filter (·.id != s.id)
      { streams := if s.finished then others else others ++ [s]
        maxClient := if f.syn && f.fromClient then s.id else m.maxClient
        maxServer := if f.syn && !f.fromClient then s.id else m.maxServer }

/-- A frame for a state: mostly on an open stream or on the next ID of its writer.

Some frames name a stream that has left, an ID that its writer passed, or an ID never opened. -/
def genYFrame (m : YModel) : Gen YFrame := do
  let fromClient ← Gen.bool
  let known := m.streams.map (·.id)
  let mark := if fromClient then m.maxClient else m.maxServer
  -- The next ID of this end: the first of its parity above every ID that it opened.
  let next := if mark = 0 then (if fromClient then 1 else 2) else mark + 2
  let gone := (List.range (min (max m.maxClient m.maxServer + 1) 64)).filter m.left
  let id ← Gen.frequency ([(1, Gen.element [0, 1, 2, 2 ^ 32 - 1]), (4, pure next),
    (1, pure (next + 2)), (1, pure (next + 1)), (1, Gen.nat (.constant 1 8))] ++
    (if known.isEmpty then [] else [(8, Gen.element known)]) ++
    (if gone.isEmpty then [] else [(2, Gen.element gone)]))
  -- An ID fits 32 bits.
  let id := id % 2 ^ 32
  let old := id ∈ known || m.left id
  let kind ← Gen.frequency [(5, pure 0), (3, pure 1), (1, pure 2), (1, pure 3)]
  let syn ← Gen.frequency [(if old then 9 else 1, pure false), (if old then 1 else 9, pure true)]
  let ack ← Gen.frequency [(2, pure false), (1, pure true)]
  let fin ← Gen.frequency [(6, pure false), (1, pure true)]
  let rst ← Gen.frequency [(12, pure false), (1, pure true)]
  let window := match m.find id with
    | some s => if fromClient then s.windowClient else s.windowServer
    | none => 262144
  let length ← Gen.frequency [(4, Gen.nat (.linear 0 1000)), (1, pure 0),
    (2, (window + 1 - ·) <$> Gen.nat (.constant 0 2)), (1, Gen.nat (.linear 0 300000))]
  pure ⟨fromClient, kind, syn, ack, fin, rst, id, length % 2 ^ 32⟩

/-- The frame as EthLib takes it. -/
def YFrame.frame (f : YFrame) : Yamux.Frame where
  kind := match f.kind with | 0 => .data | 1 => .windowUpdate | 2 => .ping | _ => .goAway
  flags := (if f.syn then 1 else 0) ||| (if f.ack then 2 else 0) ||| (if f.fin then 4 else 0) |||
    (if f.rst then 8 else 0)
  streamId := UInt32.ofNat f.id
  length := UInt32.ofNat f.length
  data := .empty

/-- One end's view of a model stream: the fields of EthLib's `Stream`. -/
def YStream.view (s : YStream) (client : Bool) : Yamux.Stream where
  localOpened := s.clientOpened == client
  acked := s.acked
  localClosed := if client then s.finClient else s.finServer
  remoteClosed := if client then s.finServer else s.finClient
  localReset := if client then s.rstClient else s.rstServer
  remoteReset := if client then s.rstServer else s.rstClient
  sendWindow := if client then s.windowClient else s.windowServer
  recvWindow := if client then s.windowServer else s.windowClient

/-- What a session holds, as values that compare: its streams by ID, both marks, and the backlog. -/
def sessionView (session : Yamux.Session) : List (UInt32 × Yamux.Stream) × Nat × Nat × Nat :=
  (session.streams.toList, session.localMax.toNat, session.remoteMax.toNat, session.backlog)

/-- The yamux machine: the two ends of a connection against the model of the connection. -/
def yamux : StateMachine YModel YFrame (Yamux.Session × Yamux.Session) IO where
  initState := pure {}
  transitions := genYFrame
  apply := yApply
  initSut _ := pure ({ isClient := true }, { isClient := false })
  applySut sut m _ f := do
    let (client, server) := sut
    let frame := f.frame
    let (sender, receiver) := if f.fromClient then (client, server) else (server, client)
    let sent := Yamux.send sender frame
    let received := Yamux.receive receiver frame
    if f.kind ≥ 2 then
      -- A ping or a go-away is always taken, and only a ping with SYN is answered.
      let .ok sender' := sent | failWith "a ping or go-away is refused by its sender"
      let .ok (receiver', replies) := received | failWith "a ping or go-away is refused"
      replies.length === (if f.kind = 2 && f.syn then 1 else 0)
      ensure (receiver'.goneAway == (receiver.goneAway || f.kind = 3)) "goneAway"
      ensure (sessionView sender' == sessionView sender &&
        sessionView receiver' == sessionView receiver) "streams"
      pure (if f.fromClient then (sender', receiver') else (receiver', sender'))
    else
      match sent, received with
      | .ok sender', .ok (receiver', replies) =>
        -- No reply but to a ping, and to a new stream past the backlog, which no run here reaches.
        ensure replies.isEmpty "a reply to a frame of a stream"
        pure (if f.fromClient then (sender', receiver') else (receiver', sender'))
      | .error _, .error _ => pure sut
      | .ok _, .error e => failWith s!"the receiver refuses a frame its sender may send: {repr e}"
      | .error e, .ok (receiver', _) =>
        -- Frames on a stream that has left the table are taken and dropped; no others.
        --
        -- They may have crossed a reset of the receiver, and their sender writes none.
        ensure (!f.syn && m.left f.id)
          s!"the receiver takes a frame its sender may not send: {repr e}"
        ensure (sessionView receiver' == sessionView receiver) "a dropped frame changes the table"
        pure sut
  invariants sut m := do
    let (client, server) := sut
    -- Each end's table is its view of the model's open streams, by ID.
    for (session, isClient) in [(client, true), (server, false)] do
      let views := m.streams.map fun s => (UInt32.ofNat s.id, s.view isClient)
      let want := views.mergeSort fun a b => a.1 ≤ b.1
      ensure (session.streams.toList == want)
        (s!"the {if isClient then "client" else "server"} holds {repr session.streams.toList}, " ++
          s!"the model {repr want}")
      -- The marks are the highest IDs opened, and the backlog counts the streams to answer.
      session.localMax.toNat === (if isClient then m.maxClient else m.maxServer)
      session.remoteMax.toNat === (if isClient then m.maxServer else m.maxClient)
      session.backlog === (m.streams.filter fun s => s.clientOpened != isClient && !s.acked).length

/-- A stream that the peer opens past the ACK backlog is reset, and its later frames are dropped.

The section "ACK backlog & backpressure" of yamux has a side allow 256 streams it has not answered.

The section "Opening a stream" has the receiver reject a stream with RST.

Here the server opens 256 streams, which the client leaves unanswered, and then some more.

Then the client answers some of the first, and the server may open as many again. -/
def yamuxBacklog : Property IO := propertyM do
  let extra ← forAll (Gen.nat (.linear 1 6))
  let answered ← forAll (Gen.nat (.linear 0 5))
  let data ← forAll Gen.bool
  pure do
    let frame (flags : UInt16) (n : Nat) : Yamux.Frame :=
      { kind := if data then .data else .windowUpdate, flags, streamId := UInt32.ofNat (2 * n),
        length := 0, data := .empty }
    -- The server opens the stream of an even ID: the session after it, and whether it was reset.
    let opened (session : Yamux.Session) (n : Nat) : TestT IO (Yamux.Session × Bool) := do
      let .ok (next, replies) := Yamux.receive session (frame Yamux.syn n)
        | failWith s!"the SYN of stream {2 * n} is refused"
      next.remoteMax.toNat === 2 * n
      match replies with
      | [] => pure (next, false)
      | [reply] =>
        -- The reject is a Window Update with RST on the stream, which then is not in the table.
        ensure (reply.kind == .windowUpdate && reply.flags == Yamux.rst &&
          reply.streamId.toNat == 2 * n && reply.data.isEmpty) s!"another reply to stream {2 * n}"
        ensure (next.streams.toList == session.streams.toList && next.backlog == session.backlog)
          s!"the reset stream {2 * n} changes the table"
        -- A frame that the server sent before it saw the reset is dropped.
        let .ok (after, answers) := Yamux.receive next (frame 0 n)
          | failWith s!"a later frame of the reset stream {2 * n} is refused"
        ensure (answers.isEmpty && sessionView after == sessionView next)
          s!"a later frame of the reset stream {2 * n} is not dropped"
        pure (next, true)
      | _ => failWith s!"{replies.length} replies to stream {2 * n}"
    let mut session : Yamux.Session := { isClient := true }
    for n in List.range' 1 Yamux.maxAckBacklog do
      let (next, reset) ← opened session n
      ensure (!reset) s!"stream {2 * n} is reset within the backlog"
      session := next
    session.backlog === 256
    for n in List.range' 257 extra do
      let (next, reset) ← opened session n
      ensure reset s!"stream {2 * n} is taken past the backlog"
      session := next
    -- The client answers some streams with ACK, and the backlog has room for as many.
    for n in List.range' 1 answered do
      let .ok next := Yamux.send session (frame Yamux.ack n) | failWith s!"no ACK of stream {2 * n}"
      session := next
    session.backlog === 256 - answered
    for n in List.range' (257 + extra) (answered + 1) do
      let (next, reset) ← opened session n
      ensure (reset == (n == 257 + extra + answered))
        s!"stream {2 * n}, with {answered} streams answered: reset is {reset}"
      session := next
    -- The table holds every stream but the reset ones, and the backlog is full again.
    session.streams.size === 256 + answered
    session.backlog === 256

/-! ## mplex -/

/-- An mplex stream of the connection: its ID, its opener, and what each end has done. -/
structure MStream where
  id : Nat
  clientOpened : Bool
  closedClient : Bool := false
  closedServer : Bool := false
  resetClient : Bool := false
  resetServer : Bool := false
  deriving Repr, BEq

/-- Both directions are closed: a close each way, or a reset of either end. -/
def MStream.finished (s : MStream) : Bool :=
  s.resetClient || s.resetServer || (s.closedClient && s.closedServer)

/-- A frame on the connection: its writer, what it does, its stream, and its stream's opener. -/
structure MFrame where
  fromClient : Bool
  /-- 0 new stream, 1 message, 2 close, 3 reset. -/
  action : Nat
  id : Nat
  /-- Whether the frame names a stream that its writer opened. -/
  initiator : Bool
  deriving Repr, BEq

/-- The model of an mplex connection: its open streams, and the next ID that each end may open.

A stream leaves once both of its directions are closed, and the IDs of each end only grow. -/
structure MModel where
  streams : List MStream := []
  nextClient : Nat := 0
  nextServer : Nat := 0
  deriving Repr

/-- Whether the client opened the stream that a frame names. -/
def MFrame.byClient (f : MFrame) : Bool := f.initiator == f.fromClient

/-- The open stream of a frame: by its ID and by who opened it. -/
def MModel.find (m : MModel) (f : MFrame) : Option MStream :=
  m.streams.find? fun s => s.id == f.id && s.clientOpened == f.byClient

/-- The next ID that the opener of the stream of a frame may open. -/
def MModel.next (m : MModel) (f : MFrame) : Nat := if f.byClient then m.nextClient else m.nextServer

/-- Whether a frame names a stream that has left the table, or an ID that its opener passed over. -/
def MModel.left (m : MModel) (f : MFrame) : Bool := (m.find f).isNone && f.id < m.next f

/-- The stream after a frame that its writer may send, by "Protocol" of the mplex specification.

A writer writes nothing after its close, nor after a reset of either end.

The exception is that it may reset a stream it has closed.

EthLib reads a newly allocated ID as one that is at least the next ID of its opener. -/
def mStep (m : MModel) (f : MFrame) : Option MStream :=
  match f.action, m.find f with
  | 0, none => if f.id < m.next f then none else some { id := f.id, clientOpened := f.fromClient }
  | 0, some _ => none
  | _, none => none
  | action, some s =>
    let closed := if f.fromClient then s.closedClient else s.closedServer
    let reset := s.resetClient || s.resetServer
    if action = 1 then (if closed || reset then none else some s)
    else if action = 2 then
      if closed || reset then none
      else some (if f.fromClient then { s with closedClient := true }
        else { s with closedServer := true })
    else
      if reset then none
      else some (if f.fromClient then { s with resetClient := true }
        else { s with resetServer := true })

/-- The model after a frame: a new stream moves the next ID of its opener past it.

A finished stream leaves. -/
def mApply (m : MModel) (f : MFrame) : MModel :=
  match mStep m f with
  | none => m
  | some s =>
    let others := m.streams.filter fun t => !(t.id == s.id && t.clientOpened == s.clientOpened)
    { streams := if s.finished then others else others ++ [s]
      nextClient := if f.action = 0 && f.fromClient then f.id + 1 else m.nextClient
      nextServer := if f.action = 0 && !f.fromClient then f.id + 1 else m.nextServer }

/-- The frame as EthLib takes it; a new stream is always its writer's. -/
def MFrame.frame (f : MFrame) : Mplex.Frame where
  streamId := f.id
  flag := match f.action, f.initiator with
    | 0, _ => .newStream
    | 1, true => .messageInitiator
    | 1, false => .messageReceiver
    | 2, true => .closeInitiator
    | 2, false => .closeReceiver
    | _, true => .resetInitiator
    | _, false => .resetReceiver
  data := .empty

/-- A frame for a state: a new stream mostly takes the next ID of its writer.

So both ends open the same IDs.

Another frame mostly names an open stream, and sometimes one that has left or that never opened. -/
def genMFrame (m : MModel) : Gen MFrame := do
  let fromClient ← Gen.bool
  let action ← Gen.frequency [(3, pure 0), (5, pure 1), (2, pure 2), (1, pure 3)]
  let initiator ← if action = 0 then pure true else Gen.bool
  let byClient := initiator == fromClient
  let next := if byClient then m.nextClient else m.nextServer
  let known := (m.streams.filter (·.clientOpened == byClient)).map (·.id)
  let id ← if action = 0 then
      -- The next ID, one past it, or any ID up to it, most of which were used.
      Gen.frequency [(6, pure next), (1, pure (next + 1)), (1, Gen.nat (.constant 0 next))]
    else Gen.frequency ([(1, Gen.nat (.constant 0 (next + 1)))] ++
      (if known.isEmpty then [] else [(6, Gen.element known)]))
  pure ⟨fromClient, action, id, initiator⟩

/-- One end's view of a model stream. -/
def MStream.view (s : MStream) (client : Bool) : Nat × Mplex.StreamState :=
  (s.id,
    { localClosed := if client then s.closedClient else s.closedServer
      remoteClosed := if client then s.closedServer else s.closedClient
      localReset := if client then s.resetClient else s.resetServer
      remoteReset := if client then s.resetServer else s.resetClient })

/-- What a table holds, as values that compare: both of its maps by ID, and both next IDs. -/
def tableView (streams : Mplex.Streams) :
    List (Nat × Mplex.StreamState) × List (Nat × Mplex.StreamState) × Nat × Nat :=
  (streams.ours.toList, streams.theirs.toList, streams.ourNext, streams.theirNext)

/-- The mplex machine: the two ends of a connection against the model of the connection. -/
def mplex : StateMachine MModel MFrame (Mplex.Streams × Mplex.Streams) IO where
  initState := pure {}
  transitions := genMFrame
  apply := mApply
  initSut _ := pure ({}, {})
  applySut sut m _ f := do
    let (client, server) := sut
    let (sender, receiver) := if f.fromClient then (client, server) else (server, client)
    match Mplex.send sender f.frame, Mplex.receive receiver f.frame with
    | .ok sender', .ok receiver' =>
      pure (if f.fromClient then (sender', receiver') else (receiver', sender'))
    | .error _, .error _ => pure sut
    | .ok _, .error e => failWith s!"the receiver refuses a frame its sender may send: {repr e}"
    | .error e, .ok receiver' =>
      -- Frames on a stream that has left the table are taken and dropped; no others.
      --
      -- They may have crossed a reset of the receiver, and their sender writes none.
      ensure (f.action ≠ 0 && m.left f)
        s!"the receiver takes a frame its sender may not send: {repr e}"
      ensure (tableView receiver' == tableView receiver) "a dropped frame changes the table"
      pure sut
  invariants sut m := do
    for (streams, isClient) in [(sut.1, true), (sut.2, false)] do
      -- Each end's maps are its view of the model's open streams, by opener and by ID.
      let views (mine : Bool) :=
        ((m.streams.filter fun s => (s.clientOpened == isClient) == mine).map
          (·.view isClient)).mergeSort fun a b => a.1 ≤ b.1
      let want := (views true, views false, if isClient then m.nextClient else m.nextServer,
        if isClient then m.nextServer else m.nextClient)
      ensure (tableView streams == want)
        (s!"the {if isClient then "client" else "server"} holds {repr (tableView streams)}, " ++
          s!"the model {repr want}")

/-! ## RLPx frames -/

/-- What one end of an RLPx session does next. -/
inductive FrameStep where
  /-- The initiator, or the recipient, sends a frame with this data. -/
  | send (initiator : Bool) (data : ByteArray)
  /-- A frame with one byte changed arrives: it must be refused. -/
  | corrupt (initiator : Bool) (data : ByteArray) (at_ : Nat)
  /-- A frame cut short arrives: it must be refused. -/
  | cut (initiator : Bool) (data : ByteArray) (by_ : Nat)
  deriving Repr

/-- The model of a session: what each end has sent, which the other must have read. -/
structure FrameModel where
  session : Wire.Session
  fromInitiator : List ByteArray := []
  fromRecipient : List ByteArray := []
  deriving Repr

/-- The four directions of a session: egress and ingress of both ends, and what was read. -/
structure FrameSut where
  initiatorOut : Rlpx.FrameState
  recipientIn : Rlpx.FrameState
  recipientOut : Rlpx.FrameState
  initiatorIn : Rlpx.FrameState
  readByRecipient : List ByteArray := []
  readByInitiator : List ByteArray := []

/-- A direction as text: its counter and its MAC. -/
def showState (s : Rlpx.FrameState) : String :=
  s!"{hexv s.counter} {hex (Rlpx.macBytes s.mac)}"

/-- The RLPx machine: frames written by one end are read by the other, in order.

A changed or cut frame is refused and leaves the reader where it was. -/
def rlpxFrames : StateMachine FrameModel FrameStep FrameSut IO where
  initState := (fun s => { session := s }) <$> Wire.genSession
  transitions _ := Gen.frequency [
    (6, Gen.zipWith FrameStep.send Gen.bool Wire.genFrameData),
    (2, do pure (.corrupt (← Gen.bool) (← Wire.genFrameData) (← Gen.nat (.linear 0 200)))),
    (1, do pure (.cut (← Gen.bool) (← Wire.genFrameData) (← Gen.nat (.linear 1 40))))]
  apply m
    | .send true data => { m with fromInitiator := m.fromInitiator ++ [data] }
    | .send false data => { m with fromRecipient := m.fromRecipient ++ [data] }
    | _ => m
  initSut m :=
    let a := { m.session with initiator := true }.secrets
    let b := { m.session with initiator := false }.secrets
    pure ⟨a.egress, b.ingress, b.egress, a.ingress, [], []⟩
  applySut sut _ _ step := do
    let (initiator, data) := match step with
      | .send i d | .corrupt i d _ | .cut i d _ => (i, d)
    let (out, in_) := if initiator then (sut.initiatorOut, sut.recipientIn)
      else (sut.recipientOut, sut.initiatorIn)
    let .ok (frame, out') := Rlpx.writeFrame out data | failWith "writeFrame"
    match step with
    | .send .. =>
      -- A second frame follows, so the reader must stop at the end of the first.
      let .ok ⟨got, in', rest⟩ := Rlpx.readFrame in_ (frame ++ ⟨#[1, 2, 3]⟩)
        | failWith "the reader refuses a frame of the writer"
      hex got === hex data
      hex rest === "010203"
      showState in' === showState out'
      pure (if initiator then
        { sut with initiatorOut := out', recipientIn := in',
                   readByRecipient := sut.readByRecipient ++ [got] }
        else { sut with recipientOut := out', initiatorIn := in',
                        readByInitiator := sut.readByInitiator ++ [got] })
    | .corrupt _ _ at_ =>
      let i := at_ % frame.size
      ensure (Rlpx.readFrame in_ (frame.set! i (frame[i]! ^^^ 0x40))).toOption.isNone
        s!"a frame with byte {i} changed is read"
      pure sut
    | .cut _ _ by_ =>
      let short := frame.extract 0 (frame.size - by_ % frame.size - 1)
      ensure (Rlpx.readFrame in_ short).toOption.isNone
        "a cut frame is read"
      pure sut
  invariants sut m := do
    ensure (sut.readByRecipient == m.fromInitiator) "the recipient read other frames"
    ensure (sut.readByInitiator == m.fromRecipient) "the initiator read other frames"

/-- The state machines of this module. -/
def passing (cases : Nat) : List (String × Property IO) :=
  [("yamux: two ends of a connection against a model (StateMachine)",
      (yamux.property (.linear 1 80)).withTests cases),
   ("yamux: a stream past the ACK backlog is reset", yamuxBacklog.withTests (min cases 50)),
   ("mplex: two ends of a connection against a model (StateMachine)",
      (mplex.property (.linear 1 60)).withTests cases),
   ("rlpx: frames of a session, both directions (StateMachine)",
      (rlpxFrames.property (.linear 1 20)).withTests (min cases 300))]

end NetworkingProperty.Streams
