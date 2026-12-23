import Hedgehog
import Support
import Property.Networking.Common
import Property.Networking.Gossip
import Property.Networking.Snappy
import EthLib.Networking.ReqResp.Stream

/-!
# The response stream and the request of the req/resp domain

A response is zero or more chunks on one stream, and a requester reads them until it must stop.

The generators write a stream chunk by chunk, and every part of a chunk may be wrong.

The reference is `oracle/networking_reqresp.py`, a reader written from the networking specification.
-/

open Hedgehog Support EthLib EthLib.Networking NetworkingProperty

namespace NetworkingProperty.Responses

/-! ## Streams as a generator writes them -/

/-- A response chunk as a generator writes it. -/
structure Piece where
  /-- The response code. -/
  code : UInt8
  /-- The context bytes written. -/
  context : List UInt8
  /-- The length prefix written. -/
  header : List UInt8
  /-- The chunks of the framed stream written. -/
  frames : List Snappy.Chunk
  deriving Repr

/-- The bytes of a chunk. -/
def Piece.bytes (p : Piece) : List UInt8 :=
  p.code :: p.context ++ p.header ++ (Snappy.streamBytes p.frames).toList

/-- The number of bytes that the frames of a chunk hold, or 0 for frames that do not decode. -/
def Piece.size (p : Piece) : Nat :=
  ((Snappy.decodeFrames (Snappy.streamBytes p.frames)).toOption.map (·.size)).getD 0

/-- The context bytes that name a type, for a method that sends this many of them. -/
def contexts (contextBytes : Nat) : List (List UInt8) :=
  if contextBytes = 0 then [[]]
  else [List.replicate contextBytes 0xa1, List.replicate contextBytes 0xb2]

/-- The frames of a payload: whole ones, a message at the limit of an error message, or any. -/
def genFrames : Gen (List Snappy.Chunk) :=
  let whole (parts : List ByteArray) : List Snappy.Chunk :=
    .identifier Snappy.magic :: parts.map (Snappy.Chunk.plain · 0)
  Gen.frequency [
    (6, whole <$> Gen.list (.linear 0 3) (genBytes (.linear 0 12))),
    (1, (fun (n, fill) => whole [⟨Array.replicate n fill⟩]) <$>
      Gen.zip (Gen.element [255, 256, 257]) genByte),
    (3, Snappy.genStream.filter fun chunks => chunks.all fun
      | .packed block _ => block.preambleWidth ≤ 5
      | _ => true)]

/-- A chunk whose every part is right: a success, context bytes that name a type, whole frames. -/
def genWhole (contextBytes : Nat) : Gen Piece := do
  let context ← Gen.element (contexts contextBytes)
  let parts ← Gen.list (.linear 0 3) (genBytes (.linear 0 12))
  let frames := Snappy.Chunk.identifier Snappy.magic :: parts.map (Snappy.Chunk.plain · 0)
  let size := (parts.map (·.size)).sum
  pure ⟨0, context, Snappy.preamble 0 size, frames⟩

/-- A chunk that is right but for padding chunks in its frames.

The identifier and the data chunk take 18 bytes beside the data, of the `32 + n + n / 6` allowed.

So the padding brings the frames up to that bound, and past it half the time. -/
def genPadded (contextBytes : Nat) : Gen Piece := do
  let context ← Gen.element (contexts contextBytes)
  let data ← genBytes (.linear 0 12)
  let pads ← Gen.list (.constant 1 3) (genByteList (.constant 0 4))
  pure ⟨0, context, Snappy.preamble 0 data.size,
    .identifier Snappy.magic :: pads.map (Snappy.Chunk.other 0xfe ·) ++ [.plain data 0]⟩

/-- A chunk whose parts are each free: the code, the context bytes, the length and the frames. -/
def genFree (contextBytes : Nat) : Gen Piece := do
  let code ← Gen.frequency [(5, pure 0), (3, Gen.element [1, 2, 3]),
    (2, Gen.element [4, 127, 128, 254, 255])]
  let context ← if code ≠ 0 then pure [] else Gen.frequency [
    (6, Gen.element (contexts contextBytes)),
    (1, genByteList (.singleton contextBytes)),
    (1, genByteList (.linear 0 (contextBytes + 1)))]
  let frames ← genFrames
  let size := (Piece.mk code context [] frames).size
  pure ⟨code, context, ← Gossip.genPrefix size, frames⟩

/-- A stream: chunks that are right, and among them chunks with a part that may be wrong. -/
def genPieces (contextBytes : Nat) : Gen (List Piece) :=
  Gen.list (.constant 0 5) (Gen.frequency [(3, genWhole contextBytes),
    (1, genPadded contextBytes), (2, genFree contextBytes)])

/-- A size to set a bound at: none, or the size of a payload of the stream. -/
def genNear (sizes : List Nat) : Gen Nat := Gen.element (0 :: sizes)

/-- The bounds of the type that each context names: wide, or beside the size of a payload. -/
def genTable (contextBytes : Nat) (sizes : List Nat) : Gen (List (List UInt8 × Nat × Nat)) :=
  (contexts contextBytes).mapM fun context => do
    let near ← genNear sizes
    let low ← Gen.frequency [(10, pure 0), (1, pure near), (1, pure (near + 1))]
    let high ← Gen.frequency [(9, pure (2 ^ 40)), (1, pure near), (1, pure (near - 1)),
      (1, pure (2 ^ 64 - 1))]
    pure (context, low, high)

/-- A payload cap: that of mainnet, one beside the size of a payload, or the largest. -/
def genCap (sizes : List Nat) : Gen Nat := do
  let near ← genNear sizes
  Gen.frequency [(9, pure Gossip.maxPayloadSize), (1, pure near), (1, pure (near - 1)),
    (1, pure (2 ^ 64 - 1))]

/-! ## What a requester read, in the words of the oracle -/

/-- Why a chunk fails validation: its context bytes name no type, or the encoding refuses it. -/
inductive Why where
  /-- The context bytes name no type. -/
  | unknown
  /-- The encoding refuses the chunk. -/
  | encoding (error : ReqResp.ReqRespError)

/-- The part of a chunk that an error of the encoding is about.

A length whose bound on compressed bytes passes 64 bits is in its bounds, so its payload fails. -/
def part : ReqResp.ReqRespError → String
  | .contextTruncated .. => "context"
  | .varint _ | .lengthOutOfBounds .. | .lengthBelowMinimum .. => "header"
  | _ => "payload"

/-- The chunks read as `context:payload`, then why reading stopped. -/
def render (read : ReqResp.StreamRead Why) : String :=
  let chunks := read.chunks.map fun chunk => s!"{hex chunk.context}:{hex chunk.payload}"
  let stop := match read.stop with
    | .endOfStream => "end"
    | .requestedCount => "count"
    | .invalidChunk .unknown => "invalid context"
    | .invalidChunk (.encoding error) => s!"invalid {part error}"
    | .errorCode code (.ok message) => s!"code {code.toByte.toNat} {hex message}"
    | .errorCode code (.error error) => s!"code {code.toByte.toNat} invalid-{part error}"
  s!"{if chunks.isEmpty then "-" else ",".intercalate chunks} {stop}"

/-- The bounds of each context as the oracle takes them. -/
def tableWord (table : List (List UInt8 × Nat × Nat)) : String :=
  if table.isEmpty then "-" else
    ",".intercalate (table.map fun (context, low, high) =>
      s!"{hex ⟨context.toArray⟩}:{low}:{high}")

/-- EthLib's reading of a stream, given the bounds of each context. -/
def readWith (cap contextBytes : Nat) (table : List (List UInt8 × Nat × Nat)) (maxChunks : Nat)
    (bytes : ByteArray) : ReqResp.StreamRead Why :=
  let bounds (context : ByteArray) : Except Why ReqResp.LengthBounds :=
    match table.find? (·.1 == context.toList) with
    | some (_, low, high) => .ok ⟨UInt64.ofNat low, UInt64.ofNat high⟩
    | none => .error .unknown
  ReqResp.readResponseStream .encoding (UInt64.ofNat cap) contextBytes bounds maxChunks bytes

/-! ## The properties -/

/-- A requester reads the chunks of a stream, and stops, as the networking specification says.

It stops at an error code, at the end of the stream, at a chunk that fails, or at its count. -/
def responseStream (oracle : Oracle) : Property IO := propertyM do
  let contextBytes ← forAll (Gen.element [0, 4])
  let pieces ← forAll (genPieces contextBytes)
  let sizes := pieces.map (·.size)
  let table ← forAll (genTable contextBytes sizes)
  let cap ← forAll (genCap sizes)
  let maxChunks ← forAll (Gen.frequency [(3, pure (pieces.length + 1)),
    (2, Gen.nat (.constant 0 pieces.length))])
  let cut ← forAll (Gen.frequency [(6, pure 0), (1, Gen.nat (.linear 1 12))])
  pure do
    let all := pieces.flatMap (·.bytes)
    let bytes : ByteArray := ⟨(all.take (all.length - cut)).toArray⟩
    annotate s!"stream: {hex bytes}"
    let read := readWith cap contextBytes table maxChunks bytes
    render read === (← oracle.ask ["reqresp_stream", "model", toString cap, toString contextBytes,
      tableWord table, toString maxChunks, hex bytes])
    classify "the stream has no byte" bytes.isEmpty
    classify "frames past the bound 32 + n + n / 6 of their length" (pieces.any fun piece =>
      32 + piece.size + piece.size / 6 < (Snappy.streamBytes piece.frames).size)
    classify "two chunks or more were read" (2 ≤ read.chunks.length)
    classify "a chunk was read before one that failed"
      (!read.chunks.isEmpty && read.stop matches .invalidChunk _)
    classify "the responder closed the stream" (read.stop matches .endOfStream)
    classify "the count asked for was read, and bytes remain" (read.stop matches .requestedCount)
    classify "a chunk failed validation" (read.stop matches .invalidChunk _)
    classify "an error code with its message" (read.stop matches .errorCode _ (.ok _))
    classify "an error code with a message that is refused"
      (read.stop matches .errorCode _ (.error _))

/-- The chunks of a response as text, for a report. -/
def showChunks (chunks : List ReqResp.ResponseChunk) : String :=
  " ".intercalate (chunks.map fun chunk =>
    s!"{chunk.code.toByte.toNat}:{hex chunk.context}:{hex chunk.payload}")

/-- A response to write: successes with a payload, and now and then an error with a message. -/
def genResponse (contextBytes : Nat) : Gen (List ReqResp.ResponseChunk) := do
  let payload := Snappy.genCompressible.filter (!·.isEmpty)
  let successes ← Gen.list (.linear 0 3) (Gen.zipWith
    (fun context payload => { code := .success, context := ⟨context.toArray⟩, payload })
    (Gen.element (contexts contextBytes)) payload)
  let message := (genBytes (.linear 1 256))
  let last ← Gen.frequency [
    (2, pure []),
    (1, Gen.zipWith (fun code message =>
        [{ code := ReqResp.ResponseCode.ofByte code, context := .empty, payload := message }])
      (Gen.element [1, 2, 3, 127, 128, 255]) message)]
  pure (successes ++ last)

/-- What each side writes, the other reads back: EthLib and a reader over cramjam.

No payload is empty here: cramjam frames no data as no bytes, see the findings. -/
def responseWriters (oracle : Oracle) : Property IO := propertyM do
  let contextBytes ← forAll (Gen.element [0, 4])
  let chunks ← forAllWith showChunks (genResponse contextBytes)
  pure do
    let cap := Gossip.maxPayloadSize
    let table := (contexts contextBytes).map (·, 0, 2 ^ 40)
    let count := chunks.length + 1
    let successes := chunks.filter (·.code == .success)
    let read := if successes.isEmpty then "-" else
      ",".intercalate (successes.map fun chunk => s!"{hex chunk.context}:{hex chunk.payload}")
    let stop := match chunks.find? (·.code != .success) with
      | some chunk => s!"code {chunk.code.toByte.toNat} {hex chunk.payload}"
      | none => "end"
    let want := s!"{read} {stop}"
    -- EthLib writes, and the reader over cramjam reads.
    for write in [ReqResp.encodeResponseChunk, ReqResp.encodeResponseChunkUncompressed] do
      let bytes := chunks.foldl (fun bytes chunk => bytes ++ write chunk) ByteArray.empty
      (← oracle.ask ["reqresp_stream", "snap", toString cap, toString contextBytes,
        tableWord table, toString count, hex bytes]) === want
    -- A writer over cramjam writes, and EthLib reads.
    let mut bytes := ByteArray.empty
    for chunk in chunks do
      let some written := unhex? (← oracle.ask ["reqresp_chunk",
        toString chunk.code.toByte.toNat, hex chunk.context, hex chunk.payload])
        | failWith "oracle"
      bytes := bytes ++ written
    annotate s!"cramjam's stream: {hex bytes}"
    render (readWith cap contextBytes table count bytes) === want

/-- A responder takes a request that is one payload, or no byte for a protocol without content.

Anything else it answers in error.

A request is a length and frames, or a few bytes, among them none. -/
def requests (oracle : Oracle) : Property IO := propertyM do
  let chunks ← forAll (Snappy.genStream.filter fun cs => cs.all fun
    | .packed block _ => block.preambleWidth ≤ 5
    | _ => true)
  let stream := Snappy.streamBytes chunks
  let size := ((Snappy.decodeFrames stream).toOption.map (·.size)).getD 0
  let header ← forAll (Gossip.genPrefix size)
  let bounds ← forAll (Gen.frequency [
    (1, pure none),
    (3, some <$> Gen.zip
      (Gen.frequency [(4, pure 0), (1, (size + ·) <$> Gen.nat (.constant 0 1))])
      (Gen.frequency [(4, pure (2 ^ 40)), (1, (size + 1 - ·) <$> Gen.nat (.constant 0 2))]))])
  let cap ← forAll (Gen.frequency [(3, pure Gossip.maxPayloadSize), (1, pure size),
    (1, pure (size - 1))])
  let short ← forAll (Gen.frequency [(3, pure none), (1, some <$> genBytes (.linear 0 3))])
  pure do
    let bytes := short.getD ((⟨header.toArray⟩ : ByteArray) ++ stream)
    annotate s!"request: {hex bytes}"
    let typeBounds := bounds.map fun (low, high) =>
      (⟨UInt64.ofNat low, UInt64.ofNat high⟩ : ReqResp.LengthBounds)
    let got := match ReqResp.handleRequest (UInt64.ofNat cap) typeBounds bytes with
      | .payload ssz => hex ssz
      | .respondInError _ => "error"
    let word := match bounds with
      | some (low, high) => s!"{low}:{high}"
      | none => "-"
    got === verdict (← oracle.ask ["reqresp_request", toString cap, word, hex bytes])
    classify "a protocol without request content" bounds.isNone
    classify "the request is taken" (got != "error")

/-- An error chunk with no message, as a writer over cramjam writes it.

That is the code and a length of zero: cramjam frames no data as no bytes.

EthLib reads the stream identifier even for a length of zero, so it refuses the message. -/
def emptyMessage (oracle : Oracle) : Property IO := propertyM do
  let code ← forAll (Gen.element [1, 2, 3])
  pure do
    let some bytes := unhex? (← oracle.ask ["reqresp_chunk", toString code, "-", "-"])
      | failWith "oracle"
    annotate s!"cramjam's chunk: {hex bytes}"
    let cap := Gossip.maxPayloadSize
    render (readWith cap 0 [] 1 bytes) ===
      (← oracle.ask ["reqresp_stream", "snap", toString cap, "0", tableWord [], "1", hex bytes])

/-- The properties of this module that hold. -/
def passing (oracle : Oracle) (cases : Nat) : List (String × Property IO) := [
  ("reqresp: a response stream reads as the consensus layer says",
    (responseStream oracle).withTests cases),
  ("reqresp: each side reads the response of the other", (responseWriters oracle).withTests cases),
  ("reqresp: a request is taken or answered in error", (requests oracle).withTests cases)]

/-- The properties of this module that disagree with a reference: see the findings. -/
def findings (oracle : Oracle) : List (String × Property IO) := [
  ("reqresp: an error chunk with no message (OPEN)", (emptyMessage oracle).withTests 1)]

end NetworkingProperty.Responses
