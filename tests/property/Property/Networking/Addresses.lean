import Hedgehog
import Support
import Property.Networking.Common
import EthLib.Networking.Libp2p.Multiaddr

/-!
# Multiaddrs, multibase and the texts of a peer ID

A multiaddr is read from text and from bytes, and a peer ID from either of its two texts.

The generators write each of them right, or wrong in one part.

The reference is `oracle/networking_multiaddr.py`: a strict model, and what three libraries say.
-/

open Hedgehog Support EthLib EthLib.Networking NetworkingProperty
open EthLib.Networking.Encoding

namespace NetworkingProperty.Addresses

/-! ## The words of the oracle -/

/-- A text in the words of the oracle: the hexadecimal of its UTF-8. -/
def word (text : String) : String := hex text.toUTF8

/-- Compare EthLib's answer with the model's, and tally what a library makes of the input.

The last word of an answer of the oracle is the library's.

A library may refuse what the model reads, and read what it refuses, but read no other value. -/
def judge (got answer : String) : TestT IO Unit := do
  let words := answer.splitOn " "
  let library := words.getLast?.getD ""
  got === " ".intercalate words.dropLast
  ensure (library != "differs") "a library reads another value than the model"
  classify "a library refuses what the model reads"
    (library == "refuses" && !got.startsWith "error")
  classify "a library reads what the model refuses" (library == "accepts")
  classify "a library reads the same value in another spelling" (library == "value")

/-! ## Texts with a fault -/

/-- Characters that few alphabets hold, or that look like ones they hold. -/
def oddChars : List Char :=
  ['0', '1', '8', '9', 'O', 'I', 'l', 'g', '=', '/', ' ', '-', '+', '_', '%', '\n',
    -- A dotless `i`, the Kelvin sign and an Arabic-Indic digit, which Unicode maps to ASCII ones.
    Char.ofNat 0x131, Char.ofNat 0x212A, Char.ofNat 0x663]

/-- A text with one character replaced, removed or added, at any place. -/
def genSpoil (text : String) : Gen String := do
  let at_ ← Gen.nat (.constant 0 text.length)
  let c ← Gen.element oddChars
  let chars := text.toList
  Gen.element [String.ofList (chars.take at_ ++ c :: chars.drop (at_ + 1)),
    String.ofList (chars.take at_ ++ chars.drop (at_ + 1)),
    String.ofList (chars.take at_ ++ c :: chars.drop at_)]

/-- A text as it is, or with the case of its letters changed. -/
def genCase (text : String) : Gen String :=
  let mixed := text.toList.zipIdx.map fun (c, i) => if i % 2 = 0 then c.toUpper else c.toLower
  Gen.frequency [(6, pure text), (1, pure text.toUpper), (1, pure text.toLower),
    (1, pure (String.ofList mixed))]

/-- Bytes that often start with zero bytes, which a base of one number writes digit by digit. -/
def genLeadingZeros : Gen (List UInt8) :=
  Gen.zipWith (fun zeros rest => List.replicate zeros 0 ++ rest)
    (Gen.frequency [(2, pure 0), (1, Gen.nat (.constant 1 3))]) (genByteList (.linear 0 24))

/-! ## Multihashes and the texts of a peer ID -/

/-- A multihash with a code, a size of one byte and a digest of that size. -/
def genSized (code : UInt8) (size : Gen Nat) : Gen (List UInt8) := do
  let n ← size
  return code :: UInt8.ofNat n :: (← genByteList (.singleton n))

/-- A multihash that a peer ID can be: the identity of at most 42 bytes, or a SHA-256 digest. -/
def genPeerMultihash : Gen (List UInt8) :=
  Gen.frequency [
    -- The key protobuf of Ed25519 has 36 bytes, and the one of secp256k1 has 37.
    (2, genSized 0x00 (Gen.frequency [(2, Gen.nat (.linear 0 42)), (1, Gen.element [36, 37, 42])])),
    (1, genSized 0x12 (pure 32))]

/-- A multihash as a generator writes it: often no peer ID, by one byte or by its layout. -/
def genMultihash : Gen (List UInt8) :=
  Gen.frequency [
    (12, genPeerMultihash),
    -- An identity past 42 bytes, and a SHA-256 digest of another size.
    (2, genSized 0x00 (Gen.element [43, 44])),
    (2, genSized 0x12 (Gen.element [0, 31, 33])),
    -- Another hash function: SHA-1 and SHA-512.
    (1, Gen.choice [genSized 0x11 (pure 20), genSized 0x13 (pure 64)]),
    -- A size that is not the size of the digest, or that is not a minimal varint.
    (1, Gen.zipWith (fun (digest : List UInt8) (d : Nat) =>
        0x12 :: UInt8.ofNat (digest.length + 1 - d) :: digest)
      (genByteList (.constant 31 33)) (Gen.element [0, 2])),
    (1, (fun (digest : List UInt8) =>
        0x00 :: (0x80 ||| UInt8.ofNat digest.length) :: 0x00 :: digest) <$>
      genByteList (.linear 0 8)),
    (1, genByteList (.linear 0 3))]

/-- The bases of the multibase table that EthLib reads and writes. -/
def bases : List Multibase.Base :=
  [.base16, .base16upper, .base32, .base32upper, .base36, .base36upper, .base58btc]

/-- The text of a multihash as a generator writes it: legacy or a CID, right or wrong in a part. -/
def genPeerTextOf (multihash : Gen (List UInt8)) : Gen String := do
  let multihash ← multihash
  let legacy := String.ofList (BaseX.encodeList Base58.alphabet multihash)
  let cid : Gen String := do
    -- The version 1 and the multicodec `libp2p-key`, or others, or varints that are not minimal.
    let version ← Gen.frequency [(14, pure [1]), (1, Gen.element [[0], [2], [0x81, 0x00], []])]
    let codec ← Gen.frequency [(14, pure [0x72]),
      (1, Gen.element [[0x70], [0x55], [0xf2, 0x00], []])]
    let bytes : List UInt8 := version ++ codec ++ multihash
    let text ← Gen.frequency [
      (12, (fun base => String.ofList (Multibase.encode base bytes)) <$> Gen.element bases),
      -- A prefix of the table that EthLib does not read, a reserved one, and one outside the table.
      (1, (fun (pre : Char) => String.ofList (pre :: Multibase.encodeData .base16 bytes)) <$>
        Gen.element ['m', 'u', 'U', 'Z', '9', 'Q', '/', 'a', 'x'])]
    genCase text
  let text ← Gen.frequency [(4, pure legacy), (5, cid)]
  Gen.frequency [(20, pure text), (2, genSpoil text),
    -- A text at the 128 characters that EthLib reads, and past them.
    (1, (fun (n : Nat) => String.ofList (List.replicate (n - text.length) '1') ++ text) <$>
      Gen.element [127, 128, 129, 200])]

/-- The text of a peer ID as a generator writes it: of a multihash that is often no peer ID. -/
def genPeerText : Gen String :=
  genPeerTextOf genMultihash

/-- The text of a peer ID in an address: mostly of a multihash that a peer ID can be. -/
def genPeerField : Gen String :=
  Gen.frequency [(3, genPeerTextOf genPeerMultihash), (1, genPeerText)]

/-- The part of the text of a peer ID at fault, in the words of the oracle. -/
def peerFault : Libp2p.PeerIdTextError → String
  | .unknownPrefix => "prefix"
  | .unsupportedMultibase _ => "unsupported"
  | .base58 _ | .base32 _ | .base16 | .base36 _ => "digits"
  | .cidVarint _ => "cid"
  | .cidVersion _ => "version"
  | .codec _ => "codec"
  | .multihash _ => "multihash"
  | .notPeerIdMultihash _ _ => "peerid"
  | .tooLong _ => "long"
  | .peerId _ => "key"

/-! ## Multiaddrs in text -/

/-- A byte of an address: often one where the count of its decimal digits changes. -/
def genOctet : Gen UInt8 :=
  Gen.frequency [(1, Gen.element [0, 1, 9, 10, 99, 100, 127, 255]), (1, genByte)]

/-- Four bytes in dotted decimal. -/
def dotted (octets : List UInt8) : String :=
  ".".intercalate (octets.map (toString ·.toNat))

/-- The text of an IPv4 address: dotted decimal, or a text that is none. -/
def genIp4Text : Gen String :=
  Gen.frequency [
    (6, dotted <$> Gen.list (.singleton 4) genOctet),
    (1, Gen.element ["01.2.3.4", "256.1.1.1", "1.2.3", "1.2.3.4.5", "1..3.4", "1.2.3.4 ",
      " 1.2.3.4", "1.2.3.04", "0x7f.0.0.1", "127.1", "", "1.2.3.-4", "+1.2.3.4", "::1", "1.2.3.4.",
      "2130706433"])]

/-- One spelling of an IPv6 address of eight groups, among those of RFC 4291 section 2.2. -/
def genIp6Spelling (groups : List Nat) : Gen String := do
  let padded ← Gen.bool
  let upper ← Gen.bool
  let mixed ← Gen.frequency [(3, pure false), (1, pure true)]
  let field (group : Nat) : String :=
    let digits := Nat.toDigits 16 group
    let digits := if padded then List.replicate (4 - digits.length) '0' ++ digits else digits
    String.ofList (if upper then digits.map Char.toUpper else digits)
  -- Form 3: the last two groups in dotted decimal.
  let head := if mixed then groups.take 6 else groups
  let tail := if mixed then
    [dotted ((groups.drop 6).flatMap fun group => [UInt8.ofNat (group / 256), UInt8.ofNat group])]
    else []
  -- Form 2: `::` in place of a run of groups of zeros, or of a part of the run.
  let start ← Gen.nat (.constant 0 head.length)
  let size ← Gen.nat (.constant 0 ((head.drop start).takeWhile (· == 0)).length)
  let fields := head.map field
  if size = 0 then pure (":".intercalate (fields ++ tail))
  else
    let left := ":".intercalate (fields.take start)
    let right := ":".intercalate (fields.drop (start + size) ++ tail)
    pure s!"{left}::{right}"

/-- The text of an IPv6 address: any spelling of one, or a text that is none. -/
def genIp6Text : Gen String :=
  let group := Gen.frequency [(4, pure 0), (1, Gen.nat (.constant 1 15)),
    (2, Gen.nat (.constant 0 0xffff)), (1, pure 0xffff)]
  Gen.frequency [
    (6, Gen.list (.singleton 8) group >>= genIp6Spelling),
    -- An address that embeds an IPv4 one: mapped, compatible, and translated.
    (2, do
      let pre ← Gen.element [[0, 0, 0, 0, 0, 0xffff], [0, 0, 0, 0, 0, 0],
        [0x64, 0xff9b, 0, 0, 0, 0], [0, 0, 0, 0, 0xffff, 0]]
      genIp6Spelling (pre ++ (← Gen.list (.singleton 2) group))),
    (1, Gen.element ["::1::", "1:2:3:4:5:6:7:8:9", "12345::", "::g", "1:2:3:4:5:6:7", ":::", "",
      "::1%eth0", "[::1]", "1.2.3.4", "::1.2.3", "::01.2.3.4", "1:2:3:4:5:6:7:1.2.3.4", ":1", "1:",
      "1:2:3:4:5:6:7:8::", "::1.2.3.4:1", "::ffff:256.1.1.1", " ::1", "::1 ", "0x1::"])]

/-- The text of a port: decimal below 2^16, a number past it, or a text that is no number. -/
def genPortText : Gen String :=
  Gen.frequency [
    (16, toString <$> Gen.frequency [(1, Gen.element [0, 1, 9, 10, 80, 9000, 65535]),
      (1, Gen.nat (.constant 0 65535))]),
    (2, toString <$> Gen.element [65536, 65537, 99999, 100000, 2 ^ 32 + 80, 2 ^ 64 + 80]),
    (2, Gen.element ["080", "00", "+80", "-1", "-0", " 80", "80 ", "8_0", "", "0x50", "1e3",
      "065535", "000001", "80.0", String.singleton (Char.ofNat 0x663),
      String.ofList [Char.ofNat 0xff18, Char.ofNat 0xff10]])]

/-- The fields of a component in text: its name, then its value if it has one. -/
def genFields : Gen (List String) :=
  Gen.frequency [
    (3, (["ip4", ·]) <$> genIp4Text),
    (3, (["ip6", ·]) <$> genIp6Text),
    (3, (["tcp", ·]) <$> genPortText),
    (3, (["udp", ·]) <$> genPortText),
    (2, pure ["quic-v1"]),
    (3, (["p2p", ·]) <$> genPeerField),
    -- A name of the table that EthLib does not read, a name with no value, and no name.
    (2, Gen.element [["dns4", "example.com"], ["quic"], ["IP4", "1.2.3.4"], ["tcp"], [""], ["ip4"],
      ["ipfs", "QmYyQSo1c1Ym7orWxLYvCrM2EmxFTANf8wXmmE7DWjhx5N"], ["p2p"], ["quic-v1", "1"],
      ["sctp", "80"], ["p2p-circuit"], ["tls"], [" tcp", "80"], ["tcp ", "80"], ["udp6", "80"],
      ["Quic-V1"], ["421", "11"], ["4", "1.2.3.4"]])]

/-- A multiaddr in text as a generator writes it. -/
def genMultiaddrText : Gen String := do
  let fields ← Gen.frequency [
    -- The address of a consensus node: an IP address, a port of TCP or of QUIC, and a peer ID.
    (12, do
      let ip ← Gen.choice [(["ip4", ·]) <$> genIp4Text, (["ip6", ·]) <$> genIp6Text]
      let transport ← Gen.choice [(["tcp", ·]) <$> genPortText,
        (["udp", ·, "quic-v1"]) <$> genPortText, (["udp", ·]) <$> genPortText]
      let peer ← Gen.frequency [(1, pure []), (2, (["p2p", ·]) <$> genPeerField)]
      pure (ip ++ transport ++ peer)),
    (12, List.flatten <$> Gen.list (.constant 1 4) genFields),
    (1, pure [])]
  -- The slash that starts a text, and what a text has no place for after its last field.
  let lead ← Gen.frequency [(20, pure "/"), (1, pure ""), (1, pure "//")]
  let tail ← Gen.frequency [(20, pure ""), (1, pure "/"), (1, Gen.element [" ", "\n", "//"])]
  let text := lead ++ "/".intercalate fields ++ tail
  Gen.frequency [(16, pure text), (1, genSpoil text)]

/-- The part of a multiaddr at fault, in the words of the oracle. -/
def fault : Libp2p.Multiaddr.MultiaddrError → String
  | .empty => "empty"
  | .noLeadingSlash => "slash"
  | .unknownName _ => "name"
  | .missingValue _ => "missing"
  | .ip4 _ => "ip4"
  | .ip6 _ => "ip6"
  | .port _ => "port"
  | .peerIdText _ => "p2p"
  | .varint _ => "varint"
  | .unknownCode _ => "code"
  | .truncated _ => "truncated"
  | .peerId _ => "peerid"

/-- EthLib's reading of a multiaddr in the words of the oracle: its bytes, then its text. -/
def render (read : Except Libp2p.Multiaddr.MultiaddrError Libp2p.Multiaddr) : String :=
  match read with
  | .ok multiaddr =>
    let bytes : ByteArray := ⟨(Libp2p.Multiaddr.encode multiaddr).toArray⟩
    s!"{hex bytes} {word (Libp2p.Multiaddr.toText multiaddr)}"
  | .error error => s!"error {fault error}"

/-- Check that a multiaddr that EthLib read is written back, and read again, in both forms. -/
def roundTrip (multiaddr : Libp2p.Multiaddr) : TestT IO Unit := do
  ensure ((Libp2p.Multiaddr.fromText (Libp2p.Multiaddr.toText multiaddr)).toOption
    == some multiaddr) "the text that EthLib writes does not read back"
  ensure ((Libp2p.Multiaddr.decode (Libp2p.Multiaddr.encode multiaddr)).toOption
    == some multiaddr) "the bytes that EthLib writes do not read back"

/-! ## Multiaddrs in binary -/

/-- A component in binary as a generator writes it. -/
def genComponentBytes : Gen (List UInt8) :=
  Gen.frequency [
    (3, (0x04 :: ·) <$> genByteList (.singleton 4)),
    (3, (0x06 :: ·) <$> genByteList (.singleton 2)),
    (3, ([0x91, 0x02] ++ ·) <$> genByteList (.singleton 2)),
    (3, (0x29 :: ·) <$> genByteList (.singleton 16)),
    (2, pure [0xcd, 0x03]),
    -- A peer ID: its size, which may be wrong by one or not minimal, then a multihash.
    (5, do
      let multihash ← Gen.frequency [(3, genPeerMultihash), (1, genMultihash)]
      let size ← Gen.frequency [(8, pure [UInt8.ofNat multihash.length]),
        (1, Gen.element [[UInt8.ofNat (multihash.length + 1)], [UInt8.ofNat (multihash.length - 1)],
          [0x80 ||| UInt8.ofNat multihash.length, 0x00]])]
      pure ([0xa5, 0x03] ++ size ++ multihash)),
    -- A code that EthLib does not read, among them `dns4` and `quic`, or that is no minimal varint.
    (2, Gen.element [[0x00], [0x05], [0x35], [0x36, 0x03, 0x61, 0x62, 0x63], [0xcc, 0x03],
      [0x84, 0x00, 1, 2, 3, 4], [0x80], [0xa5, 0x83, 0x00, 0x02, 0x00, 0x00], [0xa5, 0x03],
      [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x01],
      -- A peer ID of 2^63 - 1 bytes, the largest size that a varint holds.
      [0xa5, 0x03, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f, 0x00, 0x00]])]

/-- A multiaddr in binary as a generator writes it: components, and now and then a cut end. -/
def genMultiaddrBytes : Gen ByteArray := do
  let all := (← Gen.frequency [(15, Gen.list (.constant 1 5) genComponentBytes),
    (1, pure [])]).flatten
  let cut ← Gen.frequency [(10, pure 0), (1, Gen.nat (.constant 1 3))]
  pure ⟨(all.take (all.length - cut)).toArray⟩

/-! ## Multibase -/

/-- The digits that follow a prefix that EthLib reads, in both cases where the base has two. -/
def digitsOf : Char → List Char
  | 'f' | 'F' => "0123456789abcdefABCDEF".toList
  | 'b' | 'B' => "abcdefghijklmnopqrstuvwxyz234567ABCDEFGHIJKLMNOPQRSTUVWXYZ".toList
  | 'k' | 'K' => "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ".toList
  | _ => "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz".toList

/-- A multibase text as a generator writes it. -/
def genMultibaseText : Gen String := do
  let text ← Gen.frequency [
    -- The text of bytes in a base, in the case of the base or in another.
    (5, do
      let base ← Gen.element bases
      genCase (String.ofList (Multibase.encode base (← genLeadingZeros)))),
    -- Digits of the alphabet of a prefix, of any count.
    (4, do
      let pre ← Gen.element ['f', 'F', 'b', 'B', 'k', 'K', 'z']
      pure (String.ofList (pre :: (← Gen.list (.linear 0 20) (Gen.element (digitsOf pre)))))),
    -- Another prefix of the table, a reserved one, and a character outside the table.
    (2, do
      let pre ← Gen.element ['0', '7', '9', 'v', 'V', 't', 'T', 'c', 'C', 'h', 'R', 'Z', 'm', 'M',
        'u', 'U', 'p', Char.ofNat 0x1F680, '1', 'Q', '/', Char.ofNat 0, 'a', 'x', ' ', 'G']
      pure (String.ofList (pre :: (← Gen.list (.linear 0 6) (Gen.element "01ab".toList))))),
    (1, pure "")]
  Gen.frequency [(8, pure text), (1, genSpoil text)]

/-- The name of a base in the multibase table. -/
def baseName : Multibase.Base → String
  | .base16 => "base16"
  | .base16upper => "base16upper"
  | .base32 => "base32"
  | .base32upper => "base32upper"
  | .base36 => "base36"
  | .base36upper => "base36upper"
  | .base58btc => "base58btc"

/-! ## The properties -/

/-- A multiaddr in text reads as the grammar, the protocol table and addressing say.

Its bytes and its canonical text are the model's, and so is the part at fault of a text refused.

A multiaddr that is read is written back, and read again, in both forms. -/
def multiaddrText (oracle : Oracle) : Property IO := propertyM do
  let text ← forAll genMultiaddrText
  pure do
    let read := Libp2p.Multiaddr.fromText text
    let got := render read
    judge got (← oracle.ask ["multiaddr_text", word text])
    if let .ok multiaddr := read then roundTrip multiaddr
    classify "the text is read" (!got.startsWith "error")
    classify "a text of three components or more is read" (read.toOption.any (3 ≤ ·.length))
    classify "the canonical text is another than the text read"
      (read.toOption.any (Libp2p.Multiaddr.toText · != text))
    for part in ["empty", "slash", "name", "missing", "ip4", "ip6", "port", "p2p"] do
      classify s!"refused: {part}" (got == s!"error {part}")

/-- A multiaddr in binary reads as the grammar, the protocol table and addressing say.

Its canonical text is the model's, and so is the part at fault of bytes refused.

Each varint is minimal, so the bytes read are the bytes that EthLib writes back. -/
def multiaddrBytes (oracle : Oracle) : Property IO := propertyM do
  let bytes ← forAllWith hex genMultiaddrBytes
  pure do
    let read := Libp2p.Multiaddr.decode bytes.toList
    let got := render read
    judge got (← oracle.ask ["multiaddr_bytes", hex bytes])
    if let .ok multiaddr := read then roundTrip multiaddr
    classify "the bytes are read" (!got.startsWith "error")
    classify "bytes of three components or more are read" (read.toOption.any (3 ≤ ·.length))
    for part in ["empty", "varint", "code", "truncated", "peerid"] do
      classify s!"refused: {part}" (got == s!"error {part}")

/-- A multibase text reads as the table and the definition of each base say.

Base16, base32 and base36 read either case, and each byte string has one text in a case. -/
def multibaseRead (oracle : Oracle) : Property IO := propertyM do
  let text ← forAll genMultibaseText
  pure do
    let got := match Multibase.decode text.toList with
      | .ok bytes => hex ⟨bytes.toArray⟩
      | .error .notMultibase => "error prefix"
      | .error (.unsupported _) => "error unsupported"
      | .error _ => "error digits"
    judge got (← oracle.ask ["multibase_decode", word text])
    classify "the text is read" (!got.startsWith "error")
    for part in ["prefix", "unsupported", "digits"] do
      classify s!"refused: {part}" (got == s!"error {part}")

/-- Each base writes the text that the model and py-multibase write, and reads it back. -/
def multibaseWrite (oracle : Oracle) : Property IO := propertyM do
  let base ← forAll (Gen.element bases)
  let bytes ← forAllWith (fun bytes => hex ⟨bytes.toArray⟩) genLeadingZeros
  pure do
    let text := Multibase.encode base bytes
    let answer ← oracle.ask ["multibase_encode", baseName base, hex ⟨bytes.toArray⟩]
    s!"{word (String.ofList text)} same" === answer
    ensure ((Multibase.decode text).toOption == some bytes) "the text does not read back"
    classify "the bytes start with a zero byte" (bytes.head? == some 0)

/-- Base58btc writes and reads as an independent codec and the package `base58` do. -/
def base58 (oracle : Oracle) : Property IO := propertyM do
  let bytes ← forAllWith hex ((fun (bytes : List UInt8) => (⟨bytes.toArray⟩ : ByteArray)) <$>
    genLeadingZeros)
  let digits ← forAll (Gen.zipWith (fun ones rest => List.replicate ones '1' ++ rest)
    (Gen.frequency [(2, pure 0), (1, Gen.nat (.constant 1 3))])
    (Gen.list (.linear 0 30) (Gen.element (digitsOf 'z'))))
  let text ← forAll (Gen.frequency [(4, pure (String.ofList digits)),
    (1, genSpoil (String.ofList digits))])
  pure do
    s!"{word (Base58.encode bytes)} same" === (← oracle.ask ["base58_encode", hex bytes])
    ensure ((Base58.decode (Base58.encode bytes)).toOption == some bytes)
      "the text does not read back"
    let got := match Base58.decode text with
      | .ok out => hex out
      | .error _ => "error digits"
    judge got (← oracle.ask ["base58_decode", word text])
    classify "the text is read" (!got.startsWith "error")

/-- The text of a peer ID names the multihash that peer-ids says, or is refused for the same part.

The legacy text is base58btc, and the other is a CIDv1 of the multicodec `libp2p-key`. -/
def peerText (oracle : Oracle) : Property IO := propertyM do
  let text ← forAll genPeerText
  pure do
    let got := match Libp2p.multihashOfText text with
      | .ok id => hex id
      | .error error => s!"error {peerFault error}"
    let answer ← oracle.ask ["peerid_text", word text]
    -- EthLib refuses a text of more than 128 characters unread, and the longest peer ID has 93.
    --
    -- So the model, which has no such bound, must refuse it too, for whatever part.
    if got == "error long" then
      ensure (answer.startsWith "error") "a text of more than 128 characters is a peer ID"
    else judge got answer
    classify "a legacy text is read" (!got.startsWith "error" && (text.startsWith "1" ||
      text.startsWith "Qm"))
    classify "a CID text is read" (!got.startsWith "error" && !(text.startsWith "1" ||
      text.startsWith "Qm"))
    for part in ["prefix", "unsupported", "digits", "cid", "version", "codec", "multihash",
        "peerid", "long"] do
      classify s!"refused: {part}" (got == s!"error {part}")

/-- EthLib writes both texts of a peer ID as the model and py-cid do, and reads them back.

The peer ID of a secp256k1 key reads back to the key from either text. -/
def peerWrite (oracle : Oracle) : Property IO := propertyM do
  let multihash ← forAllWith hex ((fun (bytes : List UInt8) => (⟨bytes.toArray⟩ : ByteArray)) <$>
    genPeerMultihash)
  let sk ← forAll genSecret
  pure do
    let point := publicOf sk
    for id in [multihash, Libp2p.peerId point] do
      let legacy := Libp2p.peerIdText id
      let cid := Libp2p.peerIdCidText id
      s!"{word legacy} {word cid} same" === (← oracle.ask ["peerid_write", hex id])
      ensure ((Libp2p.multihashOfText legacy).toOption == some id)
        "the legacy text does not read back"
      ensure ((Libp2p.multihashOfText cid).toOption == some id) "the CID text does not read back"
    let own := Libp2p.peerId point
    for text in [Libp2p.peerIdText own, Libp2p.peerIdCidText own] do
      ensure ((Libp2p.decodePeerIdText text).toOption == some point) "the key does not read back"

/-- The properties of this module that hold. -/
def passing (oracle : Oracle) (cases : Nat) : List (String × Property IO) := [
  ("multiaddr: a text reads as the grammar and the protocol table say",
    (multiaddrText oracle).withTests cases),
  ("multiaddr: bytes read as the grammar and the protocol table say",
    (multiaddrBytes oracle).withTests cases),
  ("multibase: a text reads as the table says", (multibaseRead oracle).withTests cases),
  ("multibase: each base writes the text of the references",
    (multibaseWrite oracle).withTests cases),
  ("base58: bytes and text against an independent codec", (base58 oracle).withTests cases),
  ("peer id: a text names the multihash that peer-ids says", (peerText oracle).withTests cases),
  ("peer id: both texts are written as the references write them",
    (peerWrite oracle).withTests (min cases 200))]

end NetworkingProperty.Addresses
