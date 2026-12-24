# Networking: findings of the property tests

The driver is `Property/Networking.lean`, with its modules under `Property/Networking/`.
The references are `oracle/networking.py` and the `oracle/networking_*.py` it loads.
Their packages are in `oracle/requirements-networking.txt`.

```bash
cd tests/property
lake build networking-property
lake exe networking-property 1000
```

The last run was at 1,000 cases, on upstream master of 2026-12-11: 59 properties passed, 41,141 cases in all, in about 30 seconds.
Six properties of the group `networking: findings` fail by design, and their reports are the evidence below.
No property found a place where EthLib computes something other than its cited source, apart from one documented and deliberate choice (finding 3).
Two inputs are refused by EthLib and read by the Rust `snap` crate; both are OPEN.

## What was tested

| Property | EthLib definitions | Reference | Cases | Result |
| --- | --- | --- | --- | --- |
| snappy: a block decompresses as the format says | `Snappy.decompress` | decoder written from `format_description.txt` | 1000 | pass |
| snappy: a block decompresses as cramjam's | `Snappy.decompress` | cramjam 2.14.0 (Rust `snap`) | 1000 | pass |
| snappy: any bytes decompress as the format says | `Snappy.decompress` | the same decoder | 1000 | pass |
| snappy: cramjam reads EthLib's block | `Snappy.compress`, `emitCopies`, `emitLiteral` | cramjam | 1000 | pass |
| snappy: EthLib reads cramjam's block | `Snappy.decompress` | cramjam | 1000 | pass |
| snappy: a block stays within 32 + n + n / 6 | `Snappy.compress` | the bound of `snappy.cc` | 1000 | pass |
| snappy: the masked CRC-32C | `Snappy.maskedCrc` | `crc32c` and `framing_format.txt` §3 | 1000 | pass |
| snappy: a stream decodes as the format says | `Snappy.decodeFrames` | decoder written from `framing_format.txt` | 1000 | pass |
| snappy: a stream decodes as cramjam's | `Snappy.decodeFrames` | cramjam | 1000 | pass |
| snappy: the chunk limit of 65536 bytes | `Snappy.decodeFrames`, `maxChunkLength` | the same decoder | 30 | pass |
| snappy: cramjam reads EthLib's stream | `Snappy.encodeFrames`, `encodeFramesUncompressed` | cramjam | 1000 | pass |
| snappy: EthLib reads cramjam's stream | `Snappy.decodeFrames` | cramjam | 1000 | pass |
| varint: the consensus varint decodes | `Encoding.Varint.decode` | reader written from the consensus rules | 1000 | pass |
| varint: the consensus varint encodes | `Encoding.Varint.encode` | the same reader | 1000 | pass |
| varint: the unsigned varint of libp2p | `Encoding.Uvarint.decode` | reader written from the multiformats text | 1000 | pass |
| quic: an integer decodes as aioquic's | `Quic.Varint.decode` | aioquic 1.8.0 | 1000 | pass |
| quic: an integer encodes as aioquic's | `Quic.Varint.encode`, `encodeWith` | aioquic | 1000 | pass |
| quic: a packet number, RFC 9000 A.3 | `Quic.Packet.decodePacketNumber` | the pseudocode of A.3, and aioquic | 1000 | pass |
| quic: Initial secrets and packet keys | `Quic.initialSecrets`, `packetKeys` | aioquic | 300 | pass |
| quic: packet protection is aioquic's | `Quic.Protection.protect`, `unprotect`, `Quic.Packet.encode` | aioquic | 300 | pass |
| enr: a signed record is the reference's | `Enr.makeRecordV4`, `signV4`, `Enr.encode` | EIP-778 with `rlp` and libsecp256k1 | 300 | pass |
| enr: a record with a rule broken | `Enr.decode`, `verifyV4`, `nodeId` | the same | 300 | pass |
| enr: the limit of 300 bytes | `Enr.decode`, `makeRecordV4` | the same | 30 | pass |
| enr: the text form | `Enr.toText`, `fromText` | round trip, and the rules of the EIP | 100 | pass |
| discv4: a packet is the reference's | `Discv4.encode` | `discv4.md` with libsecp256k1 | 300 | pass |
| discv4: a packet with tweaked data | `Discv4.decode` | `discv4.md`, EIP-8, EIP-868 | 300 | pass |
| discv4: a changed signature | `Discv4.decode`, `Rlpx.recoverSigner` | libsecp256k1 | 300 | pass |
| discv5: the logarithmic distance | `Discv5.logDistance` | bit length of the XOR | 1000 | pass |
| discv5: a packet is masked as the specification says | `Discv5.Packet.encode` | `discv5-wire.md`, AES by `cryptography` | 1000 | pass |
| discv5: a packet with header fields that may not fit | `Discv5.Packet.decode` | the same | 1000 | pass |
| discv5: the sizes 63 and 1280 | `Discv5.Packet.decode` | the same | 30 | pass |
| discv5: the handshake packet and its keys | `initiateHandshake`, `sealHandshake`, `openHandshake`, `deriveKeys`, `idSign`, `ecdh` | the same, with HKDF and libsecp256k1 | 200 | pass |
| discv5: a changed ID signature | `Discv5.idVerify` | libsecp256k1 | 200 | pass |
| discv5: a message with one thing changed | `Discv5.Message.decode`, `encode` | `discv5-wire.md` with `rlp` | 1000 | pass |
| discv5: two nodes on a network that loses and damages packets (`StateMachine`) | `Discv5.sendRequest`, `receivePacket` and what they call in `Node.lean` | invariants from §Sessions of `discv5-theory.md` and the handshake packet of `discv5-wire.md` | 20000 sequences of up to 40 steps | pass |
| discv5: the answer to a FINDNODE, whole and cut into NODES messages | `Table.insert`, `Table.evict`, `findnodeResult`, `nodesMatch`, `splitNodes`, `acceptNodes` | a model from `discv5-wire.md`, and the message reader of the reference | 20000 | pass |
| rlpx: ECIES | `Rlpx.Ecies.encrypt`, `decrypt` | `rlpx.md` with `cryptography` and libsecp256k1 | 200 | pass |
| rlpx: the reference reads auth | `Rlpx.makeAuth`, `readAuth` | the same | 200 | pass |
| rlpx: the frames of one side | `Rlpx.deriveSecrets`, `writeFrame` | `rlpx.md`, "Framing" and "MAC" | 1000 | pass |
| gossip: a topic string | `Gossip.parseTopic`, `topicString` | a pattern from the networking specification | 1000 | pass |
| gossip: the name of a subnet topic | `Gossip.parseSubnetTopicName`, `subnetTopicName` | a pattern | 1000 | pass |
| gossip: the message ID | `Gossip.messageId` | `hashlib`, with cramjam deciding validity, at the payload cap of mainnet and at caps around the payload | 1000 | pass |
| gossip: the subnets of a node | `Gossip.computeSubscribedSubnets` | `compute_subscribed_subnets`, transcribed | 1000 | pass |
| gossip: the data of a message within its bounds | `Gossip.decodePayload` | the Snappy decoder, the bound of the type and the payload cap | 1000 | pass |
| reqresp: a payload reads as the consensus layer says | `ReqResp.decodePayload`, `Snappy.readFrames` | reader written from the specification, with the payload cap | 1000 | pass |
| reqresp: the reference reads EthLib's payload | `ReqResp.encodePayload`, `encodePayloadUncompressed` | the same reader | 1000 | pass |
| reqresp: a response stream reads as the consensus layer says | `ReqResp.readResponseStream`, `readSuccessChunk`, `readPayload` | reader written from the specification, with the bounds of each context | 1000 | pass |
| reqresp: each side reads the response of the other | `ReqResp.encodeResponseChunk`, `encodeResponseChunkUncompressed`, `readResponseStream` | the same reader and a writer, both over cramjam | 1000 | pass |
| reqresp: a request is taken or answered in error | `ReqResp.handleRequest` | the steps of the responder, transcribed | 1000 | pass |
| multiaddr: a text reads as the grammar and the protocol table say | `Multiaddr.fromText`, `toText`, `encode`, `parsePort`, `parseIpv4`, `parseIpv6Bytes` | model written from the multiaddr and addressing texts, over `ipaddress`; py-multiaddr 0.3.1 | 1000 | pass |
| multiaddr: bytes read as the grammar and the protocol table say | `Multiaddr.decode`, `toText`, `encode`, `peerIdOfMultihash` | the same | 1000 | pass |
| multibase: a text reads as the table says | `Multibase.decode`, `Base32.decodeList`, `BaseX.decodeList` | reader written from `multibase.csv`, RFC 4648 and `Base36.md`; py-multibase 2.1.0 | 1000 | pass |
| multibase: each base writes the text of the references | `Multibase.encode`, `encodeData`, `BaseX.encodeList` | the same | 1000 | pass |
| base58: bytes and text against an independent codec | `Base58.encode`, `Base58.decode` | a codec over Python integers; `base58` 2.2.0 | 1000 | pass |
| peer id: a text names the multihash that peer-ids says | `Libp2p.multihashOfText`, `multihashOfCidText`, `isPeerIdMultihash` | reader written from `peer-ids.md`; py-multiaddr | 1000 | pass |
| peer id: both texts are written as the references write them | `Libp2p.peerIdText`, `peerIdCidText`, `decodePeerIdText` | the same reader; py-cid 0.6.0 | 200 | pass |
| forkid: the identifier of a head | `Devp2p.Schedule.forkId` | EIP-2124 and EIP-6122 over `zlib.crc32` | 1000 | pass |
| forkid: mainnet's identifiers | `Devp2p.Schedule.mainnet`, `ChainConfig.mainnet` | the tables of the EIPs | 1000 | pass |
| forkid: the validation of a remote identifier | `Devp2p.Schedule.validatePeerForkId` | the rules of EIP-2124, as geth's filter | 1000 | pass |
| libp2p: a signature is libsecp256k1's | `Libp2p.sign`, `Serialization.Der.encodeEcdsaSignature` | coincurve 21.0.0 | 200 | pass |
| libp2p: a changed signature or key | `Libp2p.verify`, `decodeSignature`, `decodePublicKey` | coincurve (strict DER, low s) | 200 | pass |
| libp2p: the peer ID of a key | `Libp2p.peerId`, `decodePeerId` | the bytes of the peer ID specification | 100 | pass |
| noise: the XX handshake is noiseprotocol's | `Noise.writeMessage`, `readMessage`, `transport`, `encryptWithAd` | noiseprotocol 0.3.1 | 200 | pass |
| yamux: two ends of a connection against a model (`StateMachine`) | `Yamux.send`, `receive`, `step`, `Stream.apply`, `Session.put` | a model of the connection from the yamux specification | 1000 sequences of up to 80 frames | pass |
| yamux: a stream past the ACK backlog is reset | `Yamux.receive`, `reply`, `Session.refuses`, `maxAckBacklog` | the sections "ACK backlog & backpressure" and "Opening a stream" of the yamux specification | 50 | pass |
| mplex: two ends of a connection against a model (`StateMachine`) | `Mplex.send`, `receive`, `step` | a model from the mplex specification | 1000 sequences of up to 60 frames | pass |
| rlpx: frames of a session, both directions (`StateMachine`) | `Rlpx.writeFrame`, `readFrame`, `Secrets.egress`, `ingress` | what was written is read, a changed frame is refused | 300 sequences of up to 20 frames | pass |
| gossipsub: the router, scripted (`Command`, deterministic) | `receiveRpc`, `join`, `leave`, `publish`, `heartbeat`, `disconnect` | a model from gossipsub v1.0, v1.1 and v1.2 | 1 | pass |
| gossipsub: the router, random commands (`Command`, madhouse) | the same | the same | 1000 sequences of up to 15 commands | pass |
| gossipsub: the router, long sequences (`Command`, madhouse) | the same | the same | 1000 sequences of 33 scripted and up to 120 random commands | pass |
| gossipsub: the router with flood publishing (`Command`, madhouse) | the same, `floodPublish` | the same | 1000 sequences as above | pass |

The discv5 reference reproduces the vectors of `discv5-wire-test-vectors.md` when it starts: the key derivation, the ID signature and the WHOAREYOU packet.
The fork identifier reference reproduces the seventeen mainnet rows of EIP-2124 and EIP-6122 that it holds.
The QUIC reference gives the client Initial secret of RFC 9001 Appendix A.1.

### The two state machine styles

`StateMachine` is used where a specification fixes the transitions: the frames of yamux, of mplex, and of an RLPx session.
A yamux or mplex connection has two ends, and EthLib keeps the table of one end.
So the system under test is two tables, each frame is sent by one and received by the other, and the model is one table of the connection that knows nothing of ends.
The model holds the open streams only: a stream leaves once both directions are closed, and its ID never opens again.
After every frame, each end must hold exactly its view of the model: opener, ACK and FIN of each side, both windows, the highest ID that each end opened (the next ID in mplex), and in yamux the count of streams not yet answered.
A frame that its sender may send must be taken by its receiver, and one that it may not send must be refused.
The exception is a frame on a stream that has left the table: the receiver takes it and drops it, with its table unchanged, since it may have crossed a reset, as SOUNDNESS.md documents.
The ACK backlog of 256 streams is past what a sequence of 80 frames reaches, so it has a property of its own.

`Command` is used for the gossipsub router, where each event is a type with its own instance: `Tick`, `Subscribe`, `Receive`, `Graft`, `Prune`, `IHave`, `IWant`, `IDontWant`, `Disconnect`, `Join`, `Leave`, `Publish`, `Heartbeat`.
The state holds EthLib's `RouterState` and a model beside it: the seen cache with times, the message cache with ages, every backoff, the subscriptions, the fanout, the counts of the gossip of each peer, the IDONTWANTs with their times, and the outbound peers.
Each command checks what gossipsub asks of the answer and the events that the router names for the score, and then the invariants: no explicit peer in a mesh, no peer in a mesh within its backoff, no peer twice, backoffs equal to the model's, the caches answering as the model, the gossip windows, the fanout, the counts, and the peers that a message is held back from.
The limits are small so that a few commands reach them: two IHAVEs, two asked IDs and two IDONTWANT messages of a peer in a heartbeat, and two answers of a message to a peer.
Where the router may choose, the commands check the bounds and that it could not take more: the mesh after a heartbeat, the outbound quota, the best peer kept, the fanout top-up, the count of gossip targets.
The scores are fixed per peer, so every threshold is crossed: negative, below gossip, below publish, graylisted, and two explicit peers.

### What follows upstream master of 2026-12-11

No property was removed.
These statements changed with the code they test.

- yamux and mplex keep only the open streams, an ID opens once, and a frame of the peer on a stream that has left is dropped (#5151, #5153); the models do the same, and now compare the marks and the backlog too.
- A yamux stream past the ACK backlog is reset (#5142): a new property.
- The router leaves the sender out of a forward (#5442) and applies the limits of v1.1 on IHAVE and IWANT (#5126); the model counts both, and the commands draw peers 0 and 6 more often so that the limits are reached.
- The router honours IDONTWANT (#5398), names the events of the score (#5405) and has `disconnect` (#5406): two new commands, and every command checks the events.
- The payload cap is an argument (#4679, #5135): the message ID and both payload properties draw it, and the reference takes it.
  Data above the cap gets another ID than the source gives it, by a choice that EthLib writes down: a new property of the findings group, and finding 3.
- The other changes are names (#3701, #5964).

### What follows upstream master of 2026-12-23

No property was removed.
The branch was rebased onto upstream master `3f288b7a4`, and these statements changed with the code they test.

- The router records the first RPC of each peer, read or ignored, for the extensions of gossipsub v1.3 (#6562), and forgets it when the peer disconnects.
  The model keeps the same record: an RPC may change that field of the router, and the frame conditions of the commands allow nothing else new.
  No command sends extensions or partial messages (#6645), so the three events of the score that they add are never expected: see Not covered.
- A GRAFT that the outbound quota declines gets the PRUNE and the backoff of a GRAFT from a peer with a negative score (#7096), where the router answered nothing.
- A join, a publish to the fanout and a heartbeat skip the peers of `fanout[topic]` that no longer announce the topic (#6437, upstream since 2026-12-16).
  The model had not followed it: one of the two default runs of this rebase failed at a join after a peer of the fanout had unsubscribed, on the count of the mesh.
  With the rule in the three places, the three properties of random commands pass at 1,000 sequences, three runs of three.
- Mainnet activates Glamsterdam at 1800974423 (#6823), the `amsterdamTime` of the genesis file that `tests/sources.toml` pins, so the fork identifiers of mainnet have one more time and the heads drawn reach past it.
- The other changes are names (#6478, #6726, #6728, #6759).

`networking-property` exits 0 at 100 cases on this tree, with the five findings failing as designed.

### What follows upstream master of 2026-12-24

No property was removed, and none changed.
The branch was rebased onto upstream master `31d8be662`, 59 commits on.
The record of a discv5 handshake changed (#7229, #7230), and the node table, the answer to a FINDNODE and its cut into NODES messages are new (#7253, #7256, #7258).
`Discv5/Node.lean` had no property; the section on the discv5 node has the two that this day adds.

`networking-property` exits 0 at 100 cases on this tree, with 71 properties that pass and the six findings failing as designed.

### The response stream and the request of a responder

Upstream added the reader of a response stream and the handler of a request in #6559.
Three properties compare them with `oracle/networking_reqresp.py`, and one more is in the findings group.
The reference is written from the phase 0 networking specification, sections "Req/Resp interaction" and "SSZ-snappy encoding strategy", and from the Altair one for the context bytes, at the commit that `tests/sources.toml` pins.

A stream is drawn chunk by chunk, up to five chunks.
Half of the chunks are right: a success, context bytes that name a type, the length of the frames, whole frames.
One in six is right but for padding chunks in its frames, which bring them up to the bound `32 + n + n / 6` on compressed bytes and past it.
In the others each part is free: any response code, context bytes that name no type or are cut, a length beside the right one or not minimal or of ten bytes, a message of 255, 256 or 257 bytes, and any frames of the Snappy generator.
The bounds of each context and the payload cap are wide, or sit at the size of a payload of the stream and one beside it.
The count of chunks asked for is past the stream or within it, and the stream is cut now and then.

The comparison is of the chunks read, as context bytes and payload, and of the reason for stopping.
The reason is the end of the stream, the count, an error code with its message, or a chunk that fails, with the part that fails: the context bytes, the header or the payload.
The specification orders those parts, since the header is validated before the payload is read.

The reference makes four choices where the text leaves one, each as EthLib documents its own:

- The length prefix must be minimal, which the text only recommends.
- The stream identifier is read even for a length of zero: finding 2.
- At the end of the stream the reason is the end, even when the count is reached too.
- A length whose bound on compressed bytes passes 64 bits is a failure of the payload.
  EthLib reports it with the header (`arith`), after it took the length as within its bounds.

The second property writes a response with EthLib and reads it with a reader over cramjam, and the other way.
No payload is empty there.
The third draws a request as the payload property does, and also a few bytes with no form, for a protocol with request content and for one without.

At 30,000 cases the three properties pass, in 50 seconds for the five properties named `reqresp`.
With them the driver has 62 properties that pass and six that fail by design.

### Multiaddrs, multibase and the texts of a peer ID

Upstream added the two texts of a peer ID in #6565, with base58, base36 and multibase, and multiaddrs in #6599.
Seven properties compare them with `oracle/networking_multiaddr.py`.

The reference is a model written from the texts that EthLib cites, at the commits it cites: the multiaddr grammar and `protocols.csv`, `multibase.csv` and `Base36.md`, the sections on text of `peer-ids.md`, addressing, RFC 4648 and the unsigned varint.
It reads addresses with Python's `ipaddress`, base32 with `base64`, and base58 and base36 as one Python integer.
Beside each answer it says what a library makes of the same input: py-multiaddr 0.3.1, py-multibase 2.1.0, `base58` 2.2.0 or py-cid 0.6.0.
A property fails when a library reads another value than the model, and it tallies the inputs that only one of the two reads.

A multiaddr in text is the address of a consensus node in half of the cases: an IP address, a TCP port or QUIC over a UDP port, and a peer ID.
In the others it is one to four components of any kind.
An IPv4 address is dotted decimal with bytes where the count of digits changes, or one of sixteen texts that are none.
An IPv6 address is eight groups in any spelling of RFC 4291: padded or not, either case, `::` for a run of zeros or a part of one, the last two groups in dotted decimal, and the prefixes that embed an IPv4 address.
A port is below 2^16, at it and past it, or a text with a sign, a leading zero, a space, or digits outside ASCII.
Names of the table that EthLib does not read, names with no value, and an empty field stand where a component should.
The text loses its first slash or gains one, ends in a slash or a space, and has one character replaced, removed or added.

A multiaddr in binary is one to five components, or none, each of the six protocols with a value of the right size, cut at the end now and then.
The size of a peer ID is right, wrong by one, not a minimal varint, or 2^63 - 1.
A code is also one that EthLib does not read (`dns4`, `quic`), or no minimal varint.

A multihash is one that a peer ID can be in three cases of five: the identity of 0 to 42 bytes, with 36 and 37 for the keys of Ed25519 and secp256k1, or a SHA-256 digest.
The others are an identity of 43 or 44 bytes, a SHA-256 digest of 0, 31 or 33 bytes, SHA-1 and SHA-512, a size that is wrong or not minimal, and a few bytes.
Its text is the legacy one, or a CID in one of the seven bases, in the case of the base or another, with a version, a multicodec or a prefix that may be wrong.
A text is also padded to 127, 128, 129 and 200 characters.

The comparison is of the bytes and the canonical text of an input that is read, and of the part at fault of one that is refused.
For a multiaddr the parts are those of `MultiaddrError`, and for a peer ID the prefix, the digits, the varints of the CID, its version, its multicodec, the layout of the multihash, and whether a peer ID can be it.
A multiaddr that is read is also written and read again in both forms.

The model makes these choices where the texts leave one, each as EthLib documents its own:

- One text for each port: decimal, with no sign and no leading zero.
  Addressing says only that a port is a 16-bit unsigned integer.
- No field after the last value: `/tcp/80/` is refused, since the grammar `(/<name>/<value>)+` has no trailing slash.
- Base32 without padding must have unused bits of zero, which RFC 4648 section 3.5 lets a decoder require.
- A peer ID is the identity multihash of at most 42 bytes or a SHA-256 digest of 32 bytes.
  The text says how to compute a peer ID, not which multihashes to read as one.
- Six protocols and seven bases, EthLib's own scope.
  Base64 (`m`, `u`, `U`), final in the table, is refused as unsupported, so a peer ID as a CID in base64 is not read.

py-multiaddr reads what the model and EthLib refuse in one text in five: the empty text and no bytes, a text without its first slash or with an empty field, a port as `+80`, `080` or with digits outside ASCII, the other protocols of the table, varints that are not minimal, and as a peer ID any multihash of the two functions and any CID.
It keeps a CID whole as the value of `p2p`, where addressing keeps the multihash, and it writes `::102:304` as `::1.2.3.4`; the model reads its text back and counts both as the same value.
It refuses two things that are read here: a CID in base36 of mixed case, and the CID of the identity multihash of no bytes.
py-multibase reads base32 of any length and with unused bits set, and the character U+0000 as a prefix, which the table reserves; it refuses base36 in a case other than the one of its prefix.
`base58` reads a text with white space after it.

At 30,000 cases the seven properties pass, in 39 seconds.
With them the driver has 69 properties that pass and six that fail by design.

### The discv5 node, its table and its FINDNODE answers

`Property/Networking/Discovery.lean` has two properties.

The first is a `StateMachine` of two nodes of `Node.lean` and of the packets on their way.
A run draws for each node a key, a sequence number, whether it holds the other's key, and the number that it holds of the other's record.
It also draws the record that the node sends: its own, the signed record of another key, or its own with one bit of the signature changed.
A step sends a request, lets a packet arrive (once, again, or with one bit changed) or loses it, lets time pass, or empties what a node keeps.
A step may also bring bytes of no node, or a WHOAREYOU that mirrors the nonce of no request.
One step more, `settle`, drops the packets on their way, waits out the handshake timeout, sends one small request and lets every packet arrive.
The steps ask for this:

- No packet is over 1280 bytes, and the other node reads the header of each packet that answers a whole one.
- No key seals two packets under one nonce.
  In half of the runs every nonce ends in the same 8 bytes, as from a source of random bytes that fails, so only the counter of a session keeps them apart.
- A handshake packet has the record of its sender when the `enr-seq` of the challenge is zero or below the sender's number, and none when the two numbers match.
  Above the sender's number, step 3 of the theory and the wire text differ, and both are taken.
- A message or a handshake with one bit changed changes no session, meets no request, and gets at most a WHOAREYOU back.
  A WHOAREYOU is not authenticated, so a changed one is held to the rule of the record alone.
- Bytes of no node, and a WHOAREYOU for no request, change nothing and get nothing back.
- After `settle` the request is answered, and the two nodes hold one session, each on its side: the one that both held, or the one of a single handshake.
  A handshake whose record does not verify is not answered, even by a node that holds the sender's key (#7230).
  Then a request of either node takes two packets, and no challenge.

The second property builds the table of a node that sees some of 39 others, up to 140 times, each with a signed record.
A full bucket drops its oldest node every other time.
Each bucket holds at most 16 nodes, of its distance alone, and the table holds no node twice.
The answer to a FINDNODE is read against the nodes of the table taken by `logDistance`, not by their bucket.
It has the nodes that answered a PING at the distances asked for, the own record first for distance 0, 16 at most, none twice, and `nodesMatch` takes it.
Cut into NODES messages of 1 to 5 records, the messages hold the answer in order with the total in each, and `acceptNodes` keeps the first `limit` of them.
Each fits one packet, and the reference reads each as it was written.

At 20,000 cases both pass, in 346 seconds.
With them the driver has 71 properties that pass and six that fail by design.

The machine met three things that are no finding.

- Two nodes that send a request to each other at once both answer a challenge, and each ends on the session of the other's handshake.
  The two sessions do not agree, so neither answer opens, and each node sends a new challenge that the other ignores: it mirrors the nonce of an answer, not of a request.
  A request sent before those challenges run out gets the same challenge again and no answer; one sent after is answered.
  The texts say nothing of two handshakes that cross.
  2.8% of the runs meet two sessions that do not agree, 13.0% have both nodes challenge the other, and every `settle` after them ends on one session.
- A WHOAREYOU is masked under the first 16 bytes of the node ID that it goes to, so a node reads one made for another ID that shares them.
  One bit changed in the last 16 bytes of the source ID of a request makes such a challenge.
  The node that sent the request takes it and sends a handshake, which the other node drops: its challenge is kept under the other ID.
- With the same 8 bytes at the end of every nonce, the nonce of an answer in one session can be that of a pending request under another key.
  A challenge for the answer then starts a handshake for the request.
  With 8 random bytes the chance is 2^-64 for each pair.

## The properties of the response stream were checked with faults

Each fault was seeded in EthLib in place, the driver was built and run at 300 cases with `HEDGEHOG_ONLY=reqresp`, and the file was restored.
A run with a fault must fail, which says that a property reads that rule.

| Fault | The property that failed | The shrunk case |
| --- | --- | --- |
| `readResponseStream` reads an error message at the payload cap, not at 256 bytes | a response stream, after 43 cases | `01 80 ff 06 00 00 73 4e 61 50 70 59`, a length of 114,560: EthLib `code 1 invalid-payload`, the reference `code 1 invalid-header` |
| `readResponseStream` reads one chunk past the count asked for | a response stream, after 4 cases | one empty success with a count of 0: EthLib `-:- end`, the reference `- count` |
| `readPayload` reads frames past `32 + n + n / 6` bytes | a response stream, after 53 cases | a payload of one byte behind two padding chunks, 34 bytes of frames: EthLib reads the chunk, the reference `invalid payload` |
| `handleRequest` takes a request of one byte for a protocol without content | a request, after 43 cases | the request `00`: EthLib the empty payload, the reference an error |
| `encodeResponseChunk` leaves the context bytes out | each side reads the other, after 38 cases | a success with the context `a1a1a1a1`: the reference `invalid context` |

The other properties named `reqresp` passed in each of those runs.

## The properties of the discv5 node and of FINDNODE were checked with faults

Each fault was seeded as above, and the driver was run at 1,000 cases with `HEDGEHOG_ONLY` set to the two properties.

| Fault | The property that failed | The shrunk case |
| --- | --- | --- |
| `receiveWhoareyou` leaves the record out at `enr-seq` zero, as before #7229 | two nodes, after 24 cases | two nodes of number 0 that hold no record of each other, and one `settle`: the handshake leaves out the record that was asked for |
| `handshakeKey` takes the key that the node holds before the record, as before #7230 | two nodes, after 4 cases | a node sends the record of another key to one that holds its key, and one `settle`: the handshake is answered |
| `recordKey` does not check the signature of the record | two nodes, after 31 cases | a node sends its record with one bit of the signature changed, and one `settle`: the handshake is answered |
| `receiveWhoareyou` starts the session at counter 0 | two nodes, after 20 cases | one `settle` with the same tail: the handshake and the next request are sealed under one key and nonce |
| `receiveHandshake` keeps the challenge that a handshake answered | two nodes, after 354 cases | a request and its handshake that both arrive twice, with the same tail: two answers under one key and nonce |
| `sendRequest` keeps the nonce of the next counter for its request | two nodes, after 59 cases | a handshake that is lost, then `settle`: the challenge mirrors no request, and the request is not answered |
| a challenge is pending for 1,000,000 seconds | two nodes, after 56 cases | a challenge that is lost, then `settle`: the node sends the old challenge again, and the request is not answered |
| `receiveWhoareyou` takes a WHOAREYOU of any nonce | two nodes, after 5 cases | a request, then a WHOAREYOU for no request: the node sends a handshake |
| `findnodeResult` gives the nodes that never answered a PING | the answer to a FINDNODE, after 4 cases | one such node at distance 256: 1 record, the model 0 |
| `findnodeResult` keeps 17 records | the answer to a FINDNODE, after 8 cases | 16 nodes and the own record, the distances 252, 0, 255, 256: 17 records, the model 16 |
| `findnodeResult` reads a distance as often as it is asked for | the answer to a FINDNODE, after 15 cases | one node, the distances 254, 252, 252, 252, 252, 254: 2 records, the model 1 |
| `findnodeResult` puts the own record last | the answer to a FINDNODE, after 2 cases | one node, the distances 255, 0: the own record is not first |
| `splitRecords` cuts a last group of exactly `perMessage` records in two | the answer to a FINDNODE, after 6 cases | 9 records, one to a message: 10 messages, the model 9 |
| `bucketIndex` numbers the buckets from the far end | the answer to a FINDNODE, after 1 case | one node: bucket 2 holds a node of another distance |

In each run the other property of the two passed.

## The properties of addresses and peer IDs were checked with faults

Each fault was seeded as above, and the driver was run at 300 cases with `HEDGEHOG_ONLY` set to `multiaddr`, `multibase`, `base58` or `peer id`.

| Fault | The property that failed | The shrunk case |
| --- | --- | --- |
| `parsePort` reads a port up to 2^16 | a multiaddr in text, after 30 cases | `/ip4/0.0.0.0/tcp/65536/p2p/11`: EthLib the port 0, the reference `error port` |
| `fromText` skips the empty fields | a multiaddr in text, after 22 cases | `//ip4/0.0.0.0/tcp/0`: EthLib reads it, the reference `error name` |
| `decode` reads no bytes as no components | a multiaddr in binary, after 22 cases | no bytes: the reference `error empty` |
| `readValue` takes any bytes as a peer ID | a multiaddr in binary, after 6 cases | `a5 03 2d 00 2b` and 43 bytes, an identity past 42 bytes: the reference `error peerid` |
| `Base32.decodeGroup` reads unused bits that are not zero | a multibase text, after 48 cases | `baf`: EthLib `01`, the reference `error digits` |
| `BaseX.encodeList` writes no digit for a leading zero byte | each base writes, after 13 cases | the byte `00` in base36: EthLib `k`, the reference `k0` |
| `Base58.decodeDigit` reads `I` as 16 | base58, after 13 cases | `I`: EthLib `10`, the reference `error digits` |
| `isPeerIdMultihash` takes an identity of 43 bytes | a peer ID text, after 1 case | the legacy text of an identity of 43 zero bytes: the reference `error peerid` |
| `multihashOfCidText` does not check the multicodec | a peer ID text, after 28 cases | `f01700000`, the multicodec `dag-pb`: EthLib `0000`, the reference `error codec` |
| `peerIdCidText` writes base32 in uppercase | both texts are written, after 1 case | the multihash `0000`: EthLib `BAFZAAAA`, the reference `bafzaaaa` |

In each run the other properties named in `HEDGEHOG_ONLY` passed.

## Findings

### 1. A Snappy preamble of six bytes is refused (OPEN)

Definition: `preambleMaxLength` and `readPreamble`, `EthLib/Networking/Snappy/Block.lean:26` and `:81`.

Counterexample: the block `80 80 80 80 80 00`.

EthLib: `Snappy.decompress` gives `preambleTooLong`.

Reference: cramjam 2.14.0, which is the Rust `snap` crate, reads it as the empty output.

Source: `format_description.txt` §1 says "The stream starts with the uncompressed length (up to a maximum of 2^32 - 1), stored as a little-endian varint."
It sets no minimal form and no byte count.
EthLib's own comment says "The format sets no minimality rule, so 0x80 0x00 is a valid preamble for the length zero."
By that reading the six-byte form is a valid preamble too, and EthLib refuses it.
The C++ reference (`Varint::Parse32WithLimit`) reads at most five bytes, as EthLib does, so the two implementations of the format disagree with each other.
Go's `snappy.DecodedLen` reads the length with `binary.Uvarint`, as `snap` does; I did not run it.

Consequence: `Gossip.messageId` hashes such data under `MESSAGE_DOMAIN_INVALID_SNAPPY`, and a client on `snap` under `MESSAGE_DOMAIN_VALID_SNAPPY`.
The property `gossip: the message ID of a block with a padded preamble` shows the two IDs: `e903f0fd…` for EthLib and `cea86030…` for the reference.

What would decide it: whether "valid snappy" in the consensus networking specification means the C++ reference or the format text.
If the text, the reader should accept up to ten bytes and then check the range.

Command: `lake exe networking-property 100 2>&1 | grep -A8 'preamble'`.

### 2. A framed stream of no chunks is refused (OPEN)

Definition: `decodeFramesList` and `readFrames`, `EthLib/Networking/Snappy/Frame.lean:202` and `:250`; `ReqResp.decodePayload`, `EthLib/Networking/ReqResp/Encoding.lean:150`.

Counterexample: the empty stream, and the payload `00` (a length of zero with nothing after it).

EthLib: `Snappy.decodeFrames ""` gives `missingStreamIdentifier none`, and `ReqResp.decodePayload 10485760 0 100 "00"` gives the same error.

Reference: cramjam frames no data as no bytes, and reads no bytes as no data.

Source: `framing_format.txt` §4.1 says "The stream identifier is always the first element in the stream."
It does not say that a stream has an element.
The consensus specification asks only that the payload hold the declared number of SSZ bytes.
EthLib's `readFrames` documents its choice: "The stream starts with the stream identifier, which the reader reads even when `n` is 0."

Consequence: an encoder that writes the stream identifier with the first data, as `snap` does, sends an empty payload that EthLib refuses.
An empty payload is the SSZ of an empty list, such as a request for zero roots.

In a response stream the same choice shows at an error chunk with no message.
A writer over cramjam writes it as the code and a length of zero, `01 00`, and EthLib's `readResponseStream` stops with the code and no message: `errorCode invalidRequest (.error (.frame (.missingStreamIdentifier none)))`.
A reader over cramjam reads the empty message.
The requester stops at the code on both readings, so only the message differs.
The property `reqresp: an error chunk with no message (OPEN)` shows the two: `- code 1 invalid-payload` for EthLib and `- code 1 -` for the reference.
The other way round, `encodeResponseChunk` writes the stream identifier after a length of zero, and a reader that reads no byte for that length takes its first byte, `ff`, as the code of a next chunk.

What would decide it: what the clients send for an empty payload; I did not capture one.

Command: `lake exe networking-property 100 2>&1 | grep -A8 'no chunks\|no stream\|no message'`.

### 3. Data that declares more than the payload cap is hashed as raw data (OPEN: documented and deliberate)

Definition: `Gossip.messageId`, `EthLib/Networking/Gossip/MessageId.lean:82`.

Counterexample: the topic `/eth2/00000000/beacon_block/ssz_snappy` and the data `01 00 00`, a block of one zero byte, under a payload cap of 0, at Altair.

EthLib: the ID `20aff983…`, which is `MESSAGE_DOMAIN_INVALID_SNAPPY` with the three bytes as they are.

Reference: `722a5f65…`, which is `MESSAGE_DOMAIN_VALID_SNAPPY` with the byte that cramjam decompresses.

Source: `p2p-interface.md` of phase 0 at the pinned commit says "If `message.data` has a valid snappy decompression, set `message-id` to the first 20 bytes of the `SHA256` hash of the concatenation of `MESSAGE_DOMAIN_VALID_SNAPPY` with the snappy decompressed message data".
That rule names no cap.
EthLib's docstring says "Data whose Snappy preamble declares more than the cap is hashed as raw data, unlike in the source."
SOUNDNESS.md calls it a choice of EthLib: a preamble may declare `2^32 - 1` bytes, and the ID is computed before the message is validated.
Upstream made the change in pull request #5135.

Consequence: a node rejects a payload above the cap whatever its ID, so the two IDs differ only for a message that neither side takes.
A client that decompresses before it bounds keeps such a message in its seen cache under the other ID.

The property draws data that decompresses and sets the cap one byte below its payload; the reference is asked with no cap (the cap `-` of `message_id`).
The passing property `gossip: the message ID` asks the reference with the cap, so it checks the choice at caps around the payload.

Command: `HEDGEHOG_ONLY="past the payload cap" lake exe networking-property 100`.

### Documented choices that differ from implementations I know

These are not findings of a property; the properties check EthLib's documented reading.
The list of the router is empty now, and the section on multiaddrs has those of the addresses.

The router forwarded a message to every peer of the mesh, the sender included, and this list said so.
Since #5442 it leaves the sender out, and the `Receive` command asks for that.

A GRAFT declined under the outbound quota got no answer, where go-libp2p-pubsub answers with a PRUNE, and this list said so.
Since #7096 the router answers with the PRUNE and its backoff, and the model of the commands expects both.

### Harness mistakes, one line each

- cramjam refuses a literal whose length takes one to four bytes when fewer than four bytes follow its tag (`01 f0 00 00`); the C++ reference and the format accept it, so the cramjam property leaves such blocks out.
- The smallest discv5 packet is a WHOAREYOU packet, not a message packet; the size property built the wrong one.
- The rule of the handshake record was first read from the number that the other node holds of the sender; a challenge made for another node ID has `enr-seq` 0 and is read all the same when the two IDs share their first 16 bytes, so the rule is now read from the `enr-seq` of the challenge that arrived.
- The heartbeat may add `D_out` outbound peers after it fills a mesh to `D`; the command first asked for exactly `D`.
- A yamux or mplex frame that crosses a reset is taken and dropped by the end that reset, as SOUNDNESS.md says; the machines first called that a disagreement.
- The property of the ACK backlog first asked for 256 streams in the table at the end; the streams that were answered stay, so the table holds 256 and those.
- The cap of a message ID was first drawn apart from the data, so three cases in a hundred passed it, too few to ask a minimum of; the cap is now often the size of the payload or one below, and the minimum is one case in a hundred.
- Installing `eth-enr` downgraded `rlp`, `eth-keys`, `eth-utils`, `eth-typing`, `cytoolz` and `pycryptodome` in the shared `.venv`; I removed it at once and restored the listed versions (`typing_extensions` went from 4.15.0 to 4.16.0).

## Not covered

This list is of the first round, and the decoders driver has since taken most of it: see `findings/decoders.md`.

- The extensions of gossipsub v1.3 and the partial messages in the router (#6562, #6645): no command sends an Extensions control message, a partial subscription or a partial message.
  So `extensionsAfterFirst`, `unrequestedPartial`, `partialDelivery`, `publishPartial` and the partial forwarding never run here.
- `Enr.multiaddrs`, the multiaddrs of a node record, and the Python side of the multiaddrs and of the peer ID texts.
- `Quic/Frame.lean` and the decoder of `Quic/Packet.lean`: only `Packet.encode` runs, inside the protection property; aioquic's `pull_quic_header` and frame readers are the reference to use next.
- `Quic/Tls/*` and `Libp2p/Tls.lean` (about 2,000 lines): no property; they need a TLS 1.3 reference driven message by message.
- `Quic.Protection.retryTag` and the reserved-bit and length checks of `unprotect` beyond one changed byte.
- `Gossip/Rpc.lean` and `Encoding/Protobuf.lean`: no property; the `protobuf` package with the pubsub schema is the reference to use.
- `Enr/Consensus.lean` (`eth2`, `attnets`, `syncnets`, `cgc`, `nfd`) and `Enr/Eth.lean`.
- `Devp2p/P2p.lean` and `Devp2p/Session.lean`: Hello, Disconnect, capability offsets and the session phases; a `StateMachine` fits the session.
- `Libp2p/Multistream.lean` and `Upgrade.lean`; the byte codecs `Yamux.encode`/`decode` and `Mplex.encode`/`decode` (the machines use frames, not bytes).
- `Noise/Identity.lean` (the libp2p payload and its authentication) and `Noise.frame`/`unframe`; a handshake with a changed message.
- `Rlpx.makeAck`, `readAck`, `respond`, `finish`: only `auth`, ECIES, the secrets and the frames are compared.
- `Discv5.makeWhoareyou`, `readWhoareyou`, `sealMessage` and `openMessage` against a reference: they run in the machine of the two nodes, where each node reads the other; and `Discv4.recordSignedBy`.
- Of the discv5 node: a third node, a node that changes its endpoint, and the session cache and the store of challenges at their bound of 1024.
- Of the node table: the flag of a node that is seen again, which `Bucket.insert` keeps, and the order of the answer to a FINDNODE past its first record, which the text leaves open.
- `Enr.updateV4`, `Enr.newerThan` (#7252) and `talkResponse`.
- Snappy copies with an offset above 65535 that are valid: they need more than 64 KiB of output, and the generator stays small.
- The gossip subnets with the real `compute_shuffled_index`: the property passes a rotation as the shuffle to both sides.
- The router with scores that change over time: `Gossip/Score.lean` and `Gossip/Scoring.lean`, the score function and the router that keeps it, have no property.
- The limits of the router at other values than the small ones of the model, a limit of zero, and several control messages in one RPC.
- `Snappy.compressChecked` on an input of more than `2^32 - 1` bytes.

## Notes on lean-hedgehog

These notes are of the first round.
lean-hedgehog 0.3.0 has since added `classify`, `cover`, `buildIn`, `scenarioFrom` and `mustFail`, and the driver now fails unless every finding fails.

What worked well.

- A generator of structured, almost valid inputs is short to write with `Gen.frequency`, `Gen.zip` and `Gen.element`, and the shrunk counterexamples were minimal on the first try: `01 f0 00 00` for the cramjam literal quirk, the empty element list for the six-byte preamble, two frames for the yamux reset, three for mplex.
- `Gen.subsequence` gave sorted, unique ENR keys with no filter.
- `propertyM` with `forAll` first and the effect after it made the oracle process easy to use, and shrinking re-ran the oracle without trouble.
- `StateMachine` with a transition generator that reads the model state reached deep states: window limits, reuse of IDs, both ends opening the same mplex ID.
- The `Command` journal ("executed …") made the one router failure readable at a glance.

What was awkward or missing.

- `Command.build` gets the context only, not the state, so a command cannot be generated for the state it will meet; I used a small fixed universe of peers, topics and IDs so that random commands collide.
- `scenario .madhouse` draws 1 to 15 commands and takes no range; for long sequences I called `executeCommands` from my own `propertyM`, which also lets a scripted prefix (`Command.fixed`) come before the random part.
- `scenario` starts from `default` only; a start state that depends on a parameter (flood publishing) again needed `executeCommands`.
- `StateMachine.applySut` and `invariants` see the model state after the transition, not before; a check of "was this frame allowed" had to be derived from the system's own answer.
- A `StateMachine … Id` gives a `Property Id`, and `checkGroup` takes one monad; I found no lift from `Property Id` to `Property IO`, so pure machines are declared in `IO`.
- `tripping` needs `BEq` and `Repr` of the decoder's result, and `Except ε α` has no `BEq` in core, so `tripping x encode decode` does not elaborate for a decoder into `Except`; I mapped it to `Option`.
- `forAll` needs `Repr`, and `ByteArray` and functions have none; a `Repr ByteArray` instance in the library, in hexadecimal, would save every driver from writing one.
- A report shows `forAll` values in the order drawn but not their names; with eight draws the reader counts positions.
- A property in a findings group fails by design, and `checkGroup` has no way to say "expected to fail", so the driver ignores the group's result.
- There is no label or coverage count (Haskell's `classify`, `cover`), so I could not see from a passing run how many generated blocks were valid; I trusted the weights.

Bugs in the library: none met.
