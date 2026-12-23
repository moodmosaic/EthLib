# The RPC, the wire messages and the history files of the execution layer: what the property tests found

The driver is `Property/Rpc.lean`, with its modules under `Property/Rpc/`.
The oracle is `oracle/rpc.py`, which loads `oracle/rpc_fees.py`, `rpc_logs.py`, `rpc_filters.py`, `rpc_call.py`, `rpc_state.py`, `rpc_wire.py` and `rpc_era.py`; `rpc_txs.py` signs.
`oracle/requirements-rpc.txt` lists what they need, which the earlier drivers installed already.

    cd tests/property
    lake build rpc-property
    lake exe rpc-property 1000
    HEDGEHOG_ONLY="fee history" lake exe rpc-property 1000
    HEDGEHOG_ONLY="finding" lake exe rpc-property 100

The scope is `EthLib/Execution/Rpc/`, `Network/`, `History/` and `ErrorFormat.lean`, which no earlier round tested.
On upstream master of 2026-12-11 a run of 1,000 cases takes 51 seconds and the default of 100 cases takes 9.
A run below 1,000 cases counts each class and asks no minimum (`Support/Coverage.lean`): at 100 cases a minimum fell short by the draw in about one run of forty, by the shares of two runs.
Of its properties 20 pass, and the two of the group `rpc: findings` fail by design, for findings 1 and 3.
The property of finding 2 passes since pull request #3522, and stands in the passing group.

No property found a place where EthLib computes another value than its source.
One answer differs from what EthLib's own text says.
One refusal is a choice that EthLib writes down, where the schema sets no bound.
The point that was open against three clients is fixed upstream.
So a bug that remains is not in what these properties reach, and "Not covered" says what they do not reach.

## The references

The texts are read at the revisions that `tests/sources.toml` pins: execution-apis `ea956d3`, devp2p `277ceb3`, EIPs `edba685` and e2store-format-specs `09453d5`.
EELS is the release `ethereum-execution` 2.20.0: PyPI has no release at the revision of execution-specs that EthLib pins (`391d8a0`), so 2.20.0 stays.

- `rpc_fees.py`: `eth_feeHistory` from `src/eth/fee_market.yaml` of execution-apis, with EIP-1559, EIP-4844, EIP-7691, EIP-7892 and EIP-7918 written out.
  The blob price is checked against EELS (`calculate_blob_gas_price`) at each fork that has a module.
  The percentile rule is `processBlock` of go-ethereum's `eth/gasprice/feehistory.go`, once with an exact comparison and once with its floats.
  The entries of the block after the newest are taken at the time of the newest block, as that file takes them.
- `rpc_logs.py`: the objects of `src/schemas/block.yaml`, `receipt.yaml`, `transaction.yaml` and `filter.yaml`, and the texts of `src/eth/*.yaml` and `src/debug/getters.yaml`.
  Headers, blocks and receipts are encoded with the `rlp` package, the Bloom filter is `eth-bloom`'s, and coincurve signs.
  Its command `rpc` refuses a filter of more than four topic positions, as EthLib chooses.
  Its command `schemalogs` reads the filter as the schema has it, with no bound (finding 3).
- `rpc_filters.py`: the changes between two views of a chain, from `src/eth/filter.yaml` and `src/eth/subscribe.yaml` at the commit `074c220` that `Rpc/FilterChanges.lean` cites.
  The two texts say little, and the section on filters below lists what the model takes from EthLib's own text.
- `rpc_call.py`: EELS (`ethereum-execution` 2.20.0) at 20 forks.
  `process_transaction` of the fork runs with the checks of a signed transaction replaced by the sender and the price of the request.
  The rules of a request are those of `execute.yaml`: `type` is ignored, a field whose EIP is not active at the block is rejected, and so are empty blob hashes and a blob fee cap without blob hashes.
  The text names no code for a rejection, and the model answers the -32000 of the fixtures of the source.
  The choices that `execute.yaml` leaves to the node are taken from the text of `Rpc/Call.lean`.
  For an estimate, a signed transaction of the request also runs through the unchanged `process_transaction`.
- `rpc_state.py`: the state getters of `src/eth/state.yaml` and the proofs of EIP-1186, with py-trie.
  The key of a storage proof and the proof of a missing account are those of the text of `eth_getProof`.
- `rpc_wire.py`: a reader of every message of `caps/eth.md` and `caps/snap.md` of devp2p, with the `rlp` package; EIP-2124 with zlib's CRC-32; account ranges and their proofs with py-trie.
  The bitmap of an announcement of eth/72 is 16 bytes, as `caps/eth.md` and EIP-8070 write it.
  The body of an account is any item, as go-ethereum's `rlp.RawValue` reads it, and whether the item is an account is asked on its own.
- `rpc_era.py`: a writer of era1 files from `formats/era1.md` of e2store-format-specs, with cramjam (Snappy frames) and eth-remerkleable (the accumulator).

Each model was mutated by hand, 28 mutants in all, and the properties were run again.
26 were refused, three of them only after a generator was made to reach the rule: a flag of 2, BlockRangeUpdate on eth/68, and headers that do not chain.
Two were not: one is equivalent, and one needs a `v` of 35 or 36, which no signer writes.
The bound of `FORK_NEXT` inside a Status was refused after 338 cases, which is why the message properties run 5,000.
On upstream master of 2026-12-11 two more were run, for the two rules of `rpc_wire.py` that changed: an account body read as a byte string only, and an empty bitmap read as no bitmap.
Both were refused, the second once the generator of announcements wrote an empty bitmap one time in four.

## What was tested

Each row is 1,000 cases unless it says otherwise.

| property | EthLib definitions | parameters varied | reference | result |
|---|---|---|---|---|
| fee history: eth_feeHistory is the model's | `ChainView.dispatchMethod`, `feeHistory`, `feeHistoryBlocks`, `percentile`, `percentilesIncreasing`, `Percentile.lt`, `tipAt`, `rewards`, `sortedTips`, `gasUsedList`, `feeHistoryFork`, `nextBaseFee`, `nextBlobBaseFee`, `blobGasRatio`, `blobGasPrice`, `ratioJson`, `feeHistoryJson` | 23 forks on a timeline of one to four, activations by block and by time at, before and after the head, a blob schedule of the chain, 1 to 7 blocks of 0 to 5 transactions of every type of the fork, tied tips, the count 0 to 1024, the newest block by number and by each tag, percentiles as JSON text with exponents, repeated, unsorted, out of range | `rpc_fees.py` | pass |
| logs: eth_getLogs is a scan of the receipts | `filterOfJson`, `filterAddress`, `filterTopic`, `Filter.selects`, `takesTopic`, `filterBlocks`, `boundNumber`, `aboveHead`, `matchingLogs`, `getLogs`, `logInfos`, `logInfoJson` | 23 forks, 1 to 6 blocks, blocks off the chain, logs of 0 to 4 topics, addresses as null, one, a list, an empty list, upper case; topics of 0 to 5 positions with null, one, alternatives, an empty list; bounds by number and tag, reversed, past the head, below the lowest; by hash with and without a bound | `rpc_logs.py` | pass |
| getters: blocks, transactions, receipts and raw forms | `blockJson`, `headerFields`, `blockFields`, `transactionInfoJson`, `transactionFields`, `typedFields`, `receiptInfoJson`, `receiptInfo`, `receiptInfos`, `gasBefore`, `transactionInfo`, `findTransaction`, `resolve`, `byTag`, `blockNumberOrTag`, `blockNumberOrTagOrHash`, `rawHeader`, `rawBlock`, `rawReceipts`, `rawTransaction`, 16 methods of `ChainView.dispatchMethod` | 23 forks, a chain of one or two forks, transactions of types 0 to 4 signed by 4 keys, with and without a chain ID, creations, access lists, blobs, authorizations; receipts with a status or a state root; blocks by number, tag, hash and the objects of EIP-1898 | `rpc_logs.py` | pass |
| call: eth_call leaves what the message leaves in EELS | `genericTransaction`, `GenericTransaction.kind`, `namesFee`, `toTransaction`, `prepareCall`, `prepareCallIn`, `headerEnvironment`, `ancestorHashes`, `ancestorWalk`, `transactionStart`, `CallSetup.run`, `callAnswer`, `revertError`, `haltError`, `runCall`, `ethCall`, `optionalBlock` | 23 forks; a chain of 1 to 3 blocks, each naming the one before, and the call on any of them; 13 contracts, precompiles, a delegated account, creations; every field of the call object absent or present; gas at, below and above the intrinsic gas and the block limit; fees at, below and above the base fee; balances at the cost and one wei around it | `rpc_call.py` | pass |
| estimate: eth_estimateGas is the binary search on EELS | `estimateGas`, `searchGas`, `Completes` | the same, three in four a call that a funded sender can make | `rpc_call.py`: the search of the method on EELS, the limit and the one below it, a signed transaction at both | pass |
| state: the state getters and eth_getProof | `balance`, `nonce`, `code`, `storageAt`, `storageValues`, `storageRequests`, `accountProof`, `accountProofJson`, `storageProofJson`, `storageKey`, `storageKeyJson`, `bytesMax32`, `wordJson` | 23 forks, accounts with and without storage, an absent account, keys of 0 to 65 digits, the block absent, by tag, by number, unknown | `rpc_state.py` | pass |
| eth: a message reads as eth.md says, at every version (5,000) | `Message.decode`, `ofItem`, `encode`, `toItem`, `id`, `Status.ofItem`, `Announcement.ofItem`, `lengthsAgree`, `HeaderRequest`, `BlockId`, `BlockRange`, `readEnvelope`, `readWithPart` | eth/68 to eth/72, every message ID and IDs with no message; a tree of the shape, one with one part off its shape, one changed at random | `rpc_wire.py` | pass |
| snap: a message reads as snap.md says, at both versions (5,000) | `SnapMessage.decode`, `ofItem`, `encode`, `usesId`, `RangeEntry` | snap/1 and snap/2, every message ID; the same three kinds of tree | `rpc_wire.py` | pass |
| eth: the fork identifier of a head is EIP-2124's | `Schedule.forkId`, `forkBlocks`, `forkTimes`, `forks`, `passed`, `checksum` | forks by block at 0, twice at one block, forks by time at and after the genesis time, a merge fork block, heads around each fork | `rpc_wire.py` | pass |
| eth: a Status is accepted as the rules say | `checkStatus`, `Schedule.validatePeerForkId`, `passedNext`, `BlockRange.Valid` | eth/68 to eth/72, the announced version, the peer at another head, its next fork changed, another hash, ranges in and out of order | `rpc_wire.py` | pass |
| eth: headers answer a GetBlockHeaders | `checkHeaders`, `followsIn`, `followAll`, `isStart`, `HeaderRequest.nextNumber`, `headerHash`, `headerNumber`, `headerParent` | the start by number and by hash, in and out of the chain, a limit of 0 to 8, a skip of 0 to 3, both directions; the true answer, and one changed in 8 ways | `rpc_wire.py` | pass |
| eth: transactions answer a GetPooledTransactions | `checkPooled`, `wireHash` | legacy lists, typed bytes, blob transactions in both forms, empty bytes; a part of the request in order, shuffled, with one more | `rpc_wire.py` | pass |
| snap: the value of a slim account | `fullAccount`, `ofSlimAccount`, `slimAccount` | slim and full forms, roots and code hashes absent, written out, of other lengths, lists for fields, a byte string that holds the slim form | `rpc_wire.py` | pass |
| snap: an AccountRange with a nested account body is read | `SnapMessage.decode`, `RangeEntry.ofItem` | one account, its body as a byte string and as a nested list | go-ethereum, Besu and reth, as read | failed until #3522 (finding 2); pass |
| state machine: the walk of snap over account ranges (`StateMachine`, 1 to 12 steps) | `verifyAccountRange`, `RangeAnswer` | tries of 1 to 14 accounts with shared prefixes, ranges of 1 to 5 accounts from where the walk is, 5 kinds of changed range | py-trie through `rpc_wire.py`, and a model of the walk | pass |
| scenario: a node under commands (`Command`, madhouse, 1 to 30 commands, 500 sequences) | what the three getter properties and the fee history name | a chain that the commands grow; the commands SEAL, MARK, LOGS, GET and FEES, each made for the chain so far | `rpc_logs.py`, `rpc_fees.py` | pass |
| scenario: filters and subscriptions report the changes of a chain (`Command`, madhouse, 1 to 50 commands, 500 sequences) | `FilterTable.dispatch`, `install`, `poll`, `logs`, `uninstall`, `InstalledFilter.report`, `Filter.changes`, `reads`, `pollBound`, `ChainView.leftBlocks`, `enteredBlocks`, `SubscriptionTable.dispatch`, `notifications`, `subscriptionKind`, `SubscriptionKind.notifications` | a chain that the commands grow, move to another branch up to three blocks deep, bring back to a branch that left, and prune; log filters by address, topics, a range of numbers or tags, or a block hash; filters of blocks and of pending transactions; subscriptions to heads, logs and receipts; the commands EXTEND, REORG, RETURN, PRUNE, ARRIVE, INSTALL, POLL, LOGS, UNINSTALL, SUBSCRIBE, UNSUBSCRIBE and NOTIFY | `rpc_filters.py`, `rpc_logs.py` | pass |
| era1: a file reads back, and a fault is refused | `decodeEra1`, `takeBlocks`, `splitLastTwo`, `readBlock`, `readBlocks`, `accumulatorRoot`, `bytes32Of` | the first number 0, 1, 8192, 2^40; 0 to 6 blocks; difficulties and totals to 2^255; 12 faults of the bytes, 3 of the chain, and other records | `rpc_era.py` | pass |
| era1: the limit of 8192 blocks (6) | `MAX_ERA1_BLOCKS`, `accumulatorRoot` | 8192 and 8193 blocks | `rpc_era.py` | pass |
| errors: an error shows its constructor and its named values | `namedArg`, `constructorFormat`, the `ErrorArg` instances, `Era1Error.reprPrec` | bytes, a hash, a word, an option, both precedences | the text itself | pass |
| finding: a precompile that lacks gas gets code 801 (`mustFail`) | `haltError` | 23 forks, precompiles 1 to 4, a gas limit of 21000 to 21010 | `rpc_call.py` | **fails: finding 1** |
| finding: a filter of more than four topic positions is answered (`mustFail`) | `filterOfJson` | 23 forks, 1 to 6 blocks, blocks off the chain, logs of 0 to 4 topics; topics of 5 to 7 positions with null, one, alternatives, an empty list; the range the whole chain | `rpc_logs.py`, the command `schemalogs` | **fails: finding 3** |

### The shares of the labels, at 1,000 cases

| property | shares |
|---|---|
| fee history | answered 66%; refused -32602 21%, -32001 13%; the view crosses a fork 55%; blocks before and from London 15%, before and from Dencun 15%; the chain sets a blob schedule 24%; three blocks or more in the range 24%; no block in the range 8%; the count above the blocks held 38%; percentiles asked 58%; tied tips 15%; the next blob fee above 1 7%; go-ethereum's floats give another reward 1.3% |
| logs | answered 71%; refused -32602 21%, -32001 8%, 4444 0.2%; the filter selects a log 41%, some and not others 32%, two or more 30%; by hash 15%; topics select a log 10%; addresses select a log 7% |
| getters | found 74%, null 20%, refused 6%; each of the 16 methods found 0.8% to 9%; a chain before Byzantium 18%, before London 48%, from Dencun 24%, of two forks 29% |
| call | returns 36%, with data 16%, with a log 2%; error 809 21%, 800 9%, -32000 7%, 4 6%, 801 6%, -32602 5%, 3 4%, 806 4%, 804 1%, -32603 0.1%; before London 25%, from Dencun 31%; names a fee 50%, no gas 33%, no sender 29%; a creation 17%; not on the head 10% |
| estimate | an estimate 86%; one below it fails 86%; a lower limit completes 5% (the limits form no interval); the estimate is the intrinsic gas 6%, above 60000 12%; a signed transaction at the estimate succeeds 52%, is invalid for another rule 3%; errors 14% |
| state | answered 77%, refused -32602 17%, -32001 6%; eth_getProof 20%, with a storage slot 14% |
| eth messages | read as generated 53%, changed and still read 8%, refused 39%, of which an ID with no message 7%; each of the 18 messages read 0.6% to 5% of 5,000 |
| snap messages | read as generated 54%, changed and still read 5%, refused 42%, of which an ID with no message 3%; each of the 10 messages read 3% to 8% |
| fork identifier | forks by block and by time 34%; some forks passed 27%; all passed 51% |
| Status | accepted 64%; a peer on an earlier fork 13%, on a later fork 17%; refused: incompatible 15%, version 10%, range 8%, stale 4% |
| headers | answer 83%, do not 17%; three headers or more accepted 29%; empty 23%; by hash 53%; falling 48%; with a skip 39% |
| pooled transactions | answer 76%, do not 24% |
| slim account | has a value 55%, has none 45%; a byte string that holds the slim form 12% |
| snap walk | a range accepted 91%, of three accounts or more 41%, with no account 48%, the last of a trie 77%, a second range 62%, the whole trie walked 56%; a changed range refused 38% |
| node scenario | a block added 71%, a third 30%; marked 54%; a filter answered 61%, selects a log 43%, of an added block 30%; a getter finds 66%, after an added block 40%; a fee history 46%, over an added block 28% |
| filter scenario | the chain changes its branch 59%, to an ancestor 20%, to a longer branch 39%; a branch comes back 15%; pruned 33%; a poll reports a removed log 20%, removed then new 16%, the log of one transaction as both 7%, a new log 28%; a block filter reports a block 32%, after a reorg 25%; arrivals 4%; a poll of no filter 20%; all the logs given 24%, refused for the range 3%; an install refused 10%; a notification 45%, with a removed log 27%, a header after a reorg 32%, receipts 4%, of two subscriptions or more 34% |
| era1 | reads 60%, refused 40%; three blocks or more 30%; no block 12%; other records 10%; from the genesis block 25%; a total of 2^64 or more 38%; each of the 15 faults 1.6% to 4.5% |

## Filters and subscriptions over a reorg

Upstream added the filters that a node keeps between calls in #6519, and `eth_subscribe` between two chain views in #6567.
The scenario "filters and subscriptions report the changes of a chain" runs both under commands, against `oracle/rpc_filters.py`.

The state is the chain as plain fields, the model of each filter (its kind, its filter, and the chain at its last poll), and the two tables of EthLib.
Each sequence starts with a filter of every log, a filter of new blocks, and subscriptions to new heads and to every log, so that its first polls have something to report.
The commands that move the chain:

- EXTEND adds a block after the head.
- REORG replaces the last one to three blocks with zero to three blocks of another branch.
  A block of the new branch is new, or, where a block left at its height, one time in two that block with another parent, so that its transactions and logs come back under another block hash.
  No block means that the head moves back to an ancestor.
- RETURN brings back a branch that left, in the place of the blocks from its first number on.
- PRUNE drops the lowest blocks.
- ARRIVE adds a transaction hash to the arrivals of the pool.

The blocks that leave stay with the node as blocks off the chain.
The commands that ask go through `FilterTable.dispatch` and `SubscriptionTable.dispatch` as JSON: INSTALL, POLL (`eth_getFilterChanges`), LOGS (`eth_getFilterLogs`), UNINSTALL, SUBSCRIBE, UNSUBSCRIBE, and NOTIFY, which is `SubscriptionTable.notifications` from the view at the last NOTIFY to the view now.
A filter of an INSTALL or of a subscription to logs takes any log, or logs by address and topics, over a range of numbers around the head and past it, a range with a tag, or one block by its hash, of the last three or of a branch that left.
One install in fourteen is a filter that no install takes.
An identifier is mostly an installed one, and sometimes one that names no filter.

Each answer is compared whole with the model's: the identifier of an install, the list of a poll with every field of each log, its `removed` flag and its order, the logs of `eth_getFilterLogs` and its errors, and the notification objects in order.

The two texts fix little: a poll returns the logs, the block hashes or the transaction hashes "since last poll", and "removed logs (due to chain reorgs) are pushed with `removed: true`".
So the model takes these readings from `Rpc/FilterChanges.lean` and `Rpc/Subscribe.lean`, which write each one down as a choice:

- A block left the chain when the later view still holds its height and has no canonical block of its hash; a block that entered is the same with the views swapped.
  A block that entered and left between two polls is in neither list.
- A poll reports the removed logs first, then the new ones, each group in the order of the chain.
- A number as a bound, and `earliest`, fix a side of the range of a polled filter; `latest`, `safe`, `finalized` and an omitted bound move with the chain.
  A bound past the head is refused by `eth_getFilterLogs` only.
- An install reads the filter and no range, and its identifiers count from 0; an install that is refused takes none.
- An identifier that names no filter gets an error, of any code for the model.
- The oldest subscription notifies first; `transactionReceipts` pushes one array for each block that enters and has a receipt to push, and an empty list of hashes keeps every receipt.

The model is small and shares those readings, so it checks that EthLib does what its text says under sequences, not that the readings are the best ones.
At 3,000 sequences the scenario passes, in 66 seconds.

### The scenario was checked with faults

Each fault was seeded in EthLib in place, the driver was built and run at 300 cases, 150 sequences, with `HEDGEHOG_ONLY="filters and subscriptions"`, and the file was restored.
Every run failed, and the commands below are what each one shrank to.

| Fault | Failed after | The shrunk sequence |
| --- | --- | --- |
| `leftBlocks` counts a block below the lowest block of the later view | 26 sequences | PRUNE 1, POLL of the filter of every log |
| `Filter.changes` reports the new logs before the removed ones | 17 | REORG one block deep to one block with a transaction, NOTIFY |
| `Filter.changes` reports a removed log with `removed: false` | 14 | REORG one block deep to no block, POLL |
| `FilterTable.poll` does not record the view | 21 | EXTEND, POLL of the block filter, POLL of it again |
| `FilterTable.uninstall` removes nothing | 65 | UNINSTALL the block filter, POLL of it |
| a block filter reports the blocks that left | 30 | EXTEND, POLL of the block filter |
| `Filter.reads` takes any block for a filter by hash | 19 | EXTEND, INSTALL a filter by the hash of that block, EXTEND with a transaction, POLL |
| `pollBound` fixes `latest` at the head | 48 | REORG to three blocks, INSTALL `{"fromBlock": "latest"}`, REORG one block deep to two blocks, POLL |
| `SubscriptionTable.notifications` notifies the newest subscription first | 16 | REORG one block deep to one block, NOTIFY |
| `transactionReceipts` pushes an empty array for a block without receipts | 63 | EXTEND with no transaction, SUBSCRIBE to `transactionReceipts`, NOTIFY |

The faults by hash and by tag passed 150 sequences at first.
Filters by hash then got the last three blocks and the branches that left, tags got a larger share, and INSTALL a second place among the commands.

## Findings

### 1. A precompile that lacks gas gets -32000, where `Call.lean` says 801 (DOC)

- Definition: `haltError`, `EthLib/Execution/Rpc/Call.lean:402`, whose first case says "A lack of gas: code 801.", and `SOUNDNESS.md`: "A halt that is not a revert has code 801 for a lack of gas, 4 for an invalid opcode, and `-32000` otherwise."
- Counterexample: Frontier, `eth_call` of `{"to": "0x0000000000000000000000000000000000000001", "gas": "0x5208"}`.
  The gas limit is the intrinsic gas, so ECRECOVER has no gas for its 3000.
- EthLib: the error `-32000`, "execution failed".
- EELS: `process_message_call` ends with `OutOfGasError`, at every fork and for each precompile.
- Why: `EvmError.precompile` is one error for a precompile that "rejects its input, or lacks gas" (`Evm/Errors.lean:47`), and `haltError` gives 801 to `outOfGas` only.
- The source decides nothing: `execute.yaml` fixes the answer of a revert only, and go-ethereum answers -32000 for every halt.
  So the answer is defensible, and the text of `Call.lean` is what does not hold.
- `git log -i --grep` for `801` and for `ran out of gas`, and the CHANGELOG, show no note of it.
- Share: 0.4% of the calls of the property, which accepts both codes there and counts them.
- It stands on upstream master of 2026-12-11: Frontier, precompile 1 and a gas limit of 21000 give -32000, where the reference gives 801.
- Reproduction:

      import EthLib.Execution.Rpc
      open EthLib.Execution.Evm EthLib.Execution.Rpc
      #eval (haltError (.precompile 1)).code   -- -32000
      #eval (haltError .outOfGas).code         -- 801

      HEDGEHOG_ONLY="finding" lake exe rpc-property 100

### 2. The body of an account in AccountRange was read as a byte string (FIXED)

Reported upstream as issue #3491, and fixed in pull request #3522.
The body of an account is now an RLP item: a message with either form is read, EthLib writes the nested list, and `fullAccount` gives no value to a byte string that holds the slim form.
The property passes on upstream master of 2026-12-11, in the passing group, as "snap: an AccountRange with a nested account body is read".
The message property now takes any item for the body, and the value property asks the reference for the value of each.
What follows is the finding as it was made.

- Definition: `RangeEntry.ofItem`, `EthLib/Execution/Network/Snap.lean:142`, and `fullAccount`, which decodes the bytes of that string.
- `caps/snap.md` writes `[[accHash: B_32, accBody: B], ...]`, and EthLib follows that letter: the body is a string that holds the RLP of the slim account.
- As I remember go-ethereum's `eth/protocols/snap/protocol.go`, `AccountData.Body` is an `rlp.RawValue`, which the encoder writes as it is.
  The slim account would then cross the wire as a list inside the entry, `[accHash, [nonce, balance, root, code]]`, and EthLib would refuse it with `listAsBytes`.
  `StorageData.Body` is a `[]byte` there, which agrees with `slotData: B`.
- I did not run go-ethereum and have no capture of a real message, so this is a question and not a result.
- What would decide it: one AccountRange message of a client, or the encoder of two clients.
- The property "snap: a message reads as snap.md says" follows the letter of `snap.md`, so it passes.
- The property "finding: an AccountRange with a nested account body is read" builds one account in both forms.
  EthLib reads the byte string and refuses the nested list, so the property fails, in the group that must fail.
  It was added after the second check below.

### 3. A filter of more than four topic positions gets -32602, where the schema sets no bound (DELIBERATE)

- Status: documented and deliberate.
  The bound came with pull request #5138, and `Rpc/Filter.lean` and `SOUNDNESS.md` both call it a choice of EthLib.
- Definition: `filterOfJson`, `EthLib/Execution/Rpc/Filter.lean:136`: `if 4 < topics.length then reject "topics: more than 4 positions"`, under the comment "EthLib's choice: more than four positions is an invalid parameter, which the schema allows."
  `SOUNDNESS.md`: "A filter with more than four topic positions is rejected with `-32602`, a choice of EthLib, though the schema allows it."
- The source: `FilterTopics` of `src/schemas/filter.yaml` is null or an array of `FilterTopic`, with no `maxItems`.
  The text of `eth_getLogs` in `src/eth/filter.yaml` names no bound on the positions either.
  A log has four topics at most, since LOG4 writes the most.
  So a filter of five positions is a valid filter that selects no log.
- Counterexample, as the property shrinks it: a chain of one Frontier block, number 0, with no transaction, and `eth_getLogs` of `{"topics": [null, null, null, null, null], "fromBlock": "0x0", "toBlock": "0x0"}`.
- The model as the schema has it: `[]`.
- EthLib: the error `-32602`, "Invalid params: topics: more than 4 positions".
- go-ethereum refuses such a filter too: `eth/filters/api.go` has `maxTopics = 4` and answers `errExceedMaxTopics`.
  So EthLib answers as go-ethereum does, and not as the schema reads.
- The property "finding: a filter of more than four topic positions is answered" takes a chain of the logs property and a filter of 5 to 7 positions over the whole chain.
  It compares EthLib with the command `schemalogs` of `rpc_logs.py`, which reads the filter with no bound.
  The same property over 0 to 4 positions passed 1,000 cases, so it fails for the bound alone.
- The property "logs: eth_getLogs is a scan of the receipts" follows the choice and passes: its model refuses a filter of more than four positions with -32602.
- Share: the property fails at its first case in every run made.
- Reproduction:

      HEDGEHOG_ONLY="topic positions" lake exe rpc-property 100

  It prints, after the chain:

      forAll ["null", "null", "null", "null", "null"]
      the filter: {"topics": [null, null, null, null, null], "fromBlock": "0x0", "toBlock": "0x0"}
      the reference: []
      EthLib: error -32602 Invalid params: topics: more than 4 positions
      EthLib refuses a request that the model answers

### Choices that EthLib writes down, seen by the properties and not findings

- The reward at a percentile compares exactly, where go-ethereum rounds `float64(gasUsed) * p / 100` down.
  The two differ in 1.3% of the cases; two transactions of 21000 and 21001 gas at the percentile 50 are the smallest.
  `Fees.lean` says "the comparison is exact".
- A count of 0 answers an empty range whose oldest block is the one after the newest; go-ethereum answers no data.
- "A monotonically increasing list" of percentiles is read as strictly increasing, as go-ethereum reads it.
- A fee of `2^256` or more is an invalid parameter, though the gas error group has the codes 807 and 808 for it.
- A second Version record makes a file no era1 file, though the grammar has `other-entries`.
- The entries of the block after the newest are taken at the time of the newest block since #5495, and one second later before.
  `fee_market.yaml` says that they "can be derived from the newest block", and go-ethereum takes them so.
  A fork by time one second after the head is then not seen.
- A rejection that `execute.yaml` states without a code gets -32000, as the fixtures of the source answer (#3645).
- BLOCKHASH of a call reads the hashes that the headers name as their parents since #5117, so the hash of the block before the lowest one is the parent that the lowest one names.

### Small points of text, by reading and by the harness

- `Rpc/Account.lean:67` says that a name written twice in the same case "is one member, the last".
  `Base.Json.ofText`, which the export of the node calls, refuses such a text with "the name a appears twice in an object"; the request is then a parse error.
- `nextBlobBaseFee` (`Rpc/Fees.lean:193`) gives 0 after a block before London whose child is at Dencun, where EIP-4844 gives the price 1 of an excess of 0.
  No chain that passes London first has such a block, and the generator made none as the newest block.
- `fullAccount` gives a value for a slim account whose nonce is `2^64` or more; no state trie holds one.

## What failed first and was the harness

- A group of no block and a block of no transaction were both `-`.
- A view that starts above block 0 has fewer than 256 hashes, and EELS indexes them without a check.
- A balance at the cost of `2^256` gas does not fit a word.
- A transfer to a full balance: EELS has no rule, and EthLib aborts the call with -32603, which the model now expects.
- A request with two faults is refused by EthLib for one and by the model for another; the model now answers every code.
- A range of one account less, of a trie of one account with no proof, is the reply of a peer without the state.
- A total difficulty changed at the first block of a file breaks the second.
- The command that adds a block moved the state in `next` only; see the notes below.

## What moved with upstream master of 2026-12-23

No property was removed.
The branch was rebased onto upstream master `3f288b7a4`, and the model follows one change of a rule:

- The nonce of an account has 64 bits (#6962), so the slim account of snap with a nonce of `2^64` or more no longer decodes.
  `oracle/rpc_wire.py` refuses a nonce of more than 8 bytes, as EIP-2681 bounds a nonce below `2^64`; it had no bound, and "snap: the value of a slim account" failed on a nonce of 11 bytes.

The other changes are names: a receipt holds the type of its transaction as a type (#6697), a block record names its state after (#6735), and the schedules of forks and of blobs are structures (#6478, #6754).
Hegotá left master (#6784), so the forks of the fee model end at Glamsterdam.

`rpc-property` exits 0 at 100 cases on this tree; the two findings above still fail as designed.

## What moved with upstream master of 2026-12-16

No property was removed.  The models follow two changes in the RPC rules:

- `eth_getStorageValues` rejects a request whose lists of keys are all
  empty (#6423).  `oracle/rpc_state.py` refuses it with code -32602.
- `eth_estimateGas` caps the gas it requests at `2^24` from Fusaka up
  to Glamsterdam, where EIP-8037 replaces EIP-7825 (#6432).
  `oracle/rpc_call.py` caps the search the same way.

`rpc-property 100` exits 0 with both changes; the two findings above
still fail as designed.

## What moved with upstream master of 2026-12-11

No property was removed.
The table above has the new names of the definitions; these are the changes of a statement, a generator or a model.

- eth/72: the bitmap of an announcement is 16 bytes, also when it announces no blob transaction (#4370, after EIP-8070).
  The shape and the reference read an empty bitmap as none before; the generator of announcements now ends one in four with an empty string, which both refuse.
- snap: the body of an account is an item (#3522).
  The shape of AccountRange takes any item, `fullAccount` is asked with items, and the walk has a fifth changed range, whose first body is a byte string that holds the slim form.
- A message keeps the bytes of its headers and transactions (#3808), and the text of a message that the property compares is that of the item only when the kept bytes are its encoding.
- `eth_call` and `eth_estimateGas` follow the request rules that `execute.yaml` states at the pinned revision (#3645), and the headers of a case are linked for BLOCKHASH (#5117).
- `eth_getTransactionByHash`, `eth_getTransactionReceipt` and `debug_getRawTransaction` find a transaction on the canonical chain only (#3726), as `transaction.yaml` now says of the first two.
- `eth_getProof` gives back a requested key of 63 or 64 digits as 32 bytes, and gives a missing account zero hashes and slots without a node (#3642), as `state.yaml` now says.
  The generator has a key of 63 digits.
- `eth_getLogs`: a filter of more than four topic positions is refused (#5138), which is finding 3.
  The model of the passing property follows the bound, and a property of the group that must fail holds the schema's reading.
- `eth_feeHistory`: the choice above (#5495).

## Not covered

- `Rpc/CallTracer.lean`, `Rpc/TraceCall.lean`, `Rpc/Eip3155.lean`, `Network/Pool.lean`, `History/E2hs.lean` and `History/Ere.lean`, which are new upstream: nothing.
- `eth_getProof` with more than 1024 storage keys (`maxProofKeys`), and BLOCKHASH of a block that the node knows nothing of, which is code 4444 since #5146.
- The rule of `src/error-groups` that only a revert carries `data`: the properties read the data of a revert and of no other error.
- `Rpc/Simulate.lean` and `Rpc/Simulate/Blocks.lean` (`eth_simulateV1`): nothing.
  This is the largest gap of the scope: overrides, validation, moved precompiles, the transfer logs, the limits and the error codes.
- `Rpc/Trace.lean` and `Rpc/TraceView.lean` (the struct logs of `debug_trace*`): nothing.
- `Rpc/AccessList.lean` and `createAccessList`, `Rpc/Submit.lean` (`eth_sendRawTransaction`), `Rpc/Config.lean` (`eth_config`), `eth_baseFee` as a method, the block access list getters.
- `Rpc/Request.lean` and `serve`: the envelope of a request, its identifier, batches and notifications.
- Filters and subscriptions: `FilterTable.serve` and `SubscriptionTable.serve`, so a batch that installs and polls; the `newPendingTransactions` subscription and the pool arrivals of `notifications`, which the scenario passes empty; a view whose configuration changes between two polls.
- The readers `headerOfJson`, `transactionOfJson`, `accountProofOfJson`, `authorization`.
- `eth_call`: a request of type 4 with authorizations, the fields `blobs`, `commitments` and `proofs`, a block by hash or tag, a pending block, a block off the chain, other `CallChoices` than the default, Glamsterdam (no reference), init code above the size limit.
- `eth_estimateGas`: the search was mirrored in the model with the same midpoint, so a search that is consistent and wrong in both would pass; the limit and the one below it are checked on their own.
- The getters run on receipts that the generator writes, not on receipts that a block leaves.
  The transition round compared receipts with EELS; no property here runs a block and then asks the node.
- Withdrawals and ommers in a block object: every block has none.
- `Network/Receipts.lean` (`consensusOfItem`, `receiptsMatch`, `checkPartialReceipts`), `Network/Bodies.lean` (`checkBody`), `Network/Cells.lean`, `Network/Session.lean` (`receiveEth`, `sendEth`), `accessListsResponse`, `codesAnswer`, `trieNodesAnswer`, `readPath`, `readGroups`, `verifyStorageRanges`, `capabilityLength`.
- The response size limits of snap: EthLib has no definition of them that I found.
- The file name of an era1 file: EthLib has no definition of it that I found.
- Era1 files of mainnet beyond what EthLib's own tests read, and Snappy streams of more than one chunk: the blocks here are small.

## Notes on lean-hedgehog 0.3.0

What helped:

- `classify` and `cover` found five weak tests that passed.
  NewPooledTransactionHashes was read in 0.0% of 5,000 cases because the shape table lacked its row.
  The node scenario answered every query on the first chain only (see below).
  Two generators refused 40% of their requests before the rule under test.
  The estimate never met a case where the limits form no interval until a label asked for one.
- `cover` in a `Command`, with the minimum switched by a flag of the context for short runs, reads well.
- `Selection.fromEnv` with `HEDGEHOG_ONLY` made the loop of 20 properties bearable: one property, 1,000 cases, a few seconds.
- `mustFail` on a second group: a finding stays in the driver, the exit code stays 0 while each property of the group fails, and the report shows the counterexample each run.
- `applySut sut before after t`: the range of the snap walk starts at `before.next`, and the answer is checked against `after`; no field had to be copied into the transition.
- `scenarioFrom` with a generator of the start chain: the scenario shrinks the chain too.
- `Gen.subsequence` and `Gen.shuffle` for "a part of the request, in order" against "out of order".
- The shrunk counterexamples were small enough to read: a request of one field, one block, four accounts.

What was awkward:

- `next` and `apply` must both move the state, and nothing says so when they disagree.
  My SEAL moved the chain in `next` and returned `s` from `apply`, so every later command was generated for a chain of three blocks and ran on a chain of one.
  The scenario passed; only the label "after a command added a block" at 0.0% showed it.
  A default `apply` that calls `next`, or a check in debug runs that the two agree on a field, would have caught it.
- `build` is required even when `buildIn` is the only generator that makes sense; each of my five commands has a `build` that returns a dummy.
- The coverage of a `Command` scenario counts sequences, so "30% of sequences added a block" is easy to meet and says little about the share of commands.
  A count of commands by label in the report would help.
- A property that draws a symbolic request and resolves hashes inside the test (they come from the oracle) cannot shrink or show the request as it was sent; `annotate` covers it, with care.
- `Hedgehog.Status` clashes with a `Status` of the code under test when both namespaces are open.
- `forAll` needs `Repr`, and a `Repr` of a nested structure with 20-byte vectors fills a screen; I wrote `Repr` instances by hand for every case type.
- The report prints the labels in an order that changes from run to run.

What is missing:

- Weights for `Command.gen` in a scenario; I listed a command twice to make it twice as likely.
- A way to state a `cover` over the cases that reach a line, and not over all cases.
- A label of a command's outcome for free (ran, skipped by `check`).

No bug of the library was met.

## A second check of the account body of snap

This is the check that led to issue #3491, as it was written; pull request #3522 fixed what it found.
On upstream master of 2026-12-11 both lines of the code below print "read".

The finding on `RangeEntry.ofItem` above was left open, since no client was run.
Three clients were then read at the head of their repositories on 2026-11-20, and they agree with each other and not with EthLib.

- go-ethereum, `eth/protocols/snap/protocol.go`: `AccountData` has `Body rlp.RawValue`, which the encoder writes as it is, so the body is a nested list.
  `StorageData` has `Body []byte`, a byte string, so only accounts differ.
- Besu, `AccountRangeMessage.java`: it writes the body with `writeRLPBytes(toSlimAccount(...))` and reads it with `readAsRlp()`.
- reth, `crates/net/eth-wire-types/src/snap.rs`: "Account fields encoded as a nested RLP list with default hashes elided."

`snap.md` of devp2p writes `[accHash: B_32, accBody: B]`, a byte string, and EthLib follows that text.
So EthLib refuses the AccountRange that these clients send, and writes one that they refuse.
Reported upstream as issue #3491.
This is a BUG of interoperability, of the kind of the proof of no nodes in the first round: the text is not what the network speaks.

```lean
import EthLib.Execution.Network.Snap
import EthLib.Base.Hex

open EthLib EthLib.Execution.Network

def bytes (hex : String) : ByteArray := (Base.hexBytes? hex.toList).getD .empty

def verdict (hex : String) : String :=
  match SnapMessage.decode .snap1 0x01 (bytes hex) with
  | .ok _ => "read"
  | .error _ => "refused"

-- One account, its body a nested list, as the three clients write it.
#eval verdict
  "ea01e7e6a01111111111111111111111111111111111111111111111111111111111111111c401028080c0"
-- "refused"

-- The same with the body as a byte string that holds the list, as snap.md reads.
#eval verdict
  "eb01e8e7a0111111111111111111111111111111111111111111111111111111111111111185c401028080c0"
-- "read"
```

Both lines were run.
No client was run, and no captured message was read: the evidence is the three sources.
