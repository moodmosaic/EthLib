import Property.Rpc.Node

/-!
# Filters and subscriptions of a node whose chain reorganizes

A node keeps filters between calls, and a poll reports what changed since the last one.

After a reorg that is the logs of the blocks that left the chain, marked removed, then the new ones.

A scenario of commands installs filters, moves the chain, and polls.

The chain grows, loses its last blocks to another branch, gets a branch back, and is pruned.

The reference is `oracle/rpc_filters.py`, a model of the changes between two views of a chain.
-/

open Hedgehog Support EthLib EthLib.Base EthLib.Execution
open EthLib.Execution.Blocks EthLib.Execution.Transactions EthLib.Execution.Rpc
open Lean (Json)
open EthLib.Serialization.JsonRpc (RpcError)

namespace RpcProperty

/-! ## The state of a scenario -/

/-- What the model keeps of an installed filter. -/
structure Watch where
  id : Nat
  /-- `logs`, `blocks` or `transactions`. -/
  kind : String
  /-- The filter of a log filter as the text of JSON, with the hashes it names. -/
  filter : String
  /-- The chain at the last poll, or at the install. -/
  seen : ChainSpec
  /-- The number of arrivals at the last poll, or at the install. -/
  arrived : Nat

/-- What the commands of a scenario are built from. -/
structure FilterContext where
  oracle : Oracle
  /-- Whether the run is long enough to ask for a share of each kind of report. -/
  long : Bool

/-- The state of a scenario: the chain, the model of each filter, and the tables of EthLib.

The generators of the commands read the model, and only a run moves the tables. -/
structure FilterState where
  chain : ChainSpec
  /-- The branches that left the chain, the latest first. -/
  shelf : List (List BlockSpec)
  /-- The number of the next branch, which marks its blocks so that no two branches share one. -/
  branch : Nat
  /-- The hashes of the transactions that arrived in the pool, in order. -/
  arrivals : List Hash32
  nextFilter : Nat
  watches : List Watch
  nextSubscription : Nat
  /-- The active subscriptions, the oldest first: an identifier and the parameters as JSON. -/
  subscriptions : List (Nat × String)
  /-- The chain at the last notification. -/
  notified : ChainSpec
  /-- How many times the chain changed its branch. -/
  reorgs : Nat
  table : FilterTable
  subscribed : SubscriptionTable

/-- The number of the head of a chain. -/
def ChainSpec.headNumber (c : ChainSpec) : Nat := (c.blocks.getLast?.map (·.header.number)).getD 0

/-- The number of the lowest block of a chain. -/
def ChainSpec.lowNumber (c : ChainSpec) : Nat := (c.blocks.head?.map (·.header.number)).getD 0

/-- The chain with other canonical blocks, and the branches off the chain as its other blocks. -/
def FilterState.move (s : FilterState) (blocks : List BlockSpec) (shelf : List (List BlockSpec)) :
    FilterState :=
  { s with chain := { s.chain with blocks, side := shelf.flatten }, shelf }

/-- The state after the chain replaces its blocks from a number on with a branch.

The blocks that leave go on the shelf, which keeps two branches. -/
def FilterState.switch (s : FilterState) (first : Nat) (branch : List BlockSpec)
    (shelf : List (List BlockSpec)) : FilterState :=
  let kept := s.chain.blocks.filter (·.header.number < first)
  let gone := s.chain.blocks.filter (first ≤ ·.header.number)
  let s := s.move (kept ++ branch) ((if gone.isEmpty then shelf else gone :: shelf).take 2)
  { s with branch := s.branch + 1, reorgs := s.reorgs + 1 }

/-- A block of a branch at a number and a time. -/
def genBranchBlock (s : FilterState) (number time : Nat) : Gen BlockSpec :=
  let start := (s.chain.blocks.head?.map (·.fork)).getD .frontier
  genBlockSpec s.chain.config start number time (UInt8.ofNat s.branch)

/-! ## Commands that move the chain -/

/-- Add a block to the chain, after its head. -/
structure Extend where
  block : BlockSpec

instance : Command Extend FilterState FilterContext IO where
  -- A block made for another head, after a shrink removed a command, is left out.
  check _ c s := c.block.header.number = s.chain.headNumber + 1
  apply _ c s := pure (s.move (s.chain.blocks ++ [c.block]) s.shelf)
  label c := s!"EXTEND with block {c.block.header.number} of {c.block.txs.length} transactions"
  build _ := pure ⟨⟨.frontier, { number := 0, time := 0, gasLimit := 0, gasUsed := 0, baseFee := 0
                                 excessBlobGas := 0, blobGasUsed := 0 }, []⟩⟩
  next _ c s := s.move (s.chain.blocks ++ [c.block]) s.shelf
  buildIn _ s := do
    let time := (s.chain.blocks.getLast?.map (·.header.time)).getD 0
    Extend.mk <$> genBranchBlock s (s.chain.headNumber + 1) (time + (← Gen.element [1, 12]))

/-- Replace the last blocks of the chain with the blocks of another branch, which may be none. -/
structure Reorg where
  depth : Nat
  blocks : List BlockSpec

instance : Command Reorg FilterState FilterContext IO where
  check _ c s := 0 < c.depth ∧ c.depth < s.chain.blocks.length ∧
    (c.blocks.head?.map (·.header.number)).all (· = s.chain.headNumber + 1 - c.depth)
  apply ctx c s := do
    cover (if ctx.long then 30 else 0) "the chain changes its branch" true
    classify "the head moves back to an ancestor" c.blocks.isEmpty
    classify "the new branch is longer than the one that leaves" (c.depth < c.blocks.length)
    pure (s.switch (s.chain.headNumber + 1 - c.depth) c.blocks s.shelf)
  label c := s!"REORG {c.depth} blocks deep, to {c.blocks.length} blocks \
    with {c.blocks.map (·.txs.length)} transactions"
  build _ := pure ⟨1, []⟩
  next _ c s := s.switch (s.chain.headNumber + 1 - c.depth) c.blocks s.shelf
  buildIn _ s := do
    let depth ← Gen.nat (.constant 1 (min 3 (s.chain.blocks.length - 1)))
    let count ← Gen.frequency [(1, pure 0), (6, Gen.nat (.constant 1 3))]
    let first := s.chain.headNumber + 1 - depth
    let gone := s.chain.blocks.drop (s.chain.blocks.length - depth)
    let before := ((s.chain.blocks.take (s.chain.blocks.length - depth)).getLast?.map
      (·.header.time)).getD 0
    let blocks ← (List.range count).mapM fun i => do
      let fresh ← genBranchBlock s (first + i) (before + 12 * (i + 1))
      -- A reorg often brings the transactions of a block that left back in a block of the branch.
      --
      -- Such a block is the one that left but for its parent, so it has another hash.
      match gone[i]? with
      | some old => Gen.frequency [(1, pure fresh), (1, pure { old with
          header := { old.header with parentHash := Vector.replicate 32 (UInt8.ofNat s.branch) } })]
      | none => pure fresh
    pure ⟨depth, blocks⟩

/-- Bring a branch that left the chain back, in the place of the blocks from its first number on. -/
structure Return where
  branch : Nat

/-- The branch of the shelf that a command names, when the chain can take it back. -/
def FilterState.returning (s : FilterState) (c : Return) : Option (Nat × List BlockSpec) := do
  let branch ← s.shelf[c.branch]?
  let first := (← branch.head?).header.number
  if s.chain.lowNumber < first ∧ first ≤ s.chain.headNumber + 1 then some (first, branch) else none

/-- The state after a branch comes back. -/
def FilterState.takeBack (s : FilterState) (c : Return) : FilterState :=
  match s.returning c with
  | some (first, branch) => s.switch first branch (s.shelf.eraseIdx c.branch)
  | none => s

instance : Command Return FilterState FilterContext IO where
  check _ c s := (s.returning c).isSome
  apply ctx c s := do
    cover (if ctx.long then 5 else 0) "a branch that left comes back" true
    pure (s.takeBack c)
  label c := s!"RETURN to the branch {c.branch} of those that left"
  build _ := pure ⟨0⟩
  next _ c s := s.takeBack c
  buildIn _ _ := Return.mk <$> Gen.nat (.constant 0 1)

/-- Prune the lowest blocks of the chain. -/
structure Prune where
  count : Nat

instance : Command Prune FilterState FilterContext IO where
  check _ c s := 0 < c.count ∧ c.count < s.chain.blocks.length
  apply _ c s := do
    classify "the node prunes its lowest blocks" true
    pure (s.move (s.chain.blocks.drop c.count) s.shelf)
  label c := s!"PRUNE the {c.count} lowest blocks"
  build _ := pure ⟨1⟩
  next _ c s := s.move (s.chain.blocks.drop c.count) s.shelf
  buildIn _ s := Prune.mk <$> Gen.nat (.constant 1 (max 1 (s.chain.blocks.length - 2)))

/-- A transaction arrives in the pool of the node. -/
structure Arrive where
  hash : Nat

instance : Command Arrive FilterState FilterContext IO where
  apply _ c s := pure { s with arrivals := s.arrivals ++ [word32 c.hash] }
  label c := s!"ARRIVE transaction {c.hash}"
  build _ := pure ⟨0⟩
  next _ c s := { s with arrivals := s.arrivals ++ [word32 c.hash] }
  buildIn _ s := pure ⟨0xa000 + s.arrivals.length⟩

/-! ## Filters -/

/-- A log filter that reads: any log, or logs by address, topics and a range or a block hash.

A bound is often a number at the head or past it, where the blocks of a reorg are. -/
def genWatchFilter (c : ChainSpec) : Gen String := do
  let known := Gen.element (logAddresses ++ [addressOf 0x99 0x99])
  let address ← Gen.frequency [(4, pure none), (2, (fun a => some (addressText a)) <$> known),
    (2, (fun l => some s!"[{", ".intercalate (l.map addressText)}]") <$>
      Gen.list (.constant 0 3) known)]
  let topics ← Gen.frequency [(4, pure none),
    (3, (fun l => some s!"[{", ".intercalate l}]") <$> Gen.list (.constant 0 2) genTopicEntry),
    (1, (fun l => some s!"[{", ".intercalate l}]") <$> Gen.list (.constant 3 4) genTopicEntry)]
  let near ← (fun (d : Nat) => quantityText (c.headNumber + 3 - d)) <$> Gen.nat (.constant 0 5)
  let far ← (fun (d : Nat) => quantityText (c.headNumber + d)) <$> Gen.nat (.constant 0 4)
  let tag ← (fun t => s!"\"{t}\"") <$>
    Gen.element ["latest", "latest", "earliest", "safe", "finalized"]
  -- A block by its hash: one of the last three of the chain, or one of a branch that left.
  let held := c.blocks.length + c.side.length
  let hash ← Gen.frequency [
    (3, (fun (d : Nat) => s!"@B{c.blocks.length - 1 - d}@") <$> Gen.nat (.constant 0 2)),
    (2, (fun (i : Nat) => s!"@B{i}@") <$> Gen.nat (.constant (c.blocks.length - 1) (held - 1))),
    (1, genBlockHash c)]
  let range ← Gen.frequency [(4, pure [("fromBlock", none), ("toBlock", none)]),
    (2, pure [("fromBlock", some near), ("toBlock", none)]),
    (2, pure [("fromBlock", some near), ("toBlock", some far)]),
    (1, pure [("fromBlock", none), ("toBlock", some far)]),
    (2, pure [("fromBlock", some tag), ("toBlock", none)]),
    (2, pure [("fromBlock", none), ("toBlock", some tag)]),
    (1, pure [("fromBlock", some tag), ("toBlock", some far)]),
    (1, pure [("fromBlock", some near), ("toBlock", some tag)]),
    (4, pure [("blockHash", some hash)])]
  let members := [("address", address), ("topics", topics)] ++ range
  let written := members.filterMap fun (name, value) => value.map fun v => s!"\"{name}\": {v}"
  pure ("{" ++ ", ".intercalate written ++ "}")

/-- A filter that no install takes. -/
def badFilters : List String :=
  ["{\"topics\": [null, null, null, null, null]}", "{\"fromBlock\": \"pending\"}",
    "{\"address\": \"0xc505\"}", "5", "{\"blockHash\": @B0@, \"fromBlock\": \"0x0\"}"]

/-- Install a filter of logs, of new blocks or of pending transactions. -/
structure Install where
  kind : String
  /-- The filter of a log filter, with placeholders for the hashes of blocks. -/
  filter : String
  /-- Whether the generator expects the install to be taken. -/
  taken : Bool

/-- The state of the model after an install that is taken. -/
def FilterState.installed (s : FilterState) (kind filter : String) : FilterState :=
  { s with nextFilter := s.nextFilter + 1
           watches := s.watches ++ [⟨s.nextFilter, kind, filter, s.chain, s.arrivals.length⟩] }

instance : Command Install FilterState FilterContext IO where
  apply ctx c s := do
    let built ← s.chain.build ctx.oracle
    let filter := resolve built c.filter
    let (method, params, verdict) ← match c.kind with
      | "logs" => do
        pure ("eth_newFilter", [← orFail (Json.parse filter)],
          ← ctx.oracle.ask ["filterinstall", filter])
      | "blocks" => pure ("eth_newBlockFilter", [], "ok")
      | _ => pure ("eth_newPendingTransactionFilter", [], "ok")
    let some (got, table) := s.table.dispatch built.view s.arrivals method params
      | failWith s!"{method} is no filter method"
    -- The identifiers count from 0, and an install that is refused takes none.
    let want := if verdict = "ok" then s!"\"0x{hexNat s.nextFilter}\"" else verdict
    let ended ← sameAnswer got want
    classify "an install is refused" (ended ≠ "ok")
    let s := { s with table }
    pure (if ended = "ok" then s.installed c.kind filter else s)
  label c := s!"INSTALL {c.kind} {c.filter}"
  build _ := pure ⟨"blocks", "-", true⟩
  next _ c s := if c.taken then s.installed c.kind c.filter else s
  buildIn _ s := Gen.frequency [
    (8, (⟨"logs", ·, true⟩) <$> Gen.frequency [(2, pure "{}"), (5, genWatchFilter s.chain)]),
    (1, (⟨"logs", ·, false⟩) <$> Gen.element badFilters),
    (2, pure ⟨"blocks", "-", true⟩),
    (3, pure ⟨"transactions", "-", true⟩)]

/-- An identifier of a filter of the model, mostly an installed one. -/
def genWatchId (s : FilterState) : Gen Nat :=
  Gen.frequency ((if s.watches.isEmpty then [] else [(8, Gen.element (s.watches.map (·.id)))]) ++
    [(1, Gen.nat (.constant 0 (s.nextFilter + 2)))])

/-- The parameters of a method that takes one identifier. -/
def idParams (id : Nat) : List Json := [.str s!"0x{hexNat id}"]

/-- How many logs of an answer have the given value of `removed`. -/
def countRemoved (got : Except RpcError Json) (removed : Bool) : Nat :=
  match got with
  | .ok (.arr items) => items.toList.countP fun item =>
    (item.getObjVal? "removed").toOption == some (.bool removed)
  | _ => 0

/-- The values of a member of each object of an answer. -/
def membersNamed (got : Except RpcError Json) (name : String) (removed : Bool) : List String :=
  match got with
  | .ok (.arr items) => items.toList.filterMap fun item =>
    if (item.getObjVal? "removed").toOption == some (.bool removed) then
      (item.getObjVal? name).toOption.map (·.compress)
    else none
  | _ => []

/-- Poll a filter: the changes since its last poll. -/
structure Poll where
  id : Nat

instance : Command Poll FilterState FilterContext IO where
  apply ctx c s := do
    let built ← s.chain.build ctx.oracle
    let some (got, table) :=
      s.table.dispatch built.view s.arrivals "eth_getFilterChanges" (idParams c.id)
      | failWith "eth_getFilterChanges is no filter method"
    let watch := s.watches.find? (·.id = c.id)
    let want ← match watch with
      -- No text gives the code of an identifier that names no filter.
      | none => pure "error *"
      | some w =>
        if w.kind = "transactions" then
          let fresh := (s.arrivals.drop w.arrived).map fun hash => hashText (hexVec hash)
          pure s!"[{",".intercalate fresh}]"
        else ctx.oracle.ask (["filterpoll"] ++ w.seen.words ++ s.chain.words ++ [w.kind, w.filter])
    let ended ← sameAnswer got want
    let removed := countRemoved got true
    let added := countRemoved got false
    let again := (membersNamed got "transactionHash" true).any
      (membersNamed got "transactionHash" false).contains
    let count := match got with
      | .ok (.arr items) => items.size
      | _ => 0
    let kind := (watch.map (·.kind)).getD "none"
    cover (if ctx.long then 8 else 0) "a poll reports a log that a reorg removed" (removed > 0)
    cover (if ctx.long then 6 else 0) "a poll reports removed logs, then new ones"
      (removed > 0 ∧ added > 0)
    classify "a poll reports the log of a transaction as removed and as new" again
    cover (if ctx.long then 12 else 0) "a poll reports a new log" (added > 0)
    cover (if ctx.long then 10 else 0) "a poll of a block filter reports a block"
      (kind = "blocks" ∧ count > 0)
    classify "a poll of a block filter after a reorg reports a block"
      (kind = "blocks" ∧ count > 0 ∧ s.reorgs > 0)
    classify "a poll reports a transaction that arrived" (kind = "transactions" ∧ count > 0)
    classify "a poll reports nothing" (ended = "ok" ∧ count = 0)
    classify "a poll names no filter" watch.isNone
    -- A poll that is answered records the view and the arrivals.
    let watches := if ended = "ok" then s.watches.map fun w =>
        if w.id = c.id then { w with seen := s.chain, arrived := s.arrivals.length } else w
      else s.watches
    pure { s with table, watches }
  label c := s!"POLL filter {c.id}"
  build _ := pure ⟨0⟩
  next _ c s := { s with watches := s.watches.map fun w =>
    if w.id = c.id then { w with seen := s.chain, arrived := s.arrivals.length } else w }
  buildIn _ s := Poll.mk <$> genWatchId s

/-- Ask for all the logs of a log filter, as `eth_getLogs` gives them at the view. -/
structure AllLogs where
  id : Nat

instance : Command AllLogs FilterState FilterContext IO where
  apply ctx c s := do
    let built ← s.chain.build ctx.oracle
    let some (got, _) :=
      s.table.dispatch built.view s.arrivals "eth_getFilterLogs" (idParams c.id)
      | failWith "eth_getFilterLogs is no filter method"
    let want ← match s.watches.find? (·.id = c.id) with
      | some ⟨_, "logs", filter, _, _⟩ =>
        ctx.oracle.ask (["rpc"] ++ s.chain.words ++ ["eth_getLogs", s!"[{filter}]"])
      -- A block filter and a filter of pending transactions have no logs.
      | _ => pure "error *"
    let ended ← sameAnswer got want
    classify "all the logs of a filter are given" (ended = "ok")
    classify "all the logs of a filter are refused for its range" (ended = "error -32602")
    pure s
  label c := s!"LOGS of filter {c.id}"
  build _ := pure ⟨0⟩
  buildIn _ s := AllLogs.mk <$> genWatchId s

/-- Uninstall a filter. -/
structure Uninstall where
  id : Nat

instance : Command Uninstall FilterState FilterContext IO where
  apply ctx c s := do
    let built ← s.chain.build ctx.oracle
    let some (got, table) :=
      s.table.dispatch built.view s.arrivals "eth_uninstallFilter" (idParams c.id)
      | failWith "eth_uninstallFilter is no filter method"
    let found := s.watches.any (·.id = c.id)
    let _ ← sameAnswer got (if found then "true" else "false")
    classify "an installed filter is uninstalled" found
    pure { s with table, watches := s.watches.filter (·.id ≠ c.id) }
  label c := s!"UNINSTALL filter {c.id}"
  build _ := pure ⟨0⟩
  next _ c s := { s with watches := s.watches.filter (·.id ≠ c.id) }
  buildIn _ s := Uninstall.mk <$> genWatchId s

/-! ## Subscriptions -/

/-- The parameters of `eth_subscribe`, and whether the generator expects them to be taken. -/
def genSubscription (c : ChainSpec) : Gen (String × Bool) :=
  Gen.frequency [
    (3, pure ("[\"newHeads\"]", true)),
    (5, (fun filter => (s!"[\"logs\", {filter}]", true)) <$>
      Gen.frequency [(2, pure "{}"), (3, genWatchFilter c)]),
    (2, pure ("[\"transactionReceipts\"]", true)),
    (1, pure ("[\"transactionReceipts\", {\"transactionHashes\": []}]", true)),
    (2, (fun hashes => (s!"[\"transactionReceipts\", \
        \{\"transactionHashes\": [{", ".intercalate hashes}]}]", true)) <$>
      Gen.list (.constant 1 3) (genTxHash c)),
    (1, pure ("[\"newPendingTransactions\"]", true)),
    (1, (·, false) <$> Gen.element ["[]", "[\"logs\"]", "[\"newHeads\", {}]", "[\"newBlocks\"]",
      "[\"transactionReceipts\", {\"hashes\": []}]", "[\"newPendingTransactions\", 1]",
      "[\"logs\", {\"fromBlock\": \"pending\"}]"])]

/-- Subscribe to new heads, to the logs of a filter, or to the receipts of new blocks. -/
structure Subscribe where
  /-- The parameters as the text of JSON, with placeholders for hashes. -/
  params : String
  taken : Bool

instance : Command Subscribe FilterState FilterContext IO where
  apply ctx c s := do
    let built ← s.chain.build ctx.oracle
    let params := resolve built c.params
    let json ← orFail (Json.parse params)
    let some (got, subscribed) :=
      s.subscribed.dispatch "eth_subscribe" (json.getArr?.toOption.getD #[]).toList
      | failWith "eth_subscribe is no subscription method"
    let verdict ← ctx.oracle.ask ["subscribecheck", params]
    let ended ← sameAnswer got
      (if verdict = "ok" then s!"\"0x{hexNat s.nextSubscription}\"" else verdict)
    classify "a subscription is refused" (ended ≠ "ok")
    let s := { s with subscribed }
    pure (if ended = "ok" then { s with nextSubscription := s.nextSubscription + 1
                                        subscriptions := s.subscriptions ++
                                          [(s.nextSubscription, params)] } else s)
  label c := s!"SUBSCRIBE {c.params}"
  build _ := pure ⟨"[\"newHeads\"]", true⟩
  next _ c s := if c.taken then { s with nextSubscription := s.nextSubscription + 1
                                         subscriptions := s.subscriptions ++
                                           [(s.nextSubscription, c.params)] } else s
  buildIn _ s := (fun (params, taken) => ⟨params, taken⟩) <$> genSubscription s.chain

/-- Cancel a subscription. -/
structure Unsubscribe where
  id : Nat

instance : Command Unsubscribe FilterState FilterContext IO where
  apply _ c s := do
    let some (got, subscribed) := s.subscribed.dispatch "eth_unsubscribe" (idParams c.id)
      | failWith "eth_unsubscribe is no subscription method"
    let found := s.subscriptions.any (·.1 = c.id)
    let _ ← sameAnswer got (if found then "true" else "false")
    classify "an active subscription is cancelled" found
    pure { s with subscribed, subscriptions := s.subscriptions.filter (·.1 ≠ c.id) }
  label c := s!"UNSUBSCRIBE {c.id}"
  build _ := pure ⟨0⟩
  next _ c s := { s with subscriptions := s.subscriptions.filter (·.1 ≠ c.id) }
  buildIn _ s := Unsubscribe.mk <$> Gen.nat (.constant 0 (s.nextSubscription + 1))

/-- Push the notifications of the subscriptions, from the view at the last push to the view now. -/
structure Notify where

instance : Command Notify FilterState FilterContext IO where
  apply ctx _ s := do
    let old ← s.notified.build ctx.oracle
    let new ← s.chain.build ctx.oracle
    let got := (fun (pushed : List Json) => Json.arr pushed.toArray) <$>
      s.subscribed.notifications old.view new.view [] []
    let listed := s.subscriptions.map fun (id, params) => s!"[{id}, {params}]"
    let want ← ctx.oracle.ask (["notify"] ++ s.notified.words ++ s.chain.words ++
      [s!"[{", ".intercalate listed}]"])
    let _ ← sameAnswer got want
    let pushed := match got with
      | .ok (.arr items) => items.toList
      | _ => []
    let results := pushed.filterMap fun item =>
      (item.getObjVal? "params" >>= (·.getObjVal? "result")).toOption
    let removed := countRemoved (.ok (.arr results.toArray)) true
    cover (if ctx.long then 20 else 0) "a notification is pushed" (!pushed.isEmpty)
    cover (if ctx.long then 10 else 0) "a notification carries a log that a reorg removed"
      (removed > 0)
    classify "a header is pushed after a reorg"
      (s.reorgs > 0 ∧ results.any fun result => (result.getObjVal? "stateRoot").toOption.isSome)
    classify "the receipts of a block are pushed" (results.any fun result => result matches .arr _)
    classify "two subscriptions or more are notified" (2 ≤ (pushed.filterMap fun item =>
      ((item.getObjVal? "params" >>= (·.getObjVal? "subscription")).toOption.map
        (·.compress))).eraseDups.length)
    pure { s with notified := s.chain }
  label _ := "NOTIFY the subscriptions"
  build _ := pure ⟨⟩
  next _ _ s := { s with notified := s.chain }

/-! ## The scenario -/

/-- The first filters and subscriptions of a scenario, which its start state already holds.

Each sequence then has a filter of every log, a filter of new blocks and two subscriptions.

So its first polls have something to report. -/
def firstInstalls (oracle : Oracle) (s : FilterState) : TestT IO FilterState := do
  annotate s!"the chain at the start: {reprStr s.chain}"
  let built ← s.chain.build oracle
  let mut table := s.table
  for (method, params, want) in [("eth_newFilter", [Json.mkObj []], "\"0x0\""),
      ("eth_newBlockFilter", [], "\"0x1\"")] do
    let some (got, after) := table.dispatch built.view s.arrivals method params
      | failWith s!"{method} is no filter method"
    let _ ← sameAnswer got want
    table := after
  let mut subscribed := s.subscribed
  for (params, want) in [([Json.str "newHeads"], "\"0x0\""),
      ([Json.str "logs", Json.mkObj []], "\"0x1\"")] do
    let some (got, after) := subscribed.dispatch "eth_subscribe" params
      | failWith "eth_subscribe is no subscription method"
    let _ ← sameAnswer got want
    subscribed := after
  pure { s with table, subscribed }

/-- The filters and the subscriptions of a node report what the model reports, poll after poll.

The commands install filters and subscribe, move the chain, and poll.

The chain grows, changes its branch, takes a branch back, and loses its lowest blocks. -/
def filterScenario (oracle : Oracle) (tests : Nat) : Property IO :=
  let ctx : FilterContext := ⟨oracle, decide (tests ≥ 100)⟩
  let start (chain : ChainSpec) : FilterState :=
    let chain := { chain with side := [], pending := none }
    { chain, shelf := [], branch := 1, arrivals := [], nextFilter := 2
      watches := [⟨0, "logs", "{}", chain, 0⟩, ⟨1, "blocks", "-", chain, 0⟩]
      nextSubscription := 2, subscriptions := [(0, "[\"newHeads\"]"), (1, "[\"logs\", {}]")]
      notified := chain, reorgs := 0, table := {}, subscribed := {} }
  (scenarioFrom (start <$> genChainSpec) .madhouse ctx
    [Command.gen Install, Command.gen Install, Command.gen Extend, Command.gen Extend,
      Command.gen Reorg, Command.gen Reorg, Command.gen Reorg, Command.gen Return,
      Command.gen Prune, Command.gen Arrive, Command.gen Poll, Command.gen Poll, Command.gen Poll,
      Command.gen Poll, Command.gen AllLogs, Command.gen Uninstall, Command.gen Subscribe,
      Command.gen Unsubscribe, Command.gen Notify, Command.gen Notify, Command.gen Notify]
    (.linear 1 50) (firstInstalls oracle)).withTests tests

end RpcProperty
