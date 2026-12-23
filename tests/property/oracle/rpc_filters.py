"""A model of the filters and the subscriptions of a node, between two views of its chain."""

#     filterinstall <filter>
#         Whether `eth_newFilter` takes a filter: `ok`, or `error <codes>`.
#     filterpoll <old view> <new view> <kind> <filter>
#         What a poll reports between the view at the last poll and the view now, as JSON text.
#         The kind is `logs` or `blocks`, and a block filter has the filter `-`.
#     subscribecheck <params>
#         Whether `eth_subscribe` takes its parameters: `ok`, or `error <codes>`.
#     notify <old view> <new view> <subscriptions>
#         The notifications between two views, for a JSON list of `[identifier, kind, argument]`.
#
# A view is the four words of `rpc_logs.py`: activations, blocks, blocks off the chain, marks.
#
# The source is `src/eth/filter.yaml` and `src/eth/subscribe.yaml` of execution-apis.
# It says that a poll returns the logs or the block hashes since the last poll.
# It says that a log that a reorg removes is pushed with `removed: true`.
# It does not say which blocks a polled filter covers, nor the order of the logs.
# The model reads those as EthLib writes them down in `Rpc/FilterChanges.lean`.
# - A block left the chain when the later view holds its height and has no such canonical hash.
# - A number bound and `earliest` fix a side of the range; any other bound moves with the chain.
# - The removed logs come first, then the new ones, each group in the order of the chain.

import json

from rpc_logs import (
    RefusedError,
    chain_of,
    hash_of,
    invalid,
    matching,
    quantity,
    read_filter,
    receipts,
)


def left(old, new):
    """The canonical blocks of a view that a later view took off its chain, in order.

    A block below the lowest block of the later view is pruned there, not taken off.
    """
    kept = {block.hash for block in new.blocks}
    lowest = new.blocks[0].number
    return [block for block in old.blocks if block.number >= lowest and block.hash not in kept]


def log_changes(old, new, filt):
    """The logs of a filter between two views: those of the blocks that left, then the new ones."""
    addresses, topics, digest, first, last = read_filter(filt)

    def fixed(bound):
        if bound == "earliest":
            return new.blocks[0].number
        return None if isinstance(bound, str) else bound

    low, high = fixed(first), fixed(last)

    def reads(block):
        if digest is not None:
            return block.hash == digest
        return (low is None or low <= block.number) and (high is None or block.number <= high)

    removed = matching([b for b in left(old, new) if reads(b)], addresses, topics)
    added = matching([b for b in left(new, old) if reads(b)], addresses, topics)
    return [dict(log, removed=True) for log in removed] + added


def answer(compute):
    try:
        return json.dumps(compute(), separators=(",", ":"))
    except RefusedError as refused:
        return f"error {refused}"


def filterinstall(text):
    def compute():
        read_filter(json.loads(text))
        return "ok"

    return answer(compute).strip('"')


def filterpoll(*words):
    old, new = chain_of(words[:4]), chain_of(words[4:8])
    if words[8] == "blocks":
        return answer(lambda: ["0x" + block.hash.hex() for block in left(new, old)])
    return answer(lambda: log_changes(old, new, json.loads(words[9])))


def receipts_filter(value):
    """The transaction hashes of the argument of `transactionReceipts`, or none."""
    if not isinstance(value, dict) or not set(value) <= {"transactionHashes"}:
        raise invalid()
    if "transactionHashes" not in value:
        return None
    if not isinstance(value["transactionHashes"], list):
        raise invalid()
    return [hash_of(entry) for entry in value["transactionHashes"]]


def read_subscription(params):
    """The kind of a subscription and its argument, by the description of `eth_subscribe`."""
    if not isinstance(params, list) or not params or len(params) > 2:
        raise invalid()
    kind = params[0]
    if kind == "newHeads" and len(params) == 1:
        return kind, None
    if kind == "logs" and len(params) == 2:
        read_filter(params[1])
        return kind, params[1]
    if kind == "newPendingTransactions":
        if len(params) == 2 and not isinstance(params[1], bool):
            raise invalid()
        return kind, None
    if kind == "transactionReceipts":
        return kind, receipts_filter(params[1]) if len(params) == 2 else None
    raise invalid()


def subscribecheck(text):
    def compute():
        read_subscription(json.loads(text))
        return "ok"

    return answer(compute).strip('"')


def results(old, new, params):
    """The data of the notifications of one subscription between two views."""
    kind, argument = read_subscription(params)
    if kind == "newHeads":
        return [block.header_json() for block in left(new, old)]
    if kind == "logs":
        return log_changes(old, new, argument)
    if kind == "transactionReceipts":
        out = []
        for block in left(new, old):
            found = receipts(new, block)
            # An empty list of hashes keeps every receipt, as no list does.
            if argument:
                found = [
                    receipt
                    for receipt, tx in zip(found, block.txs, strict=True)
                    if tx.hash in argument
                ]
            # A block with no receipt to push sends nothing.
            if found:
                out.append(found)
        return out
    # The model has no pool, so no transaction arrives.
    return []


def notify(*words):
    old, new = chain_of(words[:4]), chain_of(words[4:8])

    def compute():
        return [
            {
                "jsonrpc": "2.0",
                "method": "eth_subscription",
                "params": {"subscription": quantity(identifier), "result": result},
            }
            for identifier, params in json.loads(words[8])
            for result in results(old, new, params)
        ]

    return answer(compute)


COMMANDS = {
    "filterinstall": filterinstall,
    "filterpoll": filterpoll,
    "subscribecheck": subscribecheck,
    "notify": notify,
}
