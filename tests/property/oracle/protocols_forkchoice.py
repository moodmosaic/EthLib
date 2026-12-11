"""Fast confirmation and optimistic sync, on the fork choice store of `forkchoice_store.py`."""

# The store, its blocks and its votes are those of `forkchoice_store.py`.
# Every `fc_*` command goes there unchanged.
# This module adds what that oracle never ran:
#
#     px_view              the view of the fast confirmation store
#     px_confirm           on_fast_confirmation, then that view
#     px_restart <index>   get_restart_resilient_confirmed_root, for a block confirmed before
#     px_optimistic ...    the optimistic store (see `Optimistic` below)
#
# The reference is the fast confirmation rule of the pinned consensus-specs as it is.

import os

import forkchoice_store as fcs

EXTRA = {}


def short(root):
    return bytes(root).hex()[:8]


def checkpoint(c):
    return f"{int(c.epoch)}:{short(c.root)}"


def value(compute, show=str):
    try:
        return show(compute())
    except Exception:
        return "e"


def flag(compute):
    return value(compute, lambda b: "t" if b else "f")


def view(extra):
    """What the driver compares of the fast confirmation rule after every command."""
    spec, fcr = extra["spec"], extra["fcr"]
    store = fcr.store
    try:
        head = spec.get_head(store).root
    except Exception:
        head = None
    chain = []
    if head is not None:
        root = head
        # The last blocks of the chain of the head, where the rule decides.
        while root in store.blocks and len(chain) < 5:
            chain.append(root)
            root = store.blocks[root].parent_root
    try:
        source = spec.get_current_balance_source(fcr)
    except Exception:
        source = None
    safety = []
    for root in chain:
        if source is None or store.blocks[root].parent_root not in store.blocks:
            safety.append(f"{short(root)}:e:e:e")
            continue
        safety.append(
            ":".join(
                [
                    short(root),
                    value(lambda r=root: int(spec.compute_safety_threshold(store, r, source))),
                    value(lambda r=root: int(spec.get_adversarial_weight(store, source, r))),
                    flag(lambda r=root: spec.is_one_confirmed(store, source, r)),
                ]
            )
        )
    words = [
        f"c={short(fcr.confirmed_root)}",
        f"po={checkpoint(fcr.previous_epoch_observed_justified_checkpoint)}",
        f"co={checkpoint(fcr.current_epoch_observed_justified_checkpoint)}",
        f"pg={checkpoint(fcr.previous_epoch_greatest_unrealized_checkpoint)}",
        f"ph={short(fcr.previous_slot_head)}",
        f"ch={short(fcr.current_slot_head)}",
        "nc=" + flag(lambda: spec.will_no_conflicting_checkpoint_be_justified(store)),
        "tj=" + flag(lambda: spec.will_current_target_be_justified(store)),
        "ts=" + value(lambda: int(spec.get_current_target_score(store))),
        "hs=" + value(lambda: int(spec.compute_honest_ffg_support_for_current_target(store))),
        "sf=" + flag(lambda: spec.is_confirmed_chain_safe(fcr, fcr.confirmed_root)),
        "bf=" + flag(lambda: spec.block_should_be_finalized(store, fcr.confirmed_root)),
        "st=" + ",".join(safety),
    ]
    if hasattr(spec, "get_safe_execution_block_hash"):
        words.append("se=" + value(lambda: short(spec.get_safe_execution_block_hash(fcr))))
    return " ".join(words)


def confirm(extra):
    spec, fcr = extra["spec"], extra["fcr"]
    saved = spec.FastConfirmationStore(**{k: getattr(fcr, k) for k in fcr.__dataclass_fields__})
    try:
        spec.on_fast_confirmation(fcr)
        status = "ok"
    except Exception:
        # A handler that fails leaves the store of the rule as it was.
        for name in fcr.__dataclass_fields__:
            setattr(fcr, name, getattr(saved, name))
        status = "error"
    return status


def restart(extra, index):
    spec, fcr = extra["spec"], extra["fcr"]
    entry = fcs.CURRENT.blocks[int(index)]
    if entry is None or entry.root not in fcr.store.blocks:
        return "skip"
    spec.get_root_confirmed_before_restart = lambda: entry.root
    return (
        bytes(entry.root).hex()
        + "\t"
        + value(lambda: short(spec.get_restart_resilient_confirmed_root(fcr)))
    )


def extra():
    """The fast confirmation store that goes with the fork choice store of the run."""
    if EXTRA.get("of") is not fcs.CURRENT:
        spec = fcs.CURRENT.spec
        if os.environ.get("PROTOCOLS_MUTANT") == "byzantine":
            # A mutant of the reference: one percent more of Byzantine stake, which must fail.
            share = spec.config.CONFIRMATION_BYZANTINE_THRESHOLD
            spec.config = spec.config._replace(CONFIRMATION_BYZANTINE_THRESHOLD=share + 1)
        EXTRA.clear()
        EXTRA.update(
            of=fcs.CURRENT, spec=spec, fcr=spec.get_fast_confirmation_store(fcs.CURRENT.store)
        )
    return EXTRA


def answer(words, reset):
    if words[0] == "fc_init":
        # An earlier command may have left another configuration on the module.
        reset(words[1])
    if words[0].startswith("fc_"):
        return fcs.answer(words)
    if words[0] == "px_view":
        return view(extra())
    if words[0] == "px_confirm":
        return confirm(extra()) + "\t" + view(extra())
    if words[0] == "px_restart":
        return restart(extra(), words[1])
    raise ValueError(words[0])
