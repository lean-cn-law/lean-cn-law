#!/usr/bin/env python3
"""Compose binding hints with the existing public follow-up queue.

This module does not collect, compile, infer bindings, or implement #1918.
Live integration requires #1924 (also contained in #1918) and #2043. On main,
the composition example/tests run independently; missing predecessors are an
explicit incomplete result, never an empty binding comparison.
"""
from __future__ import annotations

from copy import deepcopy
import importlib
import sys

import build_review


class BindingUnavailable(ValueError):
    """An incomplete integration, rather than evidence of no change."""


def dependencies():
    try:
        codec = importlib.import_module("review_bindings")
        comparator = importlib.import_module("review_binding_impact")
    except ImportError as exc:
        raise BindingUnavailable("binding_prerequisites_missing") from exc
    import review_impact
    if (not callable(getattr(review_impact, "validate", None))
            or any(not callable(getattr(codec, name, None)) for name in ("decode", "encode", "collect"))
            or not callable(getattr(comparator, "compare", None))):
        raise BindingUnavailable("binding_protocol_incompatible")
    return codec, comparator


def decode_pair(texts):
    """Use the predecessor's strict envelope/record decoder on BOTH sides."""
    if len(texts) != 2:
        raise ValueError("two binding evidence documents required")
    codec, _ = dependencies()
    return tuple(codec.decode(text) for text in texts)


def compare_bindings(pair, binding_pair):
    """Compare only matching decoded evidence, including the complete graph."""
    codec, comparator = dependencies()
    if len(pair) != 2 or len(binding_pair) != 2:
        raise ValueError("two binding snapshots required")
    # Revalidate programmatic callers too; incomplete rows must not become zero.
    checked = tuple(codec.decode(codec.encode(*side)) for side in binding_pair)
    if any(snapshot != side[0] for snapshot, side in zip(pair, checked)):
        raise ValueError("binding snapshots do not match material/declaration snapshots")
    report = comparator.compare(*checked)
    primary_ids = set(pair[0]["questions"]) | set(pair[1]["questions"])
    if any(row["question"] not in primary_ids for row in report["affected"]):
        raise ValueError("binding impact is not associated with a primary identifier")
    return report


def combine(material, bindings):
    """One primary ID, distinct reasons and side-specific binding paths.

    ``bindings`` must be the genuine #1918 compare result in production. This
    pure composition boundary also permits explicitly labelled test fixtures;
    it never treats a model_candidate as a binding_dependency.
    """
    for index, name in enumerate(("before", "after")):
        if (bindings[name] != dict(head=material[name], edition=material["editions"][index])
                or bindings["coverage"][name]["question_count"] != material["questions"][index]):
            raise ValueError("binding report interval/coverage does not match")
    result = deepcopy(material)
    affected = result["affected"]
    for row in affected.values():
        row["bindings"] = dict(before=[], after=[])
    seen = set()
    for row in bindings["affected"]:
        rid = row["question"]
        if rid in seen:
            raise ValueError("duplicate binding impact primary identifier")
        seen.add(rid)
        item = affected.setdefault(rid, dict(material=[], paths=[]))
        item["bindings"] = {side: deepcopy(row[side]) for side in ("before", "after")}
        for matches in item["bindings"].values():
            if any(match["relation"] not in {"binding_dependency", "model_candidate"}
                   for match in matches):
                raise ValueError("unknown binding relation")
    result["affected"] = dict(sorted(affected.items()))
    result["binding_comparison"] = deepcopy(bindings)
    return result


def coverage(comparison):
    report = comparison["binding_comparison"]
    return {key: deepcopy(report[key]) for key in (
        "assessment", "coverage_complete", "definition_comparison", "uncompiled_sides",
        "unmatched_changes", "coverage",
    )}


def unresolved_questions(comparison):
    report = comparison["binding_comparison"]
    return {rid for side in report["coverage"].values()
            for rid in (side["unresolved"] or {})}


def cache_identity(binding_pair, comparison, context):
    """Commit to full inputs (including duplicates), coverage and distribution.

    Never key reuse only by a visible reading status, affected IDs, or a zero
    count. This digest detects different inputs; it is not source attestation.
    """
    return build_review.digest(build_review.canonical(dict(
        binding_inputs=binding_pair, comparison=comparison,
        coverage=coverage(comparison), context=context)))


def main():
    try:
        dependencies()
    except BindingUnavailable as exc:
        print(build_review.canonical(dict(status="incomplete", reason=str(exc),
                                          binding_comparison=None)))
        return 2
    print(build_review.canonical(dict(status="available", reason="predecessor_interfaces_present",
                                      binding_comparison=None)))
    return 0


if __name__ == "__main__":
    sys.exit(main())
