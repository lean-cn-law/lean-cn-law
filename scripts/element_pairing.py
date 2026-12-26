#!/usr/bin/env python3
"""Measure sensitivity to condition swaps within compiled two-rule paragraphs.

This is a structural diagnostic. The original predictions are not gold labels.
"""

from __future__ import annotations

import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

import evaluate_elements as elements


def bindings(rules: list) -> Counter:
    """Ignore rule order but retain multiplicity and within-rule associations."""
    result = Counter()
    for rule in rules:
        kind, who = rule[:2]
        conditions = elements.predicted([rule])["cond"]
        result[kind, elements.compact(who), frozenset(conditions)] += 1
    return result


def changes(original: list, variant: list) -> dict:
    return {"fields_changed": elements.predicted(original) != elements.predicted(variant),
            "bindings_changed": bindings(original) != bindings(variant)}


def quote_alignment(conditions: tuple[set[str], set[str]], quotes: tuple[str, str]) -> str:
    """Which assignment, if any, places every condition in its own quote?"""
    def fits(first: str, second: str) -> bool:
        return all(elements.fragment(c, quote)
                   for group, quote in zip(conditions, (first, second), strict=True) for c in group)

    original = fits(*quotes)
    swapped = fits(*reversed(quotes))
    if original and swapped:
        return "both"
    if original:
        return "original_only"
    return "swapped_only" if swapped else "neither"


def audit(predictions: dict, details: bool = False) -> dict:
    counts = dict.fromkeys(("two_rules", "empty_condition", "same_conditions", "same_kind_and_actor",
                            "different_kind", "same_kind_different_actor"), 0)
    tests = {name: {"fields_changed": 0, "bindings_changed": 0}
             for name in ("swap_conditions", "reverse_rules")}
    alignment = dict.fromkeys(("original_only", "swapped_only", "both", "neither"), 0)
    cases = []
    for (law, article, para), rules in sorted(predictions.items()):
        if len(rules) != 2:
            continue
        counts["two_rules"] += 1
        a, b = rules
        left, right = (elements.predicted([r]) for r in rules)
        if not left["cond"] or not right["cond"]:
            counts["empty_condition"] += 1
            continue
        if left["cond"] == right["cond"]:
            counts["same_conditions"] += 1
            continue
        if a[0] != b[0]:
            group = "different_kind"
        elif left["who"] != right["who"]:
            group = "same_kind_different_actor"
        else:
            counts["same_kind_and_actor"] += 1
            continue
        counts[group] += 1
        match = quote_alignment((left["cond"], right["cond"]),
                                (elements.compact(a[-1]), elements.compact(b[-1])))
        alignment[match] += 1
        swapped = [a.copy(), b.copy()]
        swapped[0][2], swapped[1][2] = b[2], a[2]
        results = {"swap_conditions": changes(rules, swapped),
                   "reverse_rules": changes(rules, [b, a])}
        for test, result in results.items():
            for metric, changed in result.items():
                tests[test][metric] += int(changed)
        if details:
            cases.append({"law_id": law, "article": article, "para": para, "group": group,
                          "quote_alignment": match,
                          "original": [{"kind": kind[12:], "who": who, "cond": cond, "quote": quote}
                                       for kind, who, cond, _, _, _, quote in rules],
                          **results})
    report = {"paragraphs": len(predictions), "selection": counts,
              "tested": counts["different_kind"] + counts["same_kind_different_actor"],
              "tests": tests, "quote_alignment": alignment}
    if details:
        report["cases"] = cases
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--details", action="store_true", help="include original pairs and per-case results")
    parser.add_argument("--mirror", type=Path, help="verify every quote against the pinned corpus")
    args = parser.parse_args()
    index, coverage = (json.loads(path.read_bytes()) for path in (elements.INDEX, elements.COVERAGE))
    if any(d["pinned_mirror_commit"] != elements.PINNED_COMMIT for d in (index, coverage)):
        raise ValueError("unexpected corpus snapshot")
    laws = {r["law_id"]: r for r in index["statutes"]}
    dump = elements.export(index["statutes"])
    predictions = elements.read_export(dump, laws, coverage)
    checked = elements.source_check(args.mirror, laws, predictions) if args.mirror else None
    print(json.dumps({"mirror": elements.PINNED_COMMIT, "quotes_checked": checked,
                      "compiled_export_sha256": sha256(dump).hexdigest(),
                      **audit(predictions, args.details)}, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
