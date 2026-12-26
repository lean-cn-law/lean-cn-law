"""Recheck local support plans before building a review question.

Each obligation describes one counterexample and one *joint* source failure.
A plan must hit every obligation. The caller establishes the question, both
complete obligation tables and the current registry revision independently
of the incoming bundle. This module neither issues nor authenticates evidence.
"""
from __future__ import annotations

from dataclasses import dataclass

import build_review


@dataclass(frozen=True)
class Obligation:
    row: str
    faults: tuple[str, ...]
    choices: frozenset[str]


@dataclass(frozen=True)
class Table:
    version: str
    members: frozenset[str]
    obligations: tuple[Obligation, ...]

    def material(self):
        rows = []
        seen = set()
        for item in self.obligations:
            key = (item.row, tuple(sorted(item.faults)))
            if not item.row or key in seen or not item.choices <= self.members:
                raise ValueError("ambiguous or out-of-bounds support obligation")
            seen.add(key)
            rows.append(dict(row=item.row, faults=list(key[1]), choices=sorted(item.choices)))
        if not self.version:
            raise ValueError("missing support version")
        return dict(version=self.version, members=sorted(self.members), rows=rows)


@dataclass(frozen=True)
class Registry:
    """Trusted current revision and active source reference, including revocations."""
    revision: str
    confirmed: frozenset[str]
    active_source: str | None = None


@dataclass(frozen=True)
class VerifiedExit:
    """Local reference checked by the receiver, never decoded from an answer."""
    binding: str
    revision: str
    source: str
    retired: frozenset[str]


def _interval(question, before, after):
    pair = dict(before=before.material(), after=after.material())
    content = dict(question=build_review.evidence_material(question), **pair)
    return build_review.digest(build_review.canonical(content)), pair


def binding(question, before, after):
    """Address the full ordered pair, including the underlying question material."""
    return _interval(question, before, after)[0]


def recheck(question, before, after, plans, *, registry, exit_record=None,
            residual=False):
    """Review supplied old passes. Only confirmed membership permits an in-scope hit.

    The default checks every target row. Optional pruning records the old
    witness for each inferred row, separately from the review material.
    """
    if not registry.revision or not registry.confirmed <= after.members:
        raise ValueError("missing registry revision or invalid confirmed membership")
    scope, pair = _interval(question, before, after)
    retired = frozenset()
    state = "missing"
    if exit_record is not None:
        state = "unusable"
        if (exit_record.binding == scope and exit_record.revision == registry.revision
                and registry.active_source and exit_record.source == registry.active_source
                and exit_record.retired
                and exit_record.retired <= before.members - after.members):
            state = "verified"
            retired = exit_record.retired

    # A hit on one whole old row suffices if all alternatives outside the
    # target row are independently excluded. Never infer exit from absence.
    checked, inferred = [], []
    for i, target in enumerate(after.obligations):
        if residual:
            witness = next((j for j, old in enumerate(before.obligations)
                            if old.choices - target.choices <= retired), None)
            if witness is not None:
                inferred.append(dict(target=i, previous=witness))
                continue
        checked.append(i)

    results = []
    for plan in sorted(set(plans), key=sorted):
        if not plan <= before.members or any(plan.isdisjoint(old.choices)
                                             for old in before.obligations):
            raise ValueError("expected an old passing support plan")
        if plan & retired:
            results.append(dict(plan=sorted(plan), status="outside", missed=None))
            continue
        missed = [i for i in checked if plan.isdisjoint(after.obligations[i].choices)]
        pending = sorted(plan - registry.confirmed)
        results.append(dict(plan=sorted(plan), pending=pending, missed=missed,
                            status="membership_pending" if pending else "in_scope"))

    # Both routes produce identical keys. Changes in authority, version, reasons
    # or the plan results remain visible even if the answer itself is unchanged.
    evidence = dict(scope=scope, revision=registry.revision, confirmed=sorted(registry.confirmed),
                    exit=state, retired=sorted(retired), source=registry.active_source, **pair)
    return dict(evidence=evidence, results=results, checked=checked, inferred=inferred)
