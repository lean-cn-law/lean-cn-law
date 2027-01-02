#!/usr/bin/env python3
"""Run an exhaustive deterministic shard of the scripts/tests unittest suite."""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import subprocess
from collections import defaultdict
from itertools import groupby
import sys
from pathlib import Path
import unittest
from zlib import crc32

ROOT = Path(__file__).resolve().parents[2]


class LiveFailureResult(unittest.TextTestResult):
    """Keep exact failing test identities available even if a runner stops
    before unittest prints its final aggregate report."""

    def _report_failure(self, test, trace):
        self.stream.writeln()
        self.stream.writeln(f"REGRESSION FAILURE: {test.id()}")
        self.stream.writeln(trace)
        self.stream.flush()

    def addFailure(self, test, err):
        super().addFailure(test, err)
        self._report_failure(test, self.failures[-1][1])

    def addError(self, test, err):
        super().addError(test, err)
        self._report_failure(test, self.errors[-1][1])

    def addSubTest(self, test, subtest, err):
        super().addSubTest(test, subtest, err)
        if err is not None:
            recorded = self.failures if issubclass(err[0], test.failureException) else self.errors
            self._report_failure(subtest, recorded[-1][1])


def cases(suite):
    for test in suite:
        if isinstance(test, unittest.TestSuite):
            yield from cases(test)
        else:
            yield test


# Each of these suites builds a real ledger or review snapshot in setUpClass.
# Keep each fixture on one worker, placing the heaviest corpus builders on
# the national shards (1, 3) so the core runner (0, 2) finishes its offline
# corpus work before Lean checks start. Balance compiled probes separately.
SHARED_FIXTURES = (
    "test_review_bindings.BindingTests",
    "test_review_evidence.EvidenceTests",
    "test_review_pages.ReviewTests",
    "test_defect_ledger.UnifiedDefectLedgerTests",
)


# Relative costs from --durations for the slowest multi-compile probes.
# Use the same hints on all workers. New or renamed tests default to one unit.
PROBE_CLASS = "test_semantics_conformance.ConformanceTest"
# On a larger runner, a handful of medium-sized compiled probes can use
# the spare capacity of the Git replay workers. On a small runner both
# groups share a checkout and still execute the class fixture only once.
REPLAY_PROBES = {
    "test_central_edition_family_rejects_raw_references": 7,
    "test_registered_organization_names_require_reused_typed_roles": 6,
    "test_organization_identity_requires_bound_name_owner": 6,
    "test_auxiliary_anti_escape_and_guillemet_audit": 6,
}
PROBE_WEIGHTS = {
    **REPLAY_PROBES,
    "test_rule_comparison_theorems_require_grounded_distinct_modeled_rules": 11,
    "test_anti_bypass_transition_downgrades_only_new_checks_and_keeps_existing_strict": 11,
    "test_pending_rejects_already_registered_keys_and_titles": 9,
    "test_versioned_model_discovery_and_registered_split": 8,
    "test_edition_family_scope_rejects_removed_and_wrong_editions": 5,
    "test_review_projection_has_distinct_classification_and_still_bound": 4,
}


def probe_workers(ids, count):
    costs = {}
    for tid in ids:
        cls, _, method = tid.rpartition(".")
        if cls == PROBE_CLASS:
            costs[tid] = PROBE_WEIGHTS.get(method, 1)
    # The core runner also executes the repository checks, the PR gates
    # and a larger audit. Give the national runner more of the compiled
    # probes. Other shard counts keep their original uniform distribution.
    shares = (4, 10, 4, 10) if count == 4 else (1,) * count
    loads = [0] * count
    for tid in sorted(costs, key=lambda key: (-costs[key], key)):
        worker = min(range(count), key=lambda i: loads[i] / shares[i])
        loads[worker] += costs[tid]
        yield tid, worker


def partition(tests, index: int, count: int):
    """Preserve discovery order; interleave sorted IDs for class-level balance."""
    if not 0 <= index < count:
        raise ValueError("shard index must be in [0, count)")
    ids = [test.id() for test in tests]
    if len(ids) != len(set(ids)):
        raise ValueError("duplicate test IDs in unittest discovery")
    # Keep the general partitioner usable for small suites and other counts.
    if count == len(SHARED_FIXTURES) and len(ids) >= 2 * count:
        owners = {name: i for i, name in enumerate(SHARED_FIXTURES)}
        owners.update({
            "test_constitution_history.ConstitutionHistoryTests": 0,
            # The core cache already contains TimePeriod and its statutory bridge.
            "test_creditor_revocation_deadline.CreditorRevocationDeadlineTests": 0,
            # Both Civil Code probes use the same national modules. Keep the
            # class together even if the restored cache lacks those modules.
            "test_normverify_fast.NormVerifyFastLeanIntegrationTest": 1,
            "test_lean_inventory.NativeTheoremInventoryTests": 3,
            # One full corpus setup and a single workbench fixture.
            "test_outdated_reference_scan.RealCorpusOutdatedReferenceTests": 2,
            "test_review_proof_bindings.IntegrationTests": 1,
            "test_theorem_map.PageTests": 1,
            "test_theorem_map.BuildTests": 2,
            "test_review_ledger.ReviewLedgerTests": 3,
        })
        fixed = {tid: owners[cls] for tid in ids
                 if (cls := tid.rpartition(".")[0]) in owners}
        fixed.update(probe_workers(ids, count))
    else:
        fixed = {}
    if len(ids) - len(fixed) < count:
        fixed = {}
    # Interleave each class separately. A new method can only change that
    # class's assignments. Use a stable starting offset across processes,
    # so small classes do not all land on shard zero.
    remaining = sorted(set(ids) - fixed.keys())
    owners = {}
    for cls, group in groupby(remaining, key=lambda tid: tid.rpartition(".")[0]):
        offset = crc32(cls.encode("utf-8"))
        for position, tid in enumerate(group):
            owners[tid] = (offset + position) % count
    if len(set(owners.values())) < count:
        # Tiny suites may have too few distinct starting offsets.
        owners = {tid: i % count for i, tid in enumerate(remaining)}
    selected = {tid for tid, owner in (fixed | owners).items() if owner == index}
    if not selected:
        raise ValueError("empty regression shard")
    return [test for test in tests if test.id() in selected]


# Only balance work within each original shard. Keep class fixtures intact.
# Only suites that need neither Lake nor the toolchain may start with
# the cache downloads. In particular, counterexample search runs real Lean.
CORPUS_MODULES = {
    "test_review_followup", "test_review_followup_integrity", "test_review_followup_live",
    "test_review_binding_auto", "test_review_binding_registry", "test_ji_authority_audit",
    "test_sweep_sources", "test_numeric_rule_trace", "test_sync_registry",
    "test_reader_navigation", "test_national_norm_review", "test_review_evidence",
    "test_review_bindings", "test_defect_ledger", "test_review_pages", "test_theorem_map",
    "test_admin_regs_z3_sweep", "test_cross_level_cascade_audit", "test_outdated_reference_scan",
    # These read committed data or run Python tools in temporary fixtures.
    # Leave tests of compiled declarations and Lean subprocesses until Lake
    # is ready, even if they exercise a similarly named report.
    "test_norm_review_question", "test_decompose_compound_penalties",
    "test_citation_candidates", "test_citation_evidence_gaps", "test_admin_version_history",
    "test_national_z3_summary", "test_national_z3_status",
}

# Both probes and other get private Lake-ready checkouts. Move these suites
# as a unit within each shard, including both parts of the fast check.
# Match exact module names so new projection reports keep their default group.
PROBE_MODULES = {
    "test_bonus_tax_comparison",
    "test_cooperative_exit_projection",
    "test_criminal_reconciliation_projection",
    "test_fisheries_licensing_projection",
    "test_forced_blood_injury_projection",
    "test_normverify_fast",
    "test_notarization_effects_projection",
    "test_occupational_ban_projection",
    "test_preschool_funding_projection",
    "test_repo_infra",
    "test_rural_land_use_projection",
}


def case_group(case):
    name = case.id()
    module = name.partition(".")[0]
    cls, _, method = name.rpartition(".")
    if cls == PROBE_CLASS:
        return "replays" if method in REPLAY_PROBES else "probes"
    # Builder probes use the same compiled helpers as conformance tests.
    if module in PROBE_MODULES or cls == "test_legal_model_builders.LegalModelBuildersLeanVerificationTest":
        return "probes"
    if module == "test_semantic_counterexample_agent":
        return "replays"
    if module in CORPUS_MODULES:
        return "corpus"
    return "other"


# Additional runner partitions never select new tests: they subdivide the
# original per-index group exactly, preserving the existing discovery order.
MATRIX_GROUPS = ("corpus", "probes", "replays", "other")


def matrix_plan(discovered, indices, *, count=4, other_parts=3, weights=None):
    """Generate deterministic slots; previous measured costs are hints only."""
    indices = list(indices)
    if not indices or len(indices) != len(set(indices)) or any(
            type(i) is not int or not 0 <= i < count for i in indices):
        raise ValueError("invalid matrix shard indices")
    if type(other_parts) is not int or not 1 <= other_parts <= 16:
        raise ValueError("invalid matrix part limit")
    weights = weights or {}
    if any(type(v) not in (int, float) or not math.isfinite(v) or v <= 0 for v in weights.values()):
        raise ValueError("invalid measured cost hint")
    slots = {}
    for index in sorted(indices):
        original = partition(discovered, index, count)
        for group in MATRIX_GROUPS:
            group_cases = [case.id() for case in original if case_group(case) == group]
            if not group_cases:
                continue
            if group != "other":
                slots[f"{index}-{group}-0"] = group_cases
                continue
            classes = defaultdict(list)
            for tid in group_cases:
                classes[tid.rpartition(".")[0]].append(tid)
            bins = [set() for _ in range(min(other_parts, len(classes)))]
            loads = [0.] * len(bins)
            cost = lambda ids: sum(weights.get(tid, 1.) for tid in ids)
            for cls, members in sorted(classes.items(), key=lambda item: (-cost(item[1]), item[0])):
                owner = min(range(len(bins)), key=lambda i: (loads[i], i))
                bins[owner].update(members)
                loads[owner] += cost(members)
            for j, ids in enumerate(bins):
                slots[f"{index}-{group}-{j}"] = [tid for tid in group_cases if tid in ids]
    result = dict(schema=1, count=count, indices=sorted(indices),
                  other_parts=other_parts, slots=slots)
    validate_matrix_plan(discovered, result)
    return result


def validate_matrix_plan(discovered, plan):
    """Independently prove exact exhaustive/disjoint original-group selection."""
    if set(plan) != {"schema","count","indices","other_parts","slots"} or plan["schema"] != 1:
        raise ValueError("invalid regression matrix plan")
    count, indices, parts = plan["count"], plan["indices"], plan["other_parts"]
    if (type(count) is not int or count < 1 or not indices or
            any(type(i) is not int or not 0 <= i < count for i in indices) or
            indices != sorted(set(indices)) or type(parts) is not int or not 1 <= parts <= 16):
        raise ValueError("invalid regression matrix scope")
    expected = {}
    for index in indices:
        original = partition(discovered, index, count)
        for group in MATRIX_GROUPS:
            expected[index, group] = [case.id() for case in original if case_group(case) == group]
    seen = defaultdict(set)
    class_owners = {}
    for slot, ids in plan["slots"].items():
        try:
            ix, group, part = slot.split("-")
            index, j = int(ix), int(part)
        except (ValueError, AttributeError):
            raise ValueError("invalid regression matrix slot") from None
        if (slot != f"{index}-{group}-{j}" or (index, group) not in expected or
                not 0 <= j < (parts if group == "other" else 1) or
                not isinstance(ids, list) or not ids):
            raise ValueError("invalid regression matrix slot")
        allowed = expected[index, group]
        chosen = set(ids)
        if (len(chosen) != len(ids) or ids != [tid for tid in allowed if tid in chosen]
                or seen[index, group] & chosen):
            raise ValueError("extra, repeated or reordered regression selection")
        seen[index, group].update(chosen)
        if group == "other":
            for tid in ids:
                key = index, tid.rpartition(".")[0]
                if class_owners.setdefault(key, slot) != slot:
                    raise ValueError("shared test class split between matrix slots")
    if any(seen[key] != set(ids) for key, ids in expected.items()):
        raise ValueError("incomplete regression matrix coverage")


def matrix_digest(plan):
    return hashlib.sha256(json.dumps(plan, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def verify_matrix_receipts(discovered, plan, identity, receipts):
    """Only exact successful same-source batch receipts can cover the gate.

    Caller separately verifies official job provenance and successful
    conclusion. This function cannot override or stand in for either.
    """
    validate_matrix_plan(discovered, plan)
    seen = set()
    required = {"identity","plan","slot","selection","successful"}
    for receipt in receipts:
        if set(receipt) != required or receipt["identity"] != identity or receipt["plan"] != matrix_digest(plan):
            raise ValueError("cross-run or source regression receipt")
        slot = receipt["slot"]
        if slot in seen or slot not in plan["slots"]:
            raise ValueError("duplicate or unknown regression receipt slot")
        if receipt["successful"] is not True or receipt["selection"] != plan["slots"][slot]:
            raise ValueError("failed or incomplete regression receipt")
        seen.add(slot)
    if seen != set(plan["slots"]):
        raise ValueError("missing regression receipt")


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--index", type=int)
    parser.add_argument("--count", type=int)
    parser.add_argument("--matrix-plan", type=Path)
    parser.add_argument("--matrix-slot")
    parser.add_argument("--matrix-receipt", type=Path)
    parser.add_argument("--group", choices=("probes", "replays", "corpus", "other"), action="append")
    parser.add_argument("--list", action="store_true", help="list selected test IDs without running")
    args = parser.parse_args(argv)
    # Match python -m unittest discovery, which also exposes the repository
    # root for tests importing scripts as a package.
    sys.path.insert(0, str(ROOT))
    loader = unittest.TestLoader()
    discovered = list(cases(loader.discover(str(ROOT / "scripts/tests"))))
    if loader.errors:
        print("\n".join(loader.errors), file=sys.stderr)
        return 1
    if args.matrix_plan is not None:
        if (args.index is not None or args.count is not None or args.group or args.list
                or not args.matrix_slot or not args.matrix_receipt):
            parser.error("matrix execution requires an exact plan, slot and receipt")
        data = json.loads(args.matrix_plan.read_text(encoding="utf-8"))
        ident = data["identity"]
        env = os.environ
        head = subprocess.check_output(["git","rev-parse","HEAD"],cwd=ROOT,text=True).strip()
        if (env.get("GITHUB_EVENT_NAME") != "workflow_dispatch" or
                env.get("GITHUB_REPOSITORY") != "lean-cn-law/lean-cn-law" or
                head != env.get("GITHUB_SHA") or head != env.get("APPROVED_PARTITION_SHA") or
                ident["commit"] != head or ident["tree"] != subprocess.check_output(
                    ["git","rev-parse","HEAD^{tree}"],cwd=ROOT,text=True).strip() or
                ident["run"] != env.get("GITHUB_RUN_ID") or
                ident["attempt"] != env.get("GITHUB_RUN_ATTEMPT") or
                ident["repo"] != env.get("GITHUB_REPOSITORY_ID") or
                ident["base"] != env.get("CNLAW_CI_TRUSTED_BASE_SHA")):
            raise ValueError("matrix execution source mismatch")
        plan = data["matrix"]
        validate_matrix_plan(discovered,plan)
        if data["digest"] != matrix_digest(plan) or args.matrix_slot not in plan["slots"]:
            raise ValueError("wrong discovered matrix slot")
        selected_ids = plan["slots"][args.matrix_slot]
        selected_set = set(selected_ids)
        selected = [case for case in discovered if case.id() in selected_set]
        if [case.id() for case in selected] != selected_ids:
            raise ValueError("actual test selection mismatch")
        print(f"Regression qualification {args.matrix_slot}: {len(selected)}/{len(discovered)} tests",flush=True)
        result = unittest.TextTestRunner(verbosity=1,durations=20,resultclass=LiveFailureResult).run(unittest.TestSuite(selected))
        if not result.wasSuccessful():
            return 1
        # Identical unittest skip/expected-failure semantics to the
        # ordinary runner. The job result and exact slot receipt are both
        # required by the official aggregate.
        with args.matrix_receipt.open("x",encoding="utf-8") as receipt:
            json.dump(dict(identity=ident,plan=data["digest"],slot=args.matrix_slot,
                           selection=selected_ids,successful=True),receipt,sort_keys=True)
        return 0
    if args.index is None or args.count is None or args.matrix_slot or args.matrix_receipt:
        parser.error("ordinary execution requires index and count")
    try:
        selected = partition(discovered, args.index, args.count)
        if args.group:
            selected = [case for case in selected if case_group(case) in args.group]
    except ValueError as error:
        parser.error(str(error))
    if args.list:
        for test in selected:
            print(test.id())
        return 0
    group = "+".join(args.group or ["all"])
    print(f"Regression shard {args.index + 1}/{args.count} ({group}): {len(selected)}/{len(discovered)} tests", flush=True)
    result = unittest.TextTestRunner(verbosity=1, durations=20, resultclass=LiveFailureResult).run(unittest.TestSuite(selected))
    return 0 if result.wasSuccessful() else 1


if __name__ == "__main__":
    raise SystemExit(main())
