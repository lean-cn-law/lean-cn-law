#!/usr/bin/env python3
"""Regression tests for the Git-tree Lean inventory and the CnLawNormVerify audit gate.

Covers the four isolation controls required by the coverage-gap issue: deleting a build
target, omitting one audit record, substituting same-count wrong objects, and reusing
stale version evidence — each must name the concrete missing or extra item.
"""

from __future__ import annotations

import contextlib
import dataclasses
import io
import shutil
import subprocess
import sys
import tempfile
import tomllib
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import sync_registry  # noqa: E402
import verify_coverage  # noqa: E402
from generation import build_norm_verify_audit as generator  # noqa: E402
from verification import norm_verify_scope as scope  # noqa: E402
from verification import verify_norm_verify_audit as gate  # noqa: E402

EXPECTED_AUDITED = {
    "NormSemanticsPilot.unavailableEdition_agreesWith",
    "NormSemanticsPilot.pairingReason_candidates_iff",
    "NormSemanticsPilot.pairingReason_emptyRules_iff",
    "NormSemanticsPilot.pairingReason_same_label_different_rules",
    "NormSemanticsPilot.baselineDefense_certified",
    "NormSemanticsPilot.barRecovery_certified",
    "NormSemanticsPilot.barDefense_under_case_split",
    "NormSemanticsPilot.noLimitationsDefense_certified",
    "NormSemanticsPilot.barDefense_not_certified_by_outcome_alone",
    "NormSemanticsPilot.CrossProvision.timely_demand_respects_original_ceiling",
    "NormSemanticsPilot.ExactTimePeriod.art194p2_exact_bound_unit_aligned",
    "NormSemanticsPilot.ExactTimePeriod.art194p2_exact_strictly_exceeds_legacy_180",
    "NormSemanticsPilot.ExactTimePeriod.art194_exact_calendar_and_residual_witness",
    # Independent expectations from InterpretationImpact.lean, including both row ranges.
    "Impact.Fee.facts_exact",
    "Impact.Fee.applies_iff",
    "Impact.Fee.quantify_eq",
    "Impact.Fee.rewrite_eq",
    "Impact.Fee.routes_exact",
    "Impact.Fee.equivalent_all",
    "Impact.Fee.restricted_overlap",
    "Impact.Fee.transfer",
    "Impact.Fee.amount_transfer",
    "Impact.Fee.unpaid_reuse",
    *(f"Impact.Fee.row{i}" for i in range(1, 27)),
    "Impact.Fee.contractControl",
    "Impact.Fee.linkExact",
    "Impact.Fee.sourceRoute",
    "Impact.Legacy.inputs_exact",
    "Impact.Legacy.sameDomain",
    "Impact.Legacy.control_route",
    "Impact.Legacy.routes_exact",
    "Impact.Legacy.windowAt",
    "Impact.Legacy.clock_exact",
    "Impact.Legacy.waiverSteps",
    "Impact.Legacy.waiverReuse",
    "Impact.Legacy.acceptSteps",
    *(f"Impact.Legacy.row{i}" for i in range(27, 50)),
}


def commit_repo(root: Path) -> str:
    def git(*args: str) -> str:
        return subprocess.run(
            ["git", *args], cwd=root, check=True, capture_output=True, text=True
        ).stdout

    git("init", "-q")
    git("config", "user.email", "test@example.invalid")
    git("config", "user.name", "test")
    git("add", "-A")
    git("commit", "-qm", "fixture")
    return git("rev-parse", "HEAD").strip()


def write(root: Path, rel: str, text: str) -> None:
    path = root / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")


class NormVerifyTimingTests(unittest.TestCase):
    def test_timing_preserves_result_exception_and_flushes_boundaries(self):
        import json
        import subprocess
        from unittest.mock import patch
        from verification.verify_norm_verify_audit import timed_command
        marker = object()
        with patch("builtins.print") as output, patch(
            "verification.verify_norm_verify_audit.time.monotonic", side_effect=[1.0, 3.25]
        ):
            result = timed_command("temporary-lake-build", 3, 2, lambda x: x, marker)
        self.assertIs(result, marker)
        self.assertEqual([c.args[0] for c in output.call_args_list], ["NormVerify timing"] * 2)
        self.assertTrue(all(c.kwargs == {"flush": True} for c in output.call_args_list))
        self.assertEqual([json.loads(c.args[1]) for c in output.call_args_list], [
            {"phase":"temporary-lake-build","batch":2,"count":3,"event":"start"},
            {"phase":"temporary-lake-build","batch":2,"count":3,"event":"end","outcome":"returned","elapsed":2.25},
        ])
        failure = subprocess.CalledProcessError(7, ["lake", "build"], output="original")
        def fail():
            raise failure
        with patch("builtins.print") as output, patch(
            "verification.verify_norm_verify_audit.time.monotonic", side_effect=[1.0, 1.5]
        ):
            with self.assertRaises(subprocess.CalledProcessError) as raised:
                timed_command("layer-native-inventory-command", 4, 1, fail)
        self.assertIs(raised.exception, failure)
        self.assertEqual(raised.exception.returncode, 7)
        self.assertEqual(raised.exception.output, "original")
        self.assertEqual(json.loads(output.call_args_list[-1].args[1]), {
            "phase":"layer-native-inventory-command","batch":1,"count":4,"event":"end",
            "outcome":"exception","error_type":"CalledProcessError","elapsed":0.5,
        })
        self.assertTrue(all(c.kwargs == {"flush": True} for c in output.call_args_list))


class FakeTreeMixin:
    """A minimal committed tree that satisfies the declared scope ledger."""

    def make_tree(self, tmp: str, extra: dict[str, str] | None = None) -> Path:
        root = Path(tmp)
        manifest = "\n".join(f"#print axioms X.t{i}" for i in range(3)) + "\n"
        files = {
            "CnLaw.lean": "import CnLaw.A\n",
            "CnLaw/A.lean": "namespace A\ntheorem t0 : True := trivial\n",
            "CnLaw/AxiomAudit.lean": "#print axioms A.t0\n",
            "CnLawNational.lean": "import CnLawNational.B\n",
            "CnLawNational/B.lean": "theorem t1 : True := trivial\n",
            "CnLawNational/AxiomAudit.lean": "#print axioms CnLawNational.t1\n",
            "CnLawNormVerify.lean": "import CnLawNormVerify.C\n",
            "CnLawNormVerify/C.lean": "theorem t2 : True := trivial\n",
            "CnLawNormVerify/AxiomAudit.lean": manifest,
            "scripts/judgments/replay.lean": "def main : IO UInt32 := pure 0\n",
            "results/report/Replay.lean": "theorem t3 : True := trivial\n",
        }
        files.update(extra or {})
        for rel, text in files.items():
            write(root, rel, text)
        commit_repo(root)
        return root


class ScopeClassificationTests(unittest.TestCase, FakeTreeMixin):
    def test_opt_in_tool_library_registers_all_audited_submodule_targets(self) -> None:
        config = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
        tools = [lib for lib in config["lean_lib"] if lib["name"] == "CnLawTools"]
        self.assertEqual(len(tools), 1)
        self.assertEqual(tools[0].get("roots", ["CnLawTools"]), ["CnLawTools"])
        # Lake's submodule glob exposes every tracked tool for individual
        # audit builds without demanding a phantom CnLawTools.lean file.
        self.assertEqual(tools[0].get("globs"), ["CnLawTools.+"])
        self.assertNotIn("CnLawTools", config["defaultTargets"])

    def test_enumerated_advisories_do_not_exempt_unknown_tool_sources(self) -> None:
        self.assertEqual("advisory-programs", scope._classify_one(
            "scripts/verification/PrintArticleLayers.lean", False))
        self.assertEqual("lean-tests", scope._classify_one("tests/fixtures/authoring/terms/DerivedTerminology.lean", False))
        self.assertIsNone(scope._classify_one("scripts/verification/NewUnreviewed.lean", False))
        self.assertIsNone(scope._classify_one("tests/NotInSuite.lean", False))
        self.assertEqual("stable-data-export", scope._classify_one(
            "scripts/generation/StableDataExport.lean", False))
        self.assertIsNone(scope._classify_one("scripts/generation/OtherExporter.lean", False))

    def test_opt_in_tools_are_audited_not_exempt(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = self.make_tree(tmp, {
                "CnLawTools/StaticBatch.lean": "namespace Tool\ntheorem checked : True := trivial\nend Tool\n",
                "CnLawTools/Constitution.lean": "import CnLawTools.StaticBatch\n",
            })
            result = scope.classify(root)
            scope.require_fully_classified(result)
            tools = [obj for obj in result.in_scope(scope.NORM_VERIFY_SCOPE)
                     if obj.rel.startswith("CnLawTools/")]
            self.assertEqual({"CnLawTools.StaticBatch", "CnLawTools.Constitution"}, {obj.module for obj in tools})
            self.assertTrue(all(scope.coverage_group(obj) == "kernel-inventory" for obj in tools))
            self.assertIn("Tool.checked", generator.audited_names(generator.render(root)))
            self.assertTrue(scope.is_layer_module("CnLawTools.Constitution"))
            self.assertFalse(scope.is_layer_module("CnLawToolsExtras.Constitution"))
            self.assertIsNone(scope._classify_one("CnLawToolsExtras/Constitution.lean", False))

    def test_static_article_parser_is_audited_not_exempt(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = self.make_tree(tmp, {
                "CnLawNormVerify/ArticleLayersStatic.lean":
                    "namespace ParserTool\ntheorem checked : True := trivial\nend ParserTool\n",
            })
            result = scope.classify(root)
            scope.require_fully_classified(result)
            [tool] = [obj for obj in result.in_scope(scope.NORM_VERIFY_SCOPE)
                      if obj.rel == "CnLawNormVerify/ArticleLayersStatic.lean"]
            self.assertEqual(tool.module, "CnLawNormVerify.ArticleLayersStatic")
            self.assertEqual(scope.coverage_group(tool), "kernel-inventory")
            self.assertIn("ParserTool.checked", generator.audited_names(generator.render(root)))

    def test_stable_data_producer_and_artifact_share_the_pinned_tree(self) -> None:
        producer = "scripts/generation/StableDataExport.lean"
        artifact = scope.STABLE_DATA_EXPORTS[producer]
        files = {producer: "def main : IO UInt32 := pure 0\n",
                 artifact: "def checked : Nat := 1\n"}
        with tempfile.TemporaryDirectory() as tmp:
            root = self.make_tree(tmp, files)
            result = scope.classify(root)
            scope.require_fully_classified(result)
            self.assertEqual({producer}, {obj.rel for obj in result.in_scope("stable-data-export")})
            self.assertIn("EXEMPT stable-data-export: 1 object(s)", scope.render_scope_ledger(result))
            self.assertIn("verify.py", scope.SCOPES["stable-data-export"].obligation)
        for missing in (producer, artifact):
            with self.subTest(missing=missing), tempfile.TemporaryDirectory() as tmp:
                root = self.make_tree(tmp, {rel: value for rel, value in files.items() if rel != missing})
                # A working-tree file cannot cover a missing object in the committed tree.
                write(root, missing, files[missing])
                with self.assertRaisesRegex(RuntimeError, missing):
                    scope.require_fully_classified(scope.classify(root))

    def test_stable_data_producer_and_artifact_share_the_pinned_tree_presidency(self) -> None:
        producer = "scripts/generation/PresidentialStableDataExport.lean"
        artifact = scope.STABLE_DATA_EXPORTS[producer]
        files = {producer: "def main : IO UInt32 := pure 0\n",
                 artifact: "def checked : Nat := 1\n"}
        with tempfile.TemporaryDirectory() as tmp:
            root = self.make_tree(tmp, files)
            result = scope.classify(root)
            scope.require_fully_classified(result)
            self.assertEqual({producer}, {obj.rel for obj in result.in_scope("stable-data-export")})
            self.assertIn("EXEMPT stable-data-export: 1 object(s)", scope.render_scope_ledger(result))
            self.assertIn("verify.py", scope.SCOPES["stable-data-export"].obligation)
        for missing in (producer, artifact):
            with self.subTest(missing=missing), tempfile.TemporaryDirectory() as tmp:
                root = self.make_tree(tmp, {rel: value for rel, value in files.items() if rel != missing})
                # A working-tree file cannot cover a missing object in the committed tree.
                write(root, missing, files[missing])
                with self.assertRaisesRegex(RuntimeError, missing):
                    scope.require_fully_classified(scope.classify(root))

    def test_stable_data_producer_and_artifact_share_the_pinned_tree_administrative_divisions(self) -> None:
        producer = "scripts/generation/AdministrativeDivisionDataExport.lean"
        artifact = scope.STABLE_DATA_EXPORTS[producer]
        files = {producer: "def main : IO UInt32 := pure 0\n",
                 artifact: "def checked : Nat := 1\n"}
        with tempfile.TemporaryDirectory() as tmp:
            root = self.make_tree(tmp, files)
            result = scope.classify(root)
            scope.require_fully_classified(result)
            self.assertEqual({producer}, {obj.rel for obj in result.in_scope("stable-data-export")})
            self.assertIn("EXEMPT stable-data-export: 1 object(s)", scope.render_scope_ledger(result))
            self.assertIn("verify.py", scope.SCOPES["stable-data-export"].obligation)
        for missing in (producer, artifact):
            with self.subTest(missing=missing), tempfile.TemporaryDirectory() as tmp:
                root = self.make_tree(tmp, {rel: value for rel, value in files.items() if rel != missing})
                # A working-tree file cannot cover a missing object in the committed tree.
                write(root, missing, files[missing])
                with self.assertRaisesRegex(RuntimeError, missing):
                    scope.require_fully_classified(scope.classify(root))

    def test_real_tree_leaves_no_unclassified_lean_object(self) -> None:
        result = scope.classify(ROOT)
        self.assertEqual((), result.unclassified, scope.render_scope_ledger(result))
        scope.require_fully_classified(result)
        self.assertEqual(set(scope.STABLE_DATA_EXPORTS),
                         {obj.rel for obj in result.in_scope("stable-data-export")})
        tracked = set(scope.tracked_lean_files(ROOT, result.revision))
        manifest = scope.norm_verify_manifest_path(ROOT).relative_to(ROOT).as_posix()
        layer = {
            rel
            for rel in tracked
            if rel != manifest
            and any(rel == name + ".lean" or rel.startswith(name + "/")
                    for name in scope.AUDITED_LAYER_ROOTS)
        }
        bridges = {
            rel
            for rel in tracked
            if rel.startswith(scope.BRIDGE_PREFIX) and rel.endswith(scope.BRIDGE_SUFFIX)
        }
        self.assertLessEqual(
            layer | bridges,
            {obj.rel for obj in result.in_scope(scope.NORM_VERIFY_SCOPE)},
        )
        # _classify_one tests `advisory` before the core/national prefixes, so no advisory
        # object may escape the audited scope; that order matters more than a frozen total.
        self.assertEqual(
            {obj.rel for obj in result.objects if obj.advisory},
            {obj.rel for obj in result.in_scope(scope.NORM_VERIFY_SCOPE) if obj.advisory},
        )

    def test_advisory_pairing_and_bridges_all_belong_to_audited_scope(self) -> None:
        result = scope.classify(ROOT)
        modules = set(result.modules(scope.NORM_VERIFY_SCOPE))
        self.assertIn("CnLawNormVerify.Pairing", modules)
        self.assertIn("CnLaw.Generated.CivilCommercial.NormVerify", modules)
        self.assertTrue(all(obj.advisory for obj in result.in_scope(scope.NORM_VERIFY_SCOPE)
                            if obj.rel.startswith("CnLaw/Generated/")))

    def test_coverage_groups_split_layer_objects_by_audit_route(self) -> None:
        result = scope.classify(ROOT)
        groups = {
            obj.rel: scope.coverage_group(obj)
            for obj in result.in_scope(scope.NORM_VERIFY_SCOPE)
        }
        self.assertEqual("kernel-inventory", groups["CnLawNormVerify/Pairing.lean"])
        self.assertEqual("scanner-covered", groups["CnLawNormVerify/Comparison.lean"])
        self.assertEqual("scanner-covered", groups["CnLawNormVerify/Adapter.lean"])
        self.assertEqual("scanner-covered", groups["CnLaw/Generated/NormVerify.lean"])
        self.assertEqual(
            scope.SCANNER_COVERED_LAYER,
            {
                rel
                for rel, group in groups.items()
                if rel.startswith("CnLawNormVerify/") and group == "scanner-covered"
            },
        )
        scanner_covered = {rel for rel, group in groups.items() if group == "scanner-covered"}
        advisory_rels = {
            obj.rel for obj in result.in_scope(scope.NORM_VERIFY_SCOPE) if obj.advisory
        }
        self.assertEqual(scope.SCANNER_COVERED_LAYER | advisory_rels, scanner_covered)
        self.assertFalse(scope.SCANNER_COVERED_LAYER & advisory_rels)

    def test_stale_scanner_covered_entry_cannot_suppress_kernel_inventory(self) -> None:
        result = scope.classify(ROOT)
        scope.require_scanner_covered_paths(result)
        stale = scope.Classification(
            revision=result.revision,
            objects=tuple(
                obj for obj in result.objects if obj.rel != "CnLawNormVerify/Comparison.lean"
            ),
            unclassified=result.unclassified,
        )
        with self.assertRaisesRegex(RuntimeError, "CnLawNormVerify/Comparison.lean"):
            scope.require_scanner_covered_paths(stale)

    def test_advisory_marker_outside_generated_bridges_cannot_demote_a_module(self) -> None:
        result = scope.classify(ROOT)
        tampered = scope.Classification(
            revision=result.revision,
            objects=tuple(
                dataclasses.replace(obj, advisory=True)
                if obj.rel == "CnLawNormVerify/Pairing.lean"
                else obj
                for obj in result.objects
            ),
            unclassified=result.unclassified,
        )
        with self.assertRaisesRegex(RuntimeError, "CnLawNormVerify/Pairing.lean"):
            scope.require_scanner_covered_paths(tampered)

    def test_scanner_route_cannot_empty_the_kernel_inventory(self) -> None:
        result = scope.Classification(
            revision="x",
            objects=(
                scope.LeanObject(
                    rel="CnLawNormVerify/Adapter.lean",
                    scope=scope.NORM_VERIFY_SCOPE,
                    advisory=False,
                ),
                scope.LeanObject(
                    rel="CnLawNormVerify/Comparison.lean",
                    scope=scope.NORM_VERIFY_SCOPE,
                    advisory=False,
                ),
                scope.LeanObject(
                    rel="CnLaw/Generated/NormVerify.lean",
                    scope=scope.NORM_VERIFY_SCOPE,
                    advisory=True,
                ),
            ),
            unclassified=(),
        )
        with self.assertRaisesRegex(RuntimeError, "No kernel-inventoriable"):
            scope.require_scanner_covered_paths(result)

    def test_each_exception_records_its_route_and_uncovered_part(self) -> None:
        exception_groups = {exception.group for exception in scope.COVERAGE_EXCEPTIONS}
        self.assertLessEqual(scope.SCANNER_COVERED_LAYER, exception_groups)
        for exception in scope.COVERAGE_EXCEPTIONS:
            self.assertTrue(exception.group.strip())
            for field in (exception.reason, exception.alternative_check, exception.not_covered):
                self.assertTrue(field.strip())

    def test_registered_law_tests_do_not_hide_research_artifact_gaps(self) -> None:
        pilot = "tests/fixtures/norm-pilot/NormPilotCheck.lean"
        research = "docs/research/interpretation-impact/Pilot.lean"
        draft = "tests/fixtures/draft-schedule/Replay.lean"
        with tempfile.TemporaryDirectory() as tmp:
            result = scope.classify(self.make_tree(tmp, {
                pilot: "example : True := trivial\n",
                research: "example : True := trivial\n",
                draft: "example : True := trivial\n",
            }))
            self.assertIn(pilot, {obj.rel for obj in result.in_scope("lean-tests")})
            self.assertIn(research, {obj.rel for obj in result.in_scope("research-artifact")})
            self.assertIn(draft, {obj.rel for obj in result.in_scope("lean-tests")})
            self.assertIn("GAP  research-artifact:", scope.render_scope_ledger(result))

    def test_new_location_is_reported_by_path(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = self.make_tree(tmp, {"Plugins/Orphan.lean": "theorem o : True := trivial\n"})
            result = scope.classify(root)
            self.assertIn("Plugins/Orphan.lean", result.unclassified)
            with self.assertRaisesRegex(RuntimeError, "Plugins/Orphan.lean"):
                scope.require_fully_classified(result)

    def test_unclassified_object_does_not_displace_other_scopes(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = self.make_tree(tmp)
            result = scope.classify(root)
            self.assertEqual((), result.unclassified)
            self.assertEqual(
                {
                    "core": 2,
                    "core-manifest": 1,
                    "national": 2,
                    "national-manifest": 1,
                    "norm-verify": 2,
                    "norm-verify-manifest": 1,
                    "judgment-replay": 1,
                    "research-artifact": 1,
                    "lean-tests": 0,
                    "advisory-programs": 0,
                    "generator-source": 0,
                    "stable-data-export": 0,
                },
                result.counts(),
            )
            self.assertEqual(
                ["CnLawNormVerify", "CnLawNormVerify.C"], result.modules(scope.NORM_VERIFY_SCOPE)
            )

    def _registry_advisories(self, root: Path, revision: str) -> set[str]:
        # The classifier reads Git blobs. Run the independent first-line reader
        # against that same revision, even when a new leaf is staged locally.
        snapshot = verify_coverage.git_tree_snapshot(revision, root)
        with verify_coverage.isolated_commit_workspace(snapshot, root) as pinned:
            return {
                path.relative_to(pinned).as_posix()
                for path in (pinned / "CnLaw").rglob("*.lean")
                if sync_registry.is_advisory_norm_module(path)
            }

    def test_advisory_marker_read_agrees_with_registry_rule(self) -> None:
        result = scope.classify(ROOT)
        independent = {
            obj.rel for obj in result.in_scope(scope.NORM_VERIFY_SCOPE)
            if obj.advisory and obj.rel.startswith("CnLaw/")
        }
        self.assertTrue(independent)
        self.assertEqual(self._registry_advisories(ROOT, result.revision), independent)

    def test_registry_marker_comparison_ignores_local_leaf_changes(self) -> None:
        marker = "-- @norm-verify-advisory\n"
        first = "CnLaw/Generated/Criminal/S001/NormVerify.lean"
        added = "CnLaw/Generated/Criminal/S002/NormVerify.lean"
        later = "CnLaw/Generated/Criminal/S003/NormVerify.lean"
        with tempfile.TemporaryDirectory() as tmp:
            root = self.make_tree(tmp, {first: marker, later: "import CnLaw.A\n" + marker})
            pinned = scope.classify(root).revision
            write(root, first, "import CnLaw.A\n")
            write(root, added, marker)
            subprocess.run(["git", "add", "--", added], cwd=root, check=True)
            write(root, later, marker)
            self.assertEqual(self._registry_advisories(root, pinned), {first})
            self.assertEqual((root / later).read_text(encoding="utf-8"), marker)
            subprocess.run(["git", "add", "--", first, later], cwd=root, check=True)
            subprocess.run(["git", "commit", "-qm", "switch leaves"], cwd=root, check=True)
            self.assertEqual(self._registry_advisories(root, pinned), {first})
            self.assertEqual(self._registry_advisories(root, scope.classify(root).revision), {added, later})

    def test_ledger_requires_reason_and_alternative_check_per_scope(self) -> None:
        scope.require_ledger_justified()
        with self.assertRaisesRegex(RuntimeError, "records no reason"):
            with patch.dict(scope.SCOPES, {"core": scope.SCOPES["core"].__class__(
                name="core", coverage="x", manifest="CnLaw/AxiomAudit.lean",
                obligation="y", reason="", alternative_check="z",
            )}, clear=False):
                scope.require_ledger_justified()

    def test_declared_manifest_must_exist_in_the_pinned_tree(self) -> None:
        result = scope.classify(ROOT)
        scope.require_manifests_present(result)
        stale = scope.Classification(
            revision=result.revision,
            objects=tuple(obj for obj in result.objects if "AxiomAudit" not in obj.rel),
            unclassified=result.unclassified,
        )
        with self.assertRaisesRegex(RuntimeError, "CnLawNormVerify/AxiomAudit.lean"):
            scope.require_manifests_present(stale)

    def test_module_names_reject_unsupported_paths(self) -> None:
        result = scope.Classification(
            revision="x", objects=(scope.LeanObject(rel="CnLawNormVerify/bad-name.lean",
                                                   scope=scope.NORM_VERIFY_SCOPE, advisory=False),),
            unclassified=(),
        )
        with self.assertRaisesRegex(RuntimeError, "Unsupported Lean module path"):
            result.modules(scope.NORM_VERIFY_SCOPE)


class DependencyDirectionTests(unittest.TestCase, FakeTreeMixin):
    def test_advisory_exception_never_authorizes_tool_import(self) -> None:
        layer = {"CnLawNormVerify.Adapter", "CnLawTools.StaticBatch"}
        for advisory in (False, True):
            for dep in ("CnLawTools", "CnLawTools.StaticBatch", "CnLawTools.Unknown"):
                self.assertTrue(gate.forbidden_layer_import(dep, layer, advisory), (dep, advisory))
        self.assertFalse(gate.forbidden_layer_import("CnLawNormVerify.Adapter", layer, True))
        self.assertTrue(gate.forbidden_layer_import("CnLawNormVerify.Adapter", layer, False))
        self.assertFalse(gate.forbidden_layer_import("CnLawToolsExtras", layer, True))

    def test_real_advisory_header_importing_tools_fails(self) -> None:
        bridge = "CnLaw/Generated/Probe/NormVerify.lean"
        with tempfile.TemporaryDirectory() as tmp:
            root = self.make_tree(tmp, {
                bridge: f"{scope.ADVISORY_MARKER}\nimport CnLawTools.StaticBatch\n",
                "CnLawTools/StaticBatch.lean": "def checked := 1\n",
            })
            with self.assertRaisesRegex(RuntimeError, bridge):
                gate.require_dependency_direction(scope.classify(root), root)

    def test_core_module_importing_verification_layer_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = self.make_tree(tmp, {"CnLaw/Leak.lean": "import CnLawNormVerify.Adapter\n"})
            result = scope.classify(root)
            with self.assertRaisesRegex(RuntimeError, "CnLaw/Leak.lean"):
                gate.require_dependency_direction(result, root)

    def test_import_spelling_variants_cannot_bypass_the_direction_check(self) -> None:
        leaks = {
            "CnLaw/LeakSpace.lean": "import  CnLawNormVerify.Adapter\n",
            "CnLaw/LeakTab.lean": "import\tCnLawNormVerify.Adapter\n",
            "CnLaw/LeakAll.lean": "import all CnLawNormVerify.Adapter\n",
            "CnLaw/LeakQuoted.lean": "import «CnLawNormVerify».Adapter\n",
            "CnLaw/LeakComment.lean": "import/- a /- b -/ -/CnLawNormVerify.Adapter\n",
            "CnLaw/LeakLine.lean": "import -- explanation\n CnLawNormVerify.Adapter\n",
            "CnLawNational/LeakMeta.lean": "module\npublic meta import CnLawNormVerify.C\n",
            "CnLaw/LeakBridge.lean": "import CnLaw.Generated.Branch.NormVerify\n",
            "CnLaw/LeakTool.lean": "import «CnLawTools».StaticBatch\n",
            "CnLawNational/LeakTool.lean": "import CnLawTools.Constitution\n",
        }
        with tempfile.TemporaryDirectory() as tmp:
            root = self.make_tree(tmp, {
                **leaks,
                "CnLaw/Generated/Branch/NormVerify.lean": f"{scope.ADVISORY_MARKER}\n",
            })
            result = scope.classify(root)
            write(root, "CnLaw/LeakQuoted.lean", "-- working copy hides the import\n")
            with self.assertRaisesRegex(RuntimeError, "dependency direction") as raised:
                gate.require_dependency_direction(result, root)
            for rel in leaks:
                self.assertIn(rel, str(raised.exception))

    def test_import_lookalikes_and_uncommitted_edits_are_not_pinned_imports(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = self.make_tree(tmp, {
                "CnLaw/Safe.lean": (
                    "/-\nimport CnLawNormVerify.Adapter\n-/\n"
                    "import CnLawNormVerifyExtras\n"
                    'def note := "\nimport CnLawNormVerify.Adapter\n"\n'
                ),
            })
            result = scope.classify(root)
            write(root, "CnLaw/Safe.lean", "import CnLawNormVerify.Adapter\n")
            with contextlib.redirect_stdout(io.StringIO()):
                gate.require_dependency_direction(result, root)

    def test_advisory_bridge_importing_verification_layer_is_allowed(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            bridge = {
                "CnLaw/Generated/Bridge.lean": (
                    f"{scope.ADVISORY_MARKER}\nimport CnLawNormVerify.Adapter\n"
                )
            }
            root = self.make_tree(tmp, bridge)
            result = scope.classify(root)
            with contextlib.redirect_stdout(io.StringIO()):
                gate.require_dependency_direction(result, root)
            self.assertEqual("norm-verify", {obj.rel: obj.scope for obj in result.objects}["CnLaw/Generated/Bridge.lean"])


class DirtyTreeTests(unittest.TestCase, FakeTreeMixin):
    def test_ignored_library_source_blocks_certification(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = self.make_tree(tmp, {".gitignore": "Shadow.lean\n.lake/\n"})
            write(root, "CnLawNormVerify/Shadow.lean", "def shadow := 1\n")
            write(root, ".lake/Shadow.lean", "-- unrelated cache\n")
            write(root, "CnLawTools/Shadow.lean", "def shadow := 1\n")
            self.assertEqual(["ignored CnLawNormVerify/Shadow.lean", "ignored CnLawTools/Shadow.lean"],
                             gate.dirty_lean_sources(root))

    def test_uncommitted_lean_source_blocks_certification(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = self.make_tree(tmp)
            write(root, "CnLawNormVerify/C.lean", "theorem t2 : True := trivial\ntheorem extra : True := trivial\n")
            with self.assertRaisesRegex(RuntimeError, "CnLawNormVerify/C.lean"):
                gate.require_clean_lean_tree(root)

    def test_untracked_lean_source_blocks_certification(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = self.make_tree(tmp, {"CnLawNormVerify/New.lean": "theorem n : True := trivial\n"})
            write(root, "CnLawNormVerify/Untracked.lean", "theorem u : True := trivial\n")
            hits = gate.dirty_lean_sources(root)
            self.assertTrue(any("CnLawNormVerify/Untracked.lean" in hit for hit in hits))

    def test_rename_away_from_lean_reports_the_deleted_side(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = self.make_tree(tmp)
            subprocess.run(
                ["git", "mv", "CnLawNormVerify/C.lean", "CnLawNormVerify/C.txt"],
                cwd=root, check=True,
            )
            hits = gate.dirty_lean_sources(root)
            self.assertTrue(any("CnLawNormVerify/C.lean" in hit for hit in hits))

    def test_index_flags_cannot_hide_modified_sources(self) -> None:
        for flag in ("--assume-unchanged", "--skip-worktree"):
            with tempfile.TemporaryDirectory() as tmp:
                root = self.make_tree(tmp)
                write(
                    root,
                    "CnLawNormVerify/C.lean",
                    "theorem t2 : True := trivial\ntheorem extra : True := trivial\n",
                )
                subprocess.run(
                    ["git", "update-index", flag, "CnLawNormVerify/C.lean"], cwd=root, check=True
                )
                hits = gate.dirty_lean_sources(root)
                self.assertTrue(
                    any("CnLawNormVerify/C.lean" in hit for hit in hits), (flag, hits)
                )


class SourceScanHardeningTests(unittest.TestCase):
    def test_char_literal_does_not_swallow_following_code(self) -> None:
        source = "def quote : Char := '\"'\ntheorem hidden : False := sorry\n"
        cleaned = gate.strip_lean_comments_and_strings(source)
        self.assertIn("sorry", cleaned)
        self.assertEqual(["hidden"], sync_registry.scan_public_theorems_in_source(source))

    def test_escaped_char_literals_do_not_swallow_following_code(self) -> None:
        source = "def nl : Char := '\\n'\ndef tick : Char := '\\''\ntheorem after : True := by trivial\n"
        self.assertEqual(["after"], sync_registry.scan_public_theorems_in_source(source))

    def test_char_literal_adjacent_to_multiline_comment_keeps_theorem_location(self) -> None:
        cases = (
            (
                "def quote : Char := '\"'\n/- note\nmore -/ theorem foo : True := trivial\n",
                "foo",
                3,
                {3: 7},
            ),
            (
                "/- note\nmore -/ def quote : Char := '\"'\ntheorem bar : True := trivial\n",
                "bar",
                3,
                {2: 7},
            ),
        )
        for source, theorem, expected_line, expected_continued in cases:
            with self.subTest(theorem=theorem):
                lines: dict[str, int] = {}
                continued: dict[int, int | None] = {}
                self.assertEqual(
                    [theorem],
                    sync_registry.scan_public_theorems_in_source(
                        source, lines=lines, continued_lines=continued
                    ),
                )
                self.assertEqual({theorem: expected_line}, lines)
                self.assertEqual(expected_continued, continued)
                cleaned = gate.strip_lean_comments_and_strings(source)
                self.assertIn(f"theorem {theorem}", cleaned)

    def test_sorryax_constant_is_a_forbidden_token(self) -> None:
        self.assertTrue(gate.FORBIDDEN_PROOF_TOKENS.search("theorem t : False := sorryAx False"))
        self.assertTrue(gate.FORBIDDEN_PROOF_TOKENS.search("by sorry"))
        self.assertFalse(gate.FORBIDDEN_PROOF_TOKENS.search("theorem sorryAxHelper : True := trivial"))

    def test_purity_rejects_a_sorryax_proof(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write(root, "CnLawNormVerify/Bad.lean", "theorem bad : False := sorryAx False\n")
            with patch.object(gate, "ROOT", root):
                with self.assertRaisesRegex(RuntimeError, "sorryAx"):
                    gate.check_purity([root / "CnLawNormVerify" / "Bad.lean"])


class ImportBatchTests(unittest.TestCase):
    def test_each_root_main_module_gets_its_own_import_environment(self) -> None:
        sources = {
            "Layer.Census": "theorem census : True := trivial\n",
            "Layer.Extractor": "import Lean\ndef main : IO Unit := pure ()\n",
            "Layer.Origins": "import Lean\npartial def main (args : List String) : IO Unit := pure ()\n",
            "Layer.Docs": '/-! `def main` in a comment is not a declaration. -/\ndef note := "def main"\ntheorem docs : True := trivial\n',
        }
        self.assertEqual(
            [["Layer.Census", "Layer.Docs"], ["Layer.Extractor"], ["Layer.Origins"]],
            gate.import_batches(sorted(sources), sources),
        )

    def test_layer_inventory_merges_batches_and_requires_matching_audits(self) -> None:
        sources = {
            "Layer.Census": "theorem census : True := trivial\n",
            "Layer.Extractor": "def main : IO Unit := pure ()\n",
        }
        seen: list[list[str]] = []

        def fake_query(command: str, modules: list[str] | None = None) -> dict[str, object]:
            self.assertIsNotNone(modules)
            seen.append(list(modules or []))
            if modules == ["Layer.Census"]:
                return {
                    "theorems": [{"name": "census", "module": "Layer.Census"}],
                    "audited": ["census"],
                }
            return {"theorems": [], "audited": ["census"]}

        with patch.object(gate, "run_native_inventory_query", side_effect=fake_query):
            public, audited = gate.collect_layer_theorems(
                ["Layer.Census", "Layer.Extractor"], Path("manifest.lean"), sources
            )
        self.assertEqual([["Layer.Census"], ["Layer.Extractor"]], seen)
        self.assertEqual(["census"], public)
        self.assertEqual(["census"], audited)

    def test_layer_inventory_rejects_inconsistent_audit_declarations(self) -> None:
        sources = {
            "Layer.Census": "theorem census : True := trivial\n",
            "Layer.Extractor": "def main : IO Unit := pure ()\n",
        }
        with patch.object(gate, "run_native_inventory_query", side_effect=[
            {"theorems": [], "audited": ["census"]},
            {"theorems": [], "audited": ["other"]},
        ]):
            with self.assertRaisesRegex(RuntimeError, "inconsistent audit declarations"):
                gate.collect_layer_theorems(
                    ["Layer.Census", "Layer.Extractor"], Path("manifest.lean"), sources
                )


class GateMainWiringTests(unittest.TestCase):
    def test_compiled_scanner_coverage_rejects_a_shared_omission(self) -> None:
        result = scope.classify(ROOT)
        with patch.object(gate, "scan_public_theorems_in_source", return_value=[]), \
                patch.object(gate, "run_native_inventory_query", return_value=[
                    ["CnLawNormVerify.Adapter", "hidden"],
                ]):
            with self.assertRaisesRegex(RuntimeError, "Adapter.*missing.*hidden"):
                gate.scanner_covered_theorems(result)

    def test_report_mode_runs_the_ledger_end_to_end(self) -> None:
        with contextlib.redirect_stdout(io.StringIO()) as out:
            self.assertEqual(0, gate.main(["--report"]))
        self.assertIn("unclassified: 0", out.getvalue())

    def test_dirty_source_aborts_before_any_build(self) -> None:
        with patch.object(gate, "dirty_lean_sources", return_value=["CnLawNormVerify/Pairing.lean"]), \
                patch.object(gate, "run_cmd") as run:
            with self.assertRaisesRegex(RuntimeError, "CnLawNormVerify/Pairing.lean"):
                gate.main([])
            run.assert_not_called()


class CoverageDiffControlsTests(unittest.TestCase):
    """The four isolation controls, exercised on the name-level comparison."""

    def test_baseline_equal_sets_report_no_issue(self) -> None:
        names = sorted(EXPECTED_AUDITED)
        self.assertEqual([], gate.compare_audit_coverage(names, names))

    def test_control_deleting_a_build_target(self) -> None:
        public = sorted(EXPECTED_AUDITED - {
            "NormSemanticsPilot.pairingReason_candidates_iff",
            "NormSemanticsPilot.pairingReason_emptyRules_iff",
            "NormSemanticsPilot.pairingReason_same_label_different_rules",
        })
        audited = sorted(EXPECTED_AUDITED)
        issues = gate.compare_audit_coverage(public, audited)
        self.assertEqual(1, len(issues))
        self.assertIn("3 unexpected", issues[0])
        self.assertIn("NormSemanticsPilot.pairingReason_candidates_iff", issues[0])

    def test_control_omitting_one_audit_record(self) -> None:
        public = sorted(EXPECTED_AUDITED)
        audited = sorted(EXPECTED_AUDITED - {"NormSemanticsPilot.unavailableEdition_agreesWith"})
        issues = gate.compare_audit_coverage(public, audited)
        self.assertIn("1 missing: NormSemanticsPilot.unavailableEdition_agreesWith", issues[0])

    def test_control_substituting_same_count_wrong_objects(self) -> None:
        public = sorted(EXPECTED_AUDITED)
        audited = sorted((EXPECTED_AUDITED - {"NormSemanticsPilot.barRecovery_certified"})
                         | {"NormSemanticsPilot.privateHelper_unrelated"})
        self.assertEqual(len(public), len(audited))
        issues = gate.compare_audit_coverage(public, audited)
        joined = "\n".join(issues)
        self.assertIn("1 missing: NormSemanticsPilot.barRecovery_certified", joined)
        self.assertIn("1 unexpected: NormSemanticsPilot.privateHelper_unrelated", joined)

    def test_control_duplicating_a_record_cannot_cover_another(self) -> None:
        public = sorted(EXPECTED_AUDITED)
        audited = sorted(EXPECTED_AUDITED - {"NormSemanticsPilot.barRecovery_certified"}) + [
            "NormSemanticsPilot.baselineDefense_certified"
        ]
        issues = gate.compare_audit_coverage(public, audited)
        joined = "\n".join(issues)
        self.assertIn("1 missing: NormSemanticsPilot.barRecovery_certified", joined)
        self.assertIn("1 duplicate: NormSemanticsPilot.baselineDefense_certified", joined)

    def test_empty_public_set_is_rejected(self) -> None:
        with self.assertRaisesRegex(RuntimeError, "no public theorems"):
            gate.compare_audit_coverage([], ["X.t"])


class ManifestGenerationTests(unittest.TestCase, FakeTreeMixin):
    def test_generator_scans_public_modifier_from_pinned_source(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = self.make_tree(tmp, {
                "CnLawNormVerify/Adapter.lean": "#guard 1 == 1\npublic theorem hidden : True := trivial\n",
            })
            write(root, "CnLawNormVerify/Adapter.lean", "theorem localOnly : True := trivial\n")
            names = generator.audited_names(generator.render(root))
            self.assertIn("hidden", names)
            self.assertNotIn("localOnly", names)

    def test_manifest_on_disk_matches_the_generated_inventory(self) -> None:
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(0, generator.main(["--check"]))

    def test_manifest_records_are_exactly_the_issue_theorems(self) -> None:
        manifest = scope.norm_verify_manifest_path(ROOT).read_text(encoding="utf-8")
        self.assertEqual(EXPECTED_AUDITED, set(generator.audited_names(manifest)))
        self.assertEqual(len(EXPECTED_AUDITED), len(generator.audited_names(manifest)))

    def test_control_reusing_stale_version_evidence(self) -> None:
        current = scope.norm_verify_manifest_path(ROOT).read_text(encoding="utf-8")
        rendered = generator.render(ROOT)
        stale = "\n".join(
            line for line in current.splitlines()
            if line != "#print axioms NormSemanticsPilot.pairingReason_emptyRules_iff"
        )
        self.assertEqual(set(generator.audited_names(rendered)) - {
            "NormSemanticsPilot.pairingReason_emptyRules_iff"
        }, set(generator.audited_names(stale)))
        self.assertNotEqual(rendered, stale)
        drift = generator.describe_drift(rendered, stale)
        self.assertIn("records absent from the checked-out manifest", drift)
        self.assertIn("NormSemanticsPilot.pairingReason_emptyRules_iff", drift)

    def test_forged_comment_cannot_replace_an_active_record(self) -> None:
        current = scope.norm_verify_manifest_path(ROOT).read_text(encoding="utf-8")
        rendered = generator.render(ROOT)
        commented = current.replace(
            "#print axioms NormSemanticsPilot.barRecovery_certified",
            "-- #print axioms NormSemanticsPilot.barRecovery_certified",
        )
        self.assertEqual(set(generator.audited_names(rendered)) - {"NormSemanticsPilot.barRecovery_certified"},
                         set(generator.audited_names(commented)))
        self.assertIn(
            "NormSemanticsPilot.barRecovery_certified",
            generator.describe_drift(rendered, commented),
        )


KERNEL_RUN_ARTIFACTS = tuple(
    ROOT / ".lake" / "build" / "lib" / "lean" / rel
    for rel in (
        "CnLawNormVerify/Comparison.olean",
        "CnLawNormVerify/InterpretationImpact.olean",
        "CnLawNormVerify/Pairing.olean",
        "CnLaw/Generated/CivilCommercial/NormVerify.olean",
    )
)


@unittest.skipUnless(shutil.which("lake") or (Path.home() / ".elan/bin/lake").exists(), "Lean toolchain required")
class KernelEvidenceTests(unittest.TestCase):
    @unittest.skipUnless(
        all(path.is_file() for path in KERNEL_RUN_ARTIFACTS),
        "built norm-verify artifacts are absent; verify_all.py --stage norm-verify runs this "
        "kernel audit in the verify-national job after the national build",
    )
    def test_manifest_kernel_run_produces_one_record_per_theorem(self) -> None:
        subprocess.run(["python3", "scripts/build_norm_verify_audit.py", "--check"], cwd=ROOT, check=True)
        output = subprocess.run(
            gate.lean_cmd("lake env lean CnLawNormVerify/AxiomAudit.lean"),
            cwd=ROOT, capture_output=True, text=True, check=True,
        ).stdout
        self.assertNotIn("sorryAx", output)
        self.assertNotIn("error:", output)
        verify_axioms = sys.modules["verify"]
        with contextlib.redirect_stdout(io.StringIO()):
            verify_axioms.verify_axiom_output_allowlist(output, EXPECTED_AUDITED)


if __name__ == "__main__":
    unittest.main()
