"""Offline regressions for PR #2043 preflight and public-artifact consistency."""
from __future__ import annotations

import ast
from contextlib import redirect_stderr
from copy import deepcopy
import io
import json
import os
from pathlib import Path
import sys
import tempfile
import textwrap
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_review_followup as fixtures
import review_followup as followup


class PreflightDependencyTests(fixtures.ReplayFixture):
    def test_synchronizer_and_each_local_dependency_drift_reject_both_sides(self):
        names = ("scripts/sync_registry.py", "scripts/law_departments.py", "scripts/practice_portal.py",
                 "scripts/topic_base.py", "scripts/semantic_coverage.py")
        for index, name in enumerate(names):
            original = (self.repo / name).read_text(encoding="utf-8")
            self.write(name, original + "\n# Changed endpoint dependency\n")
            changed = self.commit([name])
            for side, endpoints in enumerate(((self.base, changed), (changed, self.base), (changed, changed))):
                with self.subTest(path=name, side=side), patch.object(followup, "prepare_endpoint") as prepare:
                    planned = followup.plan(self.repo, *endpoints)
                    self.assertEqual((planned["status"], planned["reason"]), ("incomplete", "incompatible_protocol"))
                    report, _ = self.replay(*endpoints, name=f"dependency-{index}-{side}")
                    self.assertEqual(report["reason"], "incompatible_protocol")
                    prepare.assert_not_called()
                    self.assertFalse(self.calls)
            self.write(name, original)
            self.commit([name])

    def test_missing_dependency_rejects_before_any_endpoint_execution(self):
        for dependency, name in enumerate(("scripts/topic_base.py", "scripts/practice_portal.py")):
            original = (self.repo / name).read_text(encoding="utf-8")
            (self.repo / name).unlink()
            changed = self.commit([name])
            for index, endpoints in enumerate(((self.base, changed), (changed, self.base))):
                with self.subTest(path=name, side=index), patch.object(followup, "prepare_endpoint") as prepare:
                    report, _ = self.replay(*endpoints, name=f"missing-dependency-{dependency}-{index}")
                    # A missing Git blob fails the preflight read, before the
                    # digest comparison; it must still reject both endpoints.
                    self.assertEqual((report["status"], report["reason"]), ("incomplete", "git_failed"))
                    prepare.assert_not_called()
                    self.assertFalse(self.calls)
            self.write(name, original)
            self.commit([name])


class ProtocolInventoryTests(unittest.TestCase):
    def test_synchronizer_local_import_closure_is_pinned_without_importing_it(self):
        pending, seen = ["scripts/sync_registry.py"], set()
        while pending:
            name = pending.pop()
            if name in seen:
                continue
            seen.add(name)
            source = (fixtures.SCRIPTS.parent / name).read_text(encoding="utf-8")
            for node in ast.walk(ast.parse(source)):
                modules = ([node.module] if isinstance(node, ast.ImportFrom) and node.module else
                           [alias.name for alias in node.names] if isinstance(node, ast.Import) else [])
                for module in modules:
                    path = "scripts/" + module.replace(".", "/") + ".py"
                    if (fixtures.SCRIPTS.parent / path).is_file():
                        pending.append(path)
        self.assertIn("scripts/semantic_coverage.py", seen)
        self.assertIn("scripts/practice_portal.py", seen)
        self.assertLessEqual(seen, set(followup.PROTOCOL_FILES))


class RecomputeIntegrityTests(unittest.TestCase):
    """Produce valid public inputs; corruption tests reseal file checksums."""

    REQUIRED = {
        "before.json", "after.json", "distribution-inputs.json", "comparison.json",
        "bundle/manifest.json", "bundle/questions.jsonl", "report.json",
        "anonymous-hints.json", "summary.md", "cost.json",
    }

    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.home = Path(temporary.name)
        self.root = self.home / "public"
        self.root.mkdir()
        current = fixtures.data(fixtures.question(), fixtures.question("control", roots=("Example.control",)))
        self.all_packets = list(fixtures.exchange.packets(current))
        states = {rid: dict(status="open", claimed=False, available=True) for rid in ("main", "control")}
        graph = {"Example.main": fixtures.declaration("Example.helper"),
                 "Example.helper": fixtures.declaration(value="b"), "Example.control": fixtures.declaration()}
        before = fixtures.snapshot(current, "a" * 40, graph)
        graph["Example.helper"]["value"] = "c" * 64
        after = fixtures.snapshot(current, "b" * 40, graph)
        sides = [dict(snapshot=snap, states=deepcopy(states), packets=deepcopy(self.all_packets))
                 for snap in (before, after)]
        self.public = followup.public_result(*sides)
        for name, snap in zip(("before", "after"), self.public["pair"]):
            followup.write_json(self.root / (name + ".json"), dict(format=followup.PUBLIC_SNAPSHOT,
                purpose="comparison_only", evidence=json.loads(fixtures.impact.encode(snap)),
                withheld=self.public["projections"][name]))
        followup.review_queue.write_bundle(self.root / "bundle", self.public["manifest"], self.public["packets"])
        for name, key in (("comparison", "comparison"), ("distribution-inputs", "context"),
                          ("anonymous-hints", "anonymous_hints")):
            followup.write_json(self.root / (name + ".json"), self.public[key])
        self.report = {key: self.public[key] for key in
                       ("per_question", "coverage", "counts", "anonymous_hints", "removed")}
        self.report.update(format=followup.FORMAT, purpose="human_follow_up", status="completed", reason="compared",
                           before="a" * 40, after="b" * 40, states=deepcopy(self.public["context"]["states"]),
                           compare=self.public["comparison"], packet_count=1)
        # Independently spell the existing v2 commitment, not the new helper.
        self.report["evidence_sha256"] = self.commitment(self.public["context"])
        followup.write_json(self.root / "report.json", self.report)
        followup.write_json(self.root / "cost.json", dict(wall_seconds=1.5, lean_builds=2))
        (self.root / "summary.md").write_text(followup.summary(self.report), encoding="utf-8", newline="\n")
        followup.write_json(self.root / "checksums.json", {
            name: followup.digest((self.root / name).read_bytes()) for name in sorted(self.REQUIRED)})
        self.original = {name: (self.root / name).read_bytes() for name in self.REQUIRED | {"checksums.json"}}

    def commitment(self, context):
        return followup.identity(dict(snapshots=self.public["pair"], manifest=self.public["manifest"],
            packets=self.public["packets"], per_question=self.report["per_question"],
            projections=self.public["projections"], context=context))

    def reset_files(self):
        for name, contents in self.original.items():
            (self.root / name).write_bytes(contents)

    def replace(self, name, contents, *, rehash=True):
        value = contents if isinstance(contents, bytes) else (followup.canonical(contents) + "\n").encode("utf-8")
        (self.root / name).write_bytes(value)
        if rehash and name != "checksums.json":
            sums = json.loads((self.root / "checksums.json").read_bytes())
            sums[name] = followup.digest(value)
            self.replace("checksums.json", sums)

    def assert_rejected(self, code):
        with self.assertRaisesRegex(followup.ReplayError, code):
            followup.recompute(self.root)

    def test_valid_artifact_and_cost_appendix_do_not_require_execution(self):
        with patch.object(followup, "execution_supported", return_value=False), \
                patch.object(followup.subprocess, "Popen") as popen:
            self.assertEqual(followup.recompute(self.root), self.report["compare"])
            self.replace("toolchain-setup-cost.json", dict(elapsed_seconds=3, exit_code=0, cache_hit=True))
            self.assertEqual(followup.recompute(self.root), self.report["compare"])
            self.assertEqual(json.loads((self.root / "report.json").read_bytes())["evidence_sha256"],
                             self.report["evidence_sha256"])
            popen.assert_not_called()

    def test_checksum_manifest_requires_every_public_file_and_digest(self):
        sums = json.loads(self.original["checksums.json"])
        for missing in sorted(self.REQUIRED):
            with self.subTest(missing=missing):
                self.replace("checksums.json", {k: v for k, v in sums.items() if k != missing})
                self.assert_rejected("invalid_checksum_manifest")
        for malformed in ({}, [], None, {**sums, "cost.json": True}, {**sums, "cost.json": "a" * 63}):
            with self.subTest(manifest_type=type(malformed).__name__):
                self.replace("checksums.json", malformed)
                self.assert_rejected("invalid_checksum_manifest")

    def test_all_required_files_are_hashed_before_use(self):
        for name in sorted(self.REQUIRED):
            with self.subTest(path=name):
                self.reset_files()
                self.replace(name, self.original[name] + b"\n", rehash=False)
                self.assert_rejected("artifact_checksum_mismatch")

    def test_present_setup_appendix_must_be_in_checksum_manifest(self):
        self.replace("toolchain-setup-cost.json", {}, rehash=False)
        self.assert_rejected("invalid_checksum_manifest")

    def test_evidence_sha256_is_required_and_recomputed_after_file_rehash(self):
        for replacement in (None, "0" * 64):
            with self.subTest(digest=replacement):
                report = deepcopy(self.report)
                if replacement is None:
                    del report["evidence_sha256"]
                else:
                    report["evidence_sha256"] = replacement
                self.replace("report.json", report)
                self.assert_rejected("evidence_sha256_mismatch")

    def test_duplicate_keys_in_every_json_and_each_packet_line_are_rejected(self):
        paths = sorted(name for name in self.REQUIRED if name.endswith((".json", ".jsonl")))
        for name in ["checksums.json", *paths, "toolchain-setup-cost.json"]:
            with self.subTest(path=name):
                self.reset_files()
                raw = self.original.get(name, b'{"elapsed_seconds":3}\n')
                # Identical duplicate values were previously invisible to equality checks.
                value = json.loads(raw)
                key = next(iter(value), "empty_fixture")
                if not value:
                    raw = b'{"empty_fixture":null}\n'
                duplicate = (json.dumps(key) + ":" + followup.canonical(value.get(key)) + ",").encode("utf-8")
                self.replace(name, b"{" + duplicate + raw[1:])
                self.assert_rejected("invalid_artifact_json")

    def test_nested_duplicate_fields_and_nonfinite_cost_are_rejected(self):
        for raw in (b'{"measurement":{"seconds":1,"seconds":1}}\n', b'{"seconds":NaN}\n'):
            self.replace("cost.json", raw)
            self.assert_rejected("invalid_artifact_json")

    def test_second_jsonl_line_also_rejects_duplicate_keys(self):
        line = self.original["bundle/questions.jsonl"]
        self.replace("bundle/questions.jsonl", line + b'{"id":"main",' + line[1:])
        self.assert_rejected("invalid_artifact_json")

    def test_symlink_parents_inside_and_outside_artifact_are_rejected(self):
        for target in (self.home / "external-bundle", self.root / "internal-bundle"):
            bundle = self.root / "bundle"
            bundle.rename(target)
            try:
                try:
                    bundle.symlink_to(target, target_is_directory=True)
                except (OSError, NotImplementedError):
                    self.skipTest("host does not permit directory symlink fixtures")
                self.assert_rejected("invalid_checksum_path")
            finally:
                if bundle.is_symlink():
                    bundle.unlink()
                target.rename(bundle)

    def test_checksum_manifest_symlink_itself_is_rejected(self):
        path = self.root / "checksums.json"
        target = self.home / "checksums.json"
        path.rename(target)
        try:
            path.symlink_to(target)
        except (OSError, NotImplementedError):
            self.skipTest("host does not permit file symlink fixtures")
        self.assert_rejected("invalid_checksum_path")

    def test_report_and_summary_must_match_recomputed_public_result(self):
        for field, value in (("before", "c" * 40), ("status", "skipped"), ("packet_count", True), ("states", {})):
            with self.subTest(field=field):
                self.reset_files()
                self.replace("report.json", {**self.report, field: value})
                self.assert_rejected("recomputed_evidence_mismatch")
        self.reset_files()
        self.replace("summary.md", b"# Different public conclusion\n")
        self.assert_rejected("recomputed_evidence_mismatch")

    def test_unaffected_extra_packet_cannot_be_silently_discarded_even_if_resealed(self):
        context = deepcopy(self.public["context"])
        context["packets"].append(next(p for p in self.all_packets if p["id"] == "control"))
        self.replace("distribution-inputs.json", context)
        self.replace("report.json", {**self.report, "evidence_sha256": self.commitment(context)})
        self.assert_rejected("invalid_distribution_packet")

    def test_packet_state_must_match_context_even_when_material_key_is_unchanged(self):
        context = deepcopy(self.public["context"])
        context["states"]["after"]["main"]["status"] = "reopened"
        # Both statuses are available and outside the evidence material key.
        self.replace("distribution-inputs.json", context)
        self.assert_rejected("distribution_state_mismatch")

    def test_malformed_missing_duplicate_private_and_stale_distribution_packets(self):
        original = self.public["context"]
        cases = []
        for packets in (None, [], [*original["packets"], *original["packets"]], [dict(id="main")]):
            cases.append({**deepcopy(original), "packets": packets})
        for field, value in (("key", "0" * 24), ("summary", "different material"),
                              ("claimed", 1), ("reviewer", "PRIVATE_SENTINEL")):
            context = deepcopy(original)
            context["packets"][0][field] = value
            cases.append(context)
        for index, context in enumerate(cases):
            with self.subTest(context=index):
                self.replace("distribution-inputs.json", context)
                with self.assertRaises(followup.ReplayError):
                    followup.recompute(self.root)
        with redirect_stderr(io.StringIO()) as errors:
            self.assertEqual(followup.main(["recompute", str(self.root)]), 2)
        self.assertNotIn("PRIVATE_SENTINEL", errors.getvalue())

    def test_state_inventory_and_available_semantics_are_checked(self):
        for mutation in ("missing", "extra", "available", "claimed", "status"):
            context = deepcopy(self.public["context"])
            states = context["states"]["before"]
            if mutation == "missing":
                del states["control"]
            elif mutation == "extra":
                states["unknown"] = deepcopy(states["main"])
            else:
                states["main"][mutation] = {"available": False, "claimed": 0, "status": ["open"]}[mutation]
            self.replace("distribution-inputs.json", context)
            with self.subTest(mutation=mutation), self.assertRaises(followup.ReplayError):
                followup.recompute(self.root)

    def test_anonymous_projection_must_describe_actual_masked_changes(self):
        doc = json.loads(self.original["after.json"])
        doc["withheld"] = {"main": dict(changes=[0], original_material_sha256="d" * 64)}
        self.replace("after.json", doc)
        self.assert_rejected("invalid_public_projection")


class WorkflowCacheTests(unittest.TestCase):
    def test_restore_is_exact_read_only_and_install_remains_on_misses(self):
        workflow = (fixtures.SCRIPTS.parent / ".github/workflows/review-evidence-followup.yml").read_text(encoding="utf-8")
        step = workflow.split("      - name: Restore the compatible pinned Lean toolchain\n", 1)[1].split("      - name:", 1)[0]
        self.assertIn("uses: actions/cache/restore@v5", step)
        self.assertIn("key: elan-${{ runner.os }}-${{ hashFiles('lean-toolchain') }}", step)
        self.assertIn("path: ~/.elan", step)
        self.assertIn("toolchain_cache_compatible == 'true'", step)
        self.assertIn("needs_lean == 'true'", step)
        self.assertIn("duplicate == 'false'", step)
        self.assertNotIn("restore-keys:", workflow)
        self.assertNotIn("uses: actions/cache/save", workflow)
        self.assertNotIn("uses: actions/cache@", workflow)
        install = workflow.split("      - name: Install the matching pinned Lean toolchain\n", 1)[1].split("      - name:", 1)[0]
        self.assertNotIn("cache-hit !=", install)
        self.assertIn('toolchain install "$toolchain"', install)

    def test_cache_eligibility_uses_both_preflight_pins_and_requires_ready_plan(self):
        workflow = (fixtures.SCRIPTS.parent / ".github/workflows/review-evidence-followup.yml").read_text(encoding="utf-8")
        step = workflow.split("      - name: Preflight both endpoints", 1)[1].split("      - name:", 1)[0]
        source = textwrap.dedent(step.split("python3 - <<'PY'\n", 1)[1].split("          PY", 1)[0])
        pin = (fixtures.SCRIPTS.parent / "lean-toolchain").read_text(encoding="utf-8").strip()
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            previous = Path.cwd()
            try:
                os.chdir(root)
                (root / "lean-toolchain").write_text(pin + "\n", encoding="utf-8")
                for status, old, new, expected in (
                    ("ready", pin, pin, "true"), ("ready", "leanprover/lean4:v4.35.0", pin, "false"),
                    ("ready", pin, "leanprover/lean4:v4.35.0", "false"), ("incomplete", pin, pin, "false")):
                    plan = dict(artifact_key="a" * 32, status=status, needs_lean=True,
                                preflight={"before": {"toolchain": old}, "after": {"toolchain": new}})
                    (root / "review-followup-plan.json").write_text(json.dumps(plan), encoding="utf-8")
                    (root / "output").write_text("", encoding="utf-8")
                    with patch.dict(os.environ, RUNNER_TEMP=str(root), GITHUB_OUTPUT=str(root / "output")):
                        exec(compile(source, "workflow-plan-metadata", "exec"), {})
                    self.assertIn("toolchain_cache_compatible=" + expected + "\n", (root / "output").read_text())
            finally:
                os.chdir(previous)


if __name__ == "__main__":
    unittest.main()
