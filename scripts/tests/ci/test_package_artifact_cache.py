"""Real pinned local Git package tests; no Lean or network needed."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from verification import package_artifact_cache as cache, partition_trial as trial


def git(folder, *args):
    return subprocess.check_output(["git", "-C", str(folder), "-c", "user.name=Fixture",
                                   "-c", "user.email=fixture@example.com", *args],
                                   stderr=subprocess.DEVNULL).decode().strip()


class PackageArtifactCacheTest(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name) / "producer"
        self.dest = Path(self.temp.name) / "consumer"
        self.p = self.root / ".lake/packages/demo"
        self.q = self.dest / ".lake/packages/demo"
        self.p.mkdir(parents=True)
        git(self.p, "init", "--quiet")
        git(self.p, "config", "core.autocrlf", "false")
        (self.p / ".gitignore").write_text(".lake/\n", encoding="utf-8")
        (self.p / "Demo").mkdir()
        for module in ("Known", "Other"):
            (self.p / "Demo" / (module + ".lean")).write_bytes(b"def a := 1\n")
        git(self.p, "add", ".")
        git(self.p, "commit", "--quiet", "-m", "Pinned fixture")
        self.rev = git(self.p, "rev-parse", "HEAD")
        self.q.parent.mkdir(parents=True)
        subprocess.run(["git", "-c", "core.autocrlf=false", "clone", "--quiet", str(self.p), str(self.q)], check=True)
        for r in (self.root, self.dest):
            (r / "lean-toolchain").write_text("lean/test\n", encoding="utf-8")
            (r / "lake-manifest.json").write_text(json.dumps({
                "packagesDir": ".lake/packages", "packages": [
                    {"name": "demo", "type": "git", "rev": self.rev, "subDir": None}] }),
                encoding="utf-8")
        self.prepared = "lib/lean/Demo/Known.olean"
        for path, content in ((self.prepared, b"artifact"), (self.prepared + ".hash", b"hash"),
                              ("lib/lean/Demo/Known.trace", b"trace"),
                              ("lib/lean/Demo/Other.olean", b"unrelated"),
                              ("lib/lean/Demo/Known.unknown", b"secret"),
                              ("bin/Demo", b"binary")):
            self.output(self.p, path).parent.mkdir(parents=True, exist_ok=True)
            self.output(self.p, path).write_bytes(content)

    @staticmethod
    def output(package, path):
        return package / ".lake/build" / path

    def test_exact_module_private_copy_and_no_overwrite(self):
        self.assertEqual(cache.copy_package_artifacts(self.root, self.dest, {"Demo/Known"}), 3)
        copied = self.output(self.q, self.prepared)
        self.assertEqual(copied.read_bytes(), b"artifact")
        self.assertFalse(self.output(self.q, "lib/lean/Demo/Other.olean").exists())
        self.assertFalse(self.output(self.q, "lib/lean/Demo/Known.unknown").exists())
        self.assertFalse(self.output(self.q, "bin/Demo").exists())
        copied.write_bytes(b"private worker write")
        self.assertEqual(self.output(self.p, self.prepared).read_bytes(), b"artifact")
        self.assertEqual(cache.copy_package_artifacts(self.root, self.dest, {"Demo/Known"}), 0)
        self.assertEqual(copied.read_bytes(), b"private worker write")

    def test_reject_dirty_lock_wrong_commit_and_assume_unchanged(self):
        lock = self.dest / "lean-toolchain"
        lock.write_text("wrong\n", encoding="utf-8")
        self.assertEqual(cache.copy_package_artifacts(self.root, self.dest, {"Demo/Known"}), 0)
        shutil.copy2(self.root / lock.name, lock)
        source = self.q / "Demo/Known.lean"
        source.write_text("wrong\n", encoding="utf-8")
        self.assertEqual(cache.copy_package_artifacts(self.root, self.dest, {"Demo/Known"}), 0)
        git(self.q, "reset", "--hard", self.rev)
        git(self.q, "update-index", "--assume-unchanged", "Demo/Known.lean")
        source.write_text("hidden wrong\n", encoding="utf-8")
        self.assertEqual(cache.copy_package_artifacts(self.root, self.dest, {"Demo/Known"}), 0)
        git(self.q, "update-index", "--no-assume-unchanged", "Demo/Known.lean")
        git(self.q, "add", ".")
        git(self.q, "commit", "-m", "Different HEAD")
        self.assertEqual(cache.copy_package_artifacts(self.root, self.dest, {"Demo/Known"}), 0)

    def test_existing_single_output_cannot_receive_old_trace(self):
        existing = self.output(self.q, self.prepared)
        existing.parent.mkdir(parents=True, exist_ok=True)
        existing.write_bytes(b"local unknown")
        self.assertEqual(cache.copy_package_artifacts(self.root, self.dest, {"Demo/Known"}), 0)
        self.assertEqual(existing.read_bytes(), b"local unknown")
        self.assertFalse(self.output(self.q, "lib/lean/Demo/Known.trace").exists())

    def test_snapshot_rejects_corrupt_and_nonmodule_paths(self):
        snapshot = self.root / cache.SNAPSHOT
        self.assertEqual(cache.save_snapshot(self.root, snapshot, {"Demo/Known"}), 3)
        target = self.dest / cache.SNAPSHOT
        shutil.copytree(snapshot, target)
        (target / "objects/demo" / self.prepared).write_bytes(b"corrupt")
        receipt = target / "receipt.json"
        rows = json.loads(receipt.read_text(encoding="utf-8"))
        rows["files"].append({"package": "demo", "module": "../Escape",
                              "artifact": "../../evil", "sha256": "a" * 64})
        receipt.write_text(json.dumps(rows), encoding="utf-8")
        self.assertEqual(cache.restore_snapshot(self.dest, target), 0)
        self.assertFalse(self.output(self.q, self.prepared).exists())
        self.assertFalse(self.output(self.q, "lib/lean/Demo/Known.trace").exists())
        self.assertFalse((self.q / "evil").exists())
        self.assertFalse((target / "objects/demo/.git").exists())
        shutil.copy2(snapshot / "objects/demo" / self.prepared,
                     target / "objects/demo" / self.prepared)
        self.assertEqual(cache.restore_snapshot(self.dest, target), 3)
        self.assertEqual(self.output(self.q, self.prepared).read_bytes(), b"artifact")


    def test_partition_packet_consumes_locked_package_and_project_bundles(self):
        # Literal fixture artifacts test transport only. No claim of a Lean
        # proof; the actual stock command is asserted below, never bypassed.
        graph = {"CnLaw.Common": [], "CnLaw.Left": ["CnLaw.Common"],
                 "CnLaw.Right": ["CnLaw.Common"], "CnLaw": ["CnLaw.Left", "CnLaw.Right"],
                 "Main": ["CnLaw"], "CnLawNormVerify.Discovery": []}
        for r in (self.root, self.dest):
            # Even this transport fixture must satisfy the production plan
            # validator's real source-based registration and discovery scope.
            (r / "scripts").mkdir()
            (r / "scripts/norm_verify_registrations.json").write_text(
                json.dumps({"sources": [], "groups": []}), encoding="utf-8")
            for m in graph:
                source = r / trial.source_path_for_module(m)
                source.parent.mkdir(parents=True, exist_ok=True)
                source.write_text("-- fixture source\n", encoding="utf-8")
        targets = sorted(graph)
        plan = dict(targets=targets, graph=graph, external=["Demo.Known"],
                    groups={"common": ["CnLaw.Common"], "left": ["CnLaw.Left"],
                            "right": ["CnLaw.Right", "CnLawNormVerify.Discovery"],
                            "aggregate": ["CnLaw", "Main"]})
        snapshot = self.root / cache.SNAPSHOT
        self.assertEqual(cache.save_snapshot(self.root, snapshot, {"Demo/Known"}), 3)
        for suffix in (".olean", ".olean.hash", ".trace"):
            q = self.root / ".lake/build/lib/lean/CnLaw" / ("Common" + suffix)
            q.parent.mkdir(parents=True, exist_ok=True)
            q.write_bytes(("project" + suffix).encode())
        with patch.object(trial, "ROOT", self.root):
            files = trial.project_rows(["CnLaw.Common"])
        files.update({"packages/" + q.relative_to(snapshot).as_posix(): q
                      for q in snapshot.rglob("*") if q.is_file()})
        ident = dict(repo="fixture", run="1", attempt="1", commit="source",
                     tree="fixture-tree", runtime={"lean": "fixture"}, abi={"os": "fixture"})
        archive = self.root / "packet.zip"
        with patch.dict(trial.os.environ, {"ImageOS": "fixture", "ImageVersion": "one"}):
            trial.packet(archive, ident, "common", plan, files)
            omitted = self.root / "missing-discovery.zip"
            missing = dict(plan, targets=[m for m in targets if m != "CnLawNormVerify.Discovery"])
            trial.packet(omitted, ident, "common", missing, files)
        stage = self.dest / ".lake/stage"
        with patch.object(trial, "ROOT", self.dest), patch.object(trial.verify, "ROOT", self.dest), \
             patch.dict(trial.os.environ, {"ImageOS": "fixture", "ImageVersion": "two"}):
            # The wrong-source negative must reject before extraction.
            with self.assertRaisesRegex(ValueError, "cross-run/source/runtime receipt"):
                trial.read_packet(archive, dict(ident, tree="wrong"), "common", stage / "wrong")
            self.assertFalse((stage / "wrong").exists())
            # Enforce the actual registered support as part of the exact plan.
            # No extraction is permitted for an omitted original target.
            with self.assertRaisesRegex(ValueError, "original core target inventory changed"):
                trial.read_packet(omitted, ident, "common", stage / "missing")
            self.assertFalse((stage / "missing").exists())
            rec = trial.read_packet(archive, ident, "common", stage)
            # Removing a locked module trace, consistently from both packet
            # inventories, may not be treated as a usable partial module.
            import copy
            broken = copy.deepcopy(rec)
            receipt = stage / "packages/receipt.json"
            original = receipt.read_bytes()
            rows = json.loads(original)
            row = next(x for x in rows["files"] if x["artifact"].endswith(".trace"))
            rows["files"].remove(row)
            broken["files"].pop("packages/objects/" + row["package"] + "/" + row["artifact"])
            receipt.write_text(json.dumps(rows), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "incomplete package module bundle"):
                trial.install_packages(stage, broken)
            self.assertFalse(self.output(self.q, self.prepared).exists())
            receipt.write_bytes(original)
            trial.install_packages(stage, rec)
            trial.install_projects(stage, rec)
            self.assertEqual(self.output(self.q, self.prepared).read_bytes(), b"artifact")
            self.assertFalse(self.output(self.q, "bin/Demo").exists())
            self.assertEqual({name: trial.digest(path) for name, path in
                              trial.project_rows(["CnLaw.Common"]).items()},
                             {name: row["sha"] for name, row in rec["files"].items()
                              if name.startswith("project/")})
            # Only this test double stands in for the unavailable Lean.
            # Both an ordinary success and a real failure code stay mandatory.
            argv = ["lake", "--no-build", "--no-cache", "build",
                    "+Demo.Known:olean", "+CnLaw.Common:olean"]
            with patch.object(trial, "run", return_value=0) as run:
                trial.build(["Demo.Known", "CnLaw.Common"], stock=True)
                run.assert_called_once_with(argv, label="build-stock", threads=1)
            with patch.object(trial, "run", return_value=1):
                with self.assertRaisesRegex(RuntimeError, "final stock Lake validation failed"):
                    trial.build(["Demo.Known", "CnLaw.Common"], stock=True)
