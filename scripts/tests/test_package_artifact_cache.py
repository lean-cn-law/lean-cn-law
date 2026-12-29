"""Real pinned local Git package tests; no Lean or network needed."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verification import package_artifact_cache as cache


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
