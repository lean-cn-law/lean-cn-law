"""Build an immutable Git snapshot, applying indexed term imports only in its private checkout."""

from __future__ import annotations

import argparse
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from check_term_import_cycles import apply_term_imports, check_worktree


_SHA = re.compile(r"[0-9a-f]{40}")


def git(root: Path, *args: str) -> str:
    return subprocess.check_output(["git", *args], cwd=root, text=True, encoding="utf-8").strip()


def build(root: Path, index: Path, index_commit: str, source_commit: str,
          targets: list[str]) -> None:
    if not _SHA.fullmatch(index_commit) or not _SHA.fullmatch(source_commit):
        raise ValueError("Pass exact 40-character commits for the source and the locked index")
    if subprocess.run(["git", "merge-base", "--is-ancestor", index_commit, source_commit],
                      cwd=root).returncode:
        raise ValueError("The locked index must come from an ancestor of the source snapshot")
    with tempfile.TemporaryDirectory(prefix="cnlaw-term-snapshot-") as temp:
        snapshot = Path(temp).resolve() / "checkout"
        subprocess.run(["git", "-c", "core.hooksPath=/dev/null", "clone",
                        "--shared", "--no-checkout", "--quiet", str(root), str(snapshot)],
                       check=True)
        subprocess.run(["git", "-c", "core.hooksPath=/dev/null", "checkout",
                        "--detach", "--quiet", source_commit], cwd=snapshot, check=True)
        if git(snapshot, "rev-parse", "HEAD") != source_commit:
            raise ValueError("The staged source does not match the selected snapshot")
        paths = git(snapshot, "ls-files", "-z", "--", "CnLaw").split("\0")
        files = {name for name in paths if name.endswith(".lean")}
        if not files:
            raise ValueError("The selected snapshot has no CnLaw modules")
        additions = check_worktree(snapshot, files, index, index_commit)
        apply_term_imports(snapshot, additions)
        print(f"Checking commit {source_commit} with {sum(map(len, additions.values()))} "
              "additional term imports in an isolated checkout", flush=True)
        subprocess.run(["lake", "build", *targets], cwd=snapshot, check=True)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--index", type=Path, required=True)
    parser.add_argument("--index-commit", required=True)
    parser.add_argument("--source-commit", required=True)
    parser.add_argument("targets", nargs="+")
    args = parser.parse_args()
    try:
        build(Path.cwd().resolve(), args.index.resolve(), args.index_commit,
              args.source_commit, args.targets)
    except (ValueError, OSError, subprocess.SubprocessError) as exc:
        print(f"Lean term snapshot failed: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
