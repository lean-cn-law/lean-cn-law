"""Lean-check selected saved modules using the same read-only term import plan as VS Code."""

from __future__ import annotations

import argparse
import os
from pathlib import Path, PurePosixPath
import subprocess
import sys
import tempfile

from check_term_import_cycles import header_imports, preview_buffers
from lean_module_path import module_name_for_path


def ordered_modules(dependencies: dict[str, set[str]]) -> list[str]:
    pending = set(dependencies)
    result = []
    while pending:
        ready = sorted(node for node in pending if not dependencies[node] & pending)
        if not ready:
            raise ValueError("Cyclic staged module dependency: " + ", ".join(sorted(pending)))
        result += ready
        pending.difference_update(ready)
    return result


def verify(root: Path, sources: list[str], index: Path, revision: str) -> None:
    authored: dict[str, str] = {}
    for source in sources:
        path = PurePosixPath(source)
        if (not path.is_relative_to(PurePosixPath("CnLaw")) or path.is_absolute()
                or ".." in path.parts or path.suffix != ".lean"):
            raise ValueError(f"Use a source path under CnLaw: {source}")
        original = root / path
        if original.resolve() != root / path:
            raise ValueError(f"Refusing to stage a symlinked source path: {source}")
        authored[path.as_posix()] = original.read_bytes().decode("utf-8")
    plan = preview_buffers(root, authored, index, revision)
    with tempfile.TemporaryDirectory(prefix="cnlaw-term-preview-build-") as temp:
        staging = Path(temp) / "src"
        objects = Path(temp) / "objects"
        modules = {}
        for rel, buffer in plan.items():
            compiled = staging / rel
            compiled.parent.mkdir(parents=True, exist_ok=True)
            compiled.write_bytes(buffer.text.encode("utf-8"))
            modules[module_name_for_path(PurePosixPath(rel))] = rel
        pairs = list(modules.items())
        graph = dict(zip(modules, header_imports(
            root, [str(staging / rel) for _, rel in pairs]), strict=True))
        # Run Lean inside the Lake environment, but put newly built staged
        # modules ahead of cached originals without replacing the real cache.
        lake_path = subprocess.check_output(
            ["lake", "env", "printenv", "LEAN_PATH"], cwd=root, text=True).strip()
        env = {**os.environ, "LEAN_PATH": str(objects) + os.pathsep + lake_path}
        for module in ordered_modules(graph):
            relative = modules[module]
            destination = (objects / relative).with_suffix(".olean")
            destination.parent.mkdir(parents=True, exist_ok=True)
            print(f"{relative}: {plan[relative].inserted_lines} generated import line(s)", flush=True)
            subprocess.run(["lean", "--root=" + str(staging), "-o", str(destination),
                            str(staging / relative)], cwd=root, env=env, check=True)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--index", type=Path, required=True)
    parser.add_argument("--revision", required=True)
    parser.add_argument("files", nargs="+")
    args = parser.parse_args()
    try:
        verify(Path.cwd().resolve(), args.files, args.index.resolve(), args.revision)
    except (ValueError, OSError, subprocess.SubprocessError) as exc:
        print(f"Lean term preview build failed: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
