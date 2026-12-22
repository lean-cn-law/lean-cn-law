#!/usr/bin/env python3
"""Discover law-scoped audits without importing them into production."""

from __future__ import annotations

import argparse
from collections import deque
from dataclasses import dataclass
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

from check_term_import_cycles import _read_snapshot_headers, header_imports
from lean_module_path import module_name_for_path, source_path_for_module
from sync_registry import is_semantics_test
from verification.embedded_article_tests import read_embedded_article_tests


@dataclass(frozen=True)
class Audit:
    file: Path
    tag: str | None = None
    embedded: bool = False
    replay: bool = False


def registered_embedded_audits(*, root: Path = ROOT) -> list[Audit]:
    registry = root / "scripts" / "verification" / "audit_cases.json"
    audits = []
    for entry in json.loads(registry.read_text(encoding="utf-8"))["embedded"]:
        path = (root / entry["file"]).resolve()
        if not path.is_relative_to(root / "CnLaw" / "Semantics") or path.suffix != ".lean":
            raise ValueError(f"Embedded audit has an invalid source path: {entry['file']}")
        audits.append(Audit(path, entry["tag"], embedded=True))
    if len({audit.file for audit in audits}) != len(audits):
        raise ValueError("An embedded audit may be registered only once")
    return audits


def law_test_audit(path: Path, root: Path) -> Audit | None:
    """Only a registered law test can be routed to the audit runner."""
    if not is_semantics_test(path, root):
        return None
    with path.open(encoding="utf-8") as source:
        header = source.readline().strip()
    replay = header.startswith("-- @audit-replay ")
    prefix = "-- @audit-replay " if replay else "-- @audit-tag "
    if header.startswith(prefix) and (tag := header.removeprefix(prefix).strip()):
        return Audit(path, tag, replay=replay)
    return None


def registered_audits(tag: str | None = None, *, root: Path = ROOT) -> list[Audit]:
    audits = []
    for path in sorted((root / "CnLaw" / "Semantics").rglob("*.lean")):
        if not is_semantics_test(path, root):
            continue
        if audit := law_test_audit(path, root):
            audits.append(audit)
            continue
        with path.open(encoding="utf-8") as source:
            if source.readline().strip() != "-- @audit-support":
                raise ValueError(f"Missing audit registration: {path.relative_to(root)}")

    registry = root / "scripts/verification/audit_cases.json"
    if registry.is_file():
        for row in json.loads(registry.read_text(encoding="utf-8")).get("standalone", ()):
            path = (root / row["file"]).resolve()
            if not path.is_relative_to(root / "tests") or path.suffix != ".lean" or not path.is_file():
                raise ValueError(f"Standalone audit has an invalid test path: {row['file']}")
            audits.append(Audit(path, row["tag"], replay=row.get("replay", False)))
    if tag is not None:
        audits.extend(registered_embedded_audits(root=root))
        audits = [audit for audit in audits if audit.tag == tag]
    return audits


def check_audit_dependency_boundary(root: Path = ROOT) -> None:
    """Find audit-only imports in either production entry point using Lean headers."""
    tracked = subprocess.check_output(
        ["git", "ls-files", "-z", "-co", "--exclude-standard", "--",
         "CnLaw", "CnLaw.lean", "CnLawNormVerify", "CnLawNormVerify.lean"],
        cwd=root, text=True, encoding="utf-8",
    )
    paths = sorted({p for p in tracked.split("\0") if p.endswith(".lean") and (root / p).is_file()})
    names = {p: module_name_for_path(Path(p)) for p in paths}
    graph = dict(zip(names.values(), header_imports(root, paths, native=True), strict=True))
    tests = {name for p, name in names.items() if is_semantics_test(root / p, root)}
    pending = deque([("CnLaw",), ("CnLawNormVerify",)])
    visited = set()
    while pending:
        path = pending.popleft()
        module = path[-1]
        if module in visited:
            continue
        visited.add(module)
        if module in tests:
            raise ValueError("Production imports an audit module: " + " -> ".join(path))
        pending.extend(path + (dependency,) for dependency in sorted(graph.get(module, ())))


def run_audits(audits: list[Audit], *, root: Path = ROOT) -> None:
    paths = [audit.file.relative_to(root).as_posix() for audit in audits]
    embedded = {path: read_embedded_article_tests(audit.file)
                for path, audit in zip(paths, audits, strict=True) if audit.embedded}
    if not paths:
        return
    imports = _read_snapshot_headers(root, paths, embedded, native=True)
    modules = sorted({module for imports_for_file in imports for module in imports_for_file
                      if (root / source_path_for_module(module)).is_file()})
    if modules:
        subprocess.run(["lake", "build", *modules], cwd=root, check=True)
    for path, audit in zip(paths, audits, strict=True):
        if path in embedded:
            subprocess.run(["lake", "env", "lean", "--stdin"], cwd=root, check=True,
                           input=embedded[path], encoding="utf-8")
        else:
            flags = ["--run"] if audit.replay else []
            subprocess.run(["lake", "env", "lean", *flags, path], cwd=root, check=True)


def external_commands(tag: str, *, root: Path = ROOT) -> list[list[str]]:
    path = root / "scripts" / "verification" / "audit_cases.json"
    steps = json.loads(path.read_text(encoding="utf-8")).get("external", {}).get(tag, [])
    commands = []
    for step in steps:
        if set(step) == {"build"}:
            modules = step["build"]
            if not modules or any(not (root / source_path_for_module(module)).is_file() for module in modules):
                raise ValueError(f"{tag}: expected existing Lean modules")
            commands.append(["lake", "build", *modules])
        elif "script" in step and step.keys() <= {"script", "args"}:
            script = (root / step["script"]).resolve()
            if not script.is_relative_to(root) or script.suffix != ".py" or not script.is_file():
                raise ValueError(f"{tag}: invalid external audit script {step['script']}")
            commands.append([sys.executable, script.relative_to(root).as_posix(), *step.get("args", [])])
        else:
            raise ValueError(f"{tag}: invalid external audit registration")
    return commands


def main() -> None:
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--tag")
    args.add_argument("--list", action="store_true", help="print audit locations without compiling")
    options = args.parse_args()
    audits = registered_audits(options.tag)
    commands = external_commands(options.tag) if options.tag else []
    if options.tag and not audits and not commands:
        args.error(f"no audits registered for tag {options.tag}")
    if options.list:
        for audit in audits:
            print(audit.file.relative_to(ROOT).as_posix())
        for command in commands:
            print(" ".join(command))
    else:
        if options.tag is None:
            check_audit_dependency_boundary()
        run_audits(audits)
        for command in commands:
            subprocess.run(command, cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
