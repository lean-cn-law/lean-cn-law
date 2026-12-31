#!/usr/bin/env python3
"""Discover law-scoped audits without importing them into production."""

from __future__ import annotations

import argparse
from collections import deque
from dataclasses import dataclass
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

from check_term_import_cycles import _read_snapshot_headers, header_imports
from lean_module_path import module_name_for_path, source_path_for_module
from sync_registry import is_semantics_test
from verification.embedded_article_tests import discover_embedded_articles, read_embedded_article_tests


@dataclass(frozen=True)
class Audit:
    file: Path
    tag: str | None = None
    embedded: bool = False
    replay: bool = False


def registered_embedded_audits(*, root: Path = ROOT) -> list[Audit]:
    """Optional audit routing is declared in the embedded suite itself."""
    audits = []
    for path in discover_embedded_articles(root):
        body = read_embedded_article_tests(path)
        header = next((line.strip() for line in body.splitlines() if line.strip()), "")
        if header.startswith("-- @audit-tag "):
            tag = header.removeprefix("-- @audit-tag ").strip()
            if not tag:
                raise ValueError(f"Missing embedded audit tag: {path.relative_to(root)}")
            audits.append(Audit(path, tag, embedded=True))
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


def registered_standalone_audits(root: Path) -> list[Audit]:
    """Standalone files are registered source paths, not necessarily modules."""
    registry = root / "scripts/verification/audit_cases.json"
    audits = []
    if registry.is_file():
        for row in json.loads(registry.read_text(encoding="utf-8")).get("standalone", ()):
            path = (root / row["file"]).resolve()
            if not path.is_relative_to(root / "tests") or path.suffix != ".lean" or not path.is_file():
                raise ValueError(f"Standalone audit has an invalid test path: {row['file']}")
            audits.append(Audit(path, row["tag"], replay=row.get("replay", False)))
    return audits


def _registered_files(root: Path) -> list[Audit]:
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

    audits.extend(registered_standalone_audits(root))
    return audits


def registered_groups(root: Path) -> dict[str, list[Audit]]:
    """One ordered registry per selection. Untagged embedded suites stay opt-in."""
    groups: dict[str, list[Audit]] = {}
    for audit in _registered_files(root) + registered_embedded_audits(root=root):
        if audit.tag is not None:
            groups.setdefault(audit.tag, []).append(audit)
    return groups


def registered_audits(tag: str | None = None, *, root: Path = ROOT) -> list[Audit]:
    if tag is None:
        return _registered_files(root)
    return registered_groups(root).get(tag, [])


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


def _lean_session(root: Path, env: dict[str, str], count: int) -> tuple[list[str], dict[str, str]]:
    """Resolve the actual executable inside Lake once, without sharing any Lean state."""
    if count < 2:
        return ["lake", "env", "lean"], env
    binary, resolved = resolve_lean_environment(root, env)
    if env["LEAN_PATH"].split(os.pathsep)[0] not in resolved.get("LEAN_PATH", "").split(os.pathsep):
        raise ValueError("missing fixture search path")
    return [binary], resolved


def resolve_lean_environment(root: Path, env: dict[str, str], *, launcher=None):
    """Capture paths in memory for one read phase of this checkout."""
    probe = ("import json,os,shutil; "
             "print(json.dumps([shutil.which('lean'),dict(os.environ)]))")
    # The full environment can contain secrets. Never print or persist the response.
    command = ["lake", "env", sys.executable, "-I", "-S", "-c", probe]
    raw = subprocess.check_output(launcher(command) if launcher else command, cwd=root, env=env)
    binary, resolved = json.loads(raw)
    if (not isinstance(binary, str) or not Path(binary).is_absolute() or not Path(binary).is_file()
            or not isinstance(resolved, dict) or not all(isinstance(k, str) and isinstance(v, str)
                                                       for k, v in resolved.items())
            or not resolved.get("LEAN_PATH")):
        raise ValueError("invalid Lean executable or missing module search path")
    return binary, resolved


def run_audits(audits: list[Audit], *, root: Path = ROOT, collect_failures: bool = False) -> None:
    paths = [audit.file.relative_to(root).as_posix() for audit in audits]
    embedded = {path: read_embedded_article_tests(audit.file)
                for path, audit in zip(paths, audits, strict=True) if audit.embedded}
    if not paths:
        return
    imports = _read_snapshot_headers(root, paths, embedded, native=True)
    # Standalone inputs can be imported by another registered fixture, but
    # they are deliberately outside Lake's production library roots.
    # Map actual imported module names to their resolved source paths instead
    # of converting every unrelated registered standalone input to a Lean
    # module name. A path like norm-pilot/CheckedKnownReader.lean is a valid
    # direct audit file, not an importable production module.
    fixture_paths = {audit.file.relative_to(root).as_posix()
                     for audit in registered_standalone_audits(root)}
    headers = dict(zip(paths, imports, strict=True))
    modules: set[str] = set()
    fixture_order: list[str] = []
    needed: set[str] = set()
    visiting: set[str] = set()
    visited: set[str] = set()

    # Resolve only reachable fixture headers, once per dependency depth.
    dependencies: dict[str, list[str]] = {}
    frontier = paths
    while frontier:
        missing = set()
        for path in frontier:
            dependencies[path] = []
            for module in sorted(headers[path]):
                source = source_path_for_module(module)
                if source.parts[0] == "tests":
                    dependency = source.as_posix()
                    if dependency not in fixture_paths:
                        raise ValueError(f"Unregistered standalone audit import: {module}")
                    dependencies[path].append(dependency)
                    if dependency not in headers:
                        missing.add(dependency)
                elif (root / source).is_file():
                    modules.add(module)
        frontier = sorted(missing)
        if frontier:
            rows = _read_snapshot_headers(root, frontier, {}, native=True)
            headers.update(zip(frontier, rows, strict=True))

    def visit(path: str) -> None:
        if path in visiting:
            raise ValueError(f"Cyclic standalone audit import: {path}")
        if path in visited:
            return
        visiting.add(path)
        for dependency in dependencies[path]:
            visit(dependency)
            if dependency not in needed:
                needed.add(dependency)
                fixture_order.append(dependency)
        visiting.remove(path)
        visited.add(path)

    for path in paths:
        visit(path)
    if modules:
        subprocess.run(["lake", "build", *sorted(modules)], cwd=root, check=True)

    # Build only actual imported fixture inputs, in dependency order, in a
    # disposable ABI. Do not register a production lean_lib for test inputs.
    with tempfile.TemporaryDirectory(prefix="cnlaw-audit-fixtures-") as scratch:
        abi = Path(scratch)
        env = dict(os.environ)
        prior = env.get("LEAN_PATH")
        env["LEAN_PATH"] = str(abi) + (os.pathsep + prior if prior else "")
        count = len(fixture_order) + sum(
            path in embedded or path not in needed or audit.replay
            for path, audit in zip(paths, audits, strict=True))
        lean, env = _lean_session(root, env, count)
        for path in fixture_order:
            output = abi / Path(path).with_suffix(".olean")
            output.parent.mkdir(parents=True, exist_ok=True)
            subprocess.run([*lean, "-o", str(output), path],
                           cwd=root, check=True, env=env)
        failed = []
        for path, audit in zip(paths, audits, strict=True):
            try:
                if path in embedded:
                    subprocess.run([*lean, "--stdin"], cwd=root, check=True,
                                   input=embedded[path], encoding="utf-8", env=env)
                elif path not in needed or audit.replay:
                    flags = ["--run"] if audit.replay else []
                    subprocess.run([*lean, *flags, path], cwd=root, check=True, env=env)
                # A selected fixture already built as a dependency is checked
                # by that exact successful invocation above.
                if collect_failures:
                    print(f"REGISTERED SEMANTIC RESULT PASS {path}", flush=True)
            except subprocess.CalledProcessError as error:
                # Only ordinary Lean proof/guard failures can be aggregated.
                # Runtime errors, cancellation and failed shared dependencies
                # still abort immediately, as do all ordinary required gates.
                if not collect_failures or error.returncode != 1:
                    raise
                print(f"REGISTERED SEMANTIC RESULT FAIL {path} exit={error.returncode}", flush=True)
                failed.append(path)
        if failed:
            raise ValueError("registered Lean audits failed: " + ", ".join(failed))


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


def run_external_commands(commands: list[list[str]], *, root: Path = ROOT) -> None:
    """Run the exact registry-decoded commands; any actual failure is fatal."""
    for command in commands:
        subprocess.run(command, cwd=root, check=True)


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
        run_external_commands(commands, root=ROOT)


if __name__ == "__main__":
    main()
