#!/usr/bin/env python3
"""AI: Run the contributor-facing subset of CI against local Lean changes."""
from __future__ import annotations

import argparse
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

from lean_module_path import module_name_for_path, project_modules_from_sources
from verification.verify_all import resolve_commit
from verification.embedded_article_tests import (
    SEMANTICS_TEST_ROOT, discover_embedded_suite, read_embedded_article_tests,
)

from verification.run_registered_audits import registered_audits
from sync_registry import is_semantics_test

TERM_SCRIPT = "scripts/query_terminology.py"


def git(*args: str, check: bool = True) -> subprocess.CompletedProcess[str]:
    return subprocess.run(["git", *args], cwd=ROOT, capture_output=True,
                          text=True, encoding="utf-8", check=check)


def baseline_sha(ref: str | None) -> str:
    if ref:
        return resolve_commit(ref)
    for target in ("upstream/main", "origin/main"):
        result = git("merge-base", target, "HEAD", check=False)
        if result.returncode == 0:
            return result.stdout.strip()
    raise ValueError("No local target branch found. Fetch it or pass --base <commit>.")


def changed_files(base: str) -> set[str]:
    # Include committed, staged, unstaged and new untracked files, but not ignored files.
    return set(git("diff", "--name-only", "--diff-filter=ACMRT", "-z", base, "--").stdout.split("\0")
               + git("ls-files", "--others", "--exclude-standard", "-z").stdout.split("\0")) - {""}


def check_scope(paths: set[str]) -> tuple[list[str], list[str]]:
    modules, tests = [], []
    for path in sorted(paths):
        name = PurePosixPath(path)
        if name.suffix != ".lean":
            continue
        if is_semantics_test(ROOT / name, ROOT):
            tests.append(path)
        elif path == "CnLaw.lean" or name.parts[0] in {"CnLaw", "CnLawNorm", "CnLawNormVerify"}:
            modules.append(module_name_for_path(name))
        elif name.parts[0] == "Tests" or name.parts[:2] in {("tests", "semantics"), ("tests", "judgments")}:
            tests.append(path)
        elif name.parts[:3] == ("tests", "fixtures", "authoring"):
            tests.append(path)
    return modules, tests


def quick_commands(modules: list[str], tests: list[str]) -> list[list[str]]:
    # The focused checks can use native Lake on Windows. Keep even a large diff
    # below the Windows command line limit.
    batches, batch = [], []
    units = 11
    for module in modules:
        if units + len(module) + 1 > 24000:
            batches.append(["lake", "build", *batch])
            batch, units = [], 11
        batch.append(module)
        units += len(module) + 1
    if batch:
        batches.append(["lake", "build", *batch])
    return batches + [["lake", "env", "lean", path] for path in tests]


def run(*command: str) -> None:
    print("+", *command, flush=True)
    subprocess.run(command, cwd=ROOT, check=True)


def selected_embedded_articles(paths: set[str]) -> list[str]:
    result = []
    for path in sorted(paths):
        if not (path.startswith(SEMANTICS_TEST_ROOT + "/") and path.endswith(".lean")):
            continue
        if discover_embedded_suite(ROOT, ROOT / path) is not None:
            result.append(path)
    return result


def test_imports(source_text: str) -> list[str]:
    """Ask Lean for direct source dependencies even before any objects exist."""
    files = subprocess.check_output(
        ["lake", "env", "lean", "--src-deps", "--stdin"], cwd=ROOT,
        input=source_text, encoding="utf-8")
    return project_modules_from_sources(ROOT, files)


def run_selected_embedded_article(path: str) -> None:
    print(f"Embedded article tests: {path}", flush=True)
    subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT, check=True,
                   input=read_embedded_article_tests(ROOT / path), encoding="utf-8")


def terminology(base: str, artifact: Path | None) -> None:
    with tempfile.TemporaryDirectory(prefix="cnlaw-author-") as directory:
        current = Path(directory) / "current.json"
        if artifact is None:
            present = git("cat-file", "-e", f"{base}:{TERM_SCRIPT}", check=False)
            declarations = git("grep", "-q", "-F", "-e", "register_term_models ",
                               "-e", "export_term ", base, "--", "CnLaw", check=False)
            if declarations.returncode not in (0, 1):
                raise ValueError("Could not inspect terminology declarations at the target commit.")
            if present.returncode == 0 or declarations.returncode == 0:
                raise ValueError("Supply --base-index with the terminology-index artifact from "
                                 f"a successful full index generation for exact target {base} (CI or clean checkout).")
            artifact = Path(directory) / "legacy-base.json"
            artifact.write_text(json.dumps({"commit": base, "dirty": False,
                                            "modules": ["CnLaw"], "entries": []}), encoding="utf-8")
        data = json.loads(artifact.read_text(encoding="utf-8"))
        if data.get("commit") != base or data.get("dirty") is not False or data.get("modules") != ["CnLaw"]:
            raise ValueError("The baseline must be a clean full terminology index for the exact target commit.")
        run(sys.executable, TERM_SCRIPT, "--index", str(current), "--refresh")
        run(sys.executable, TERM_SCRIPT, "--index", str(current),
            "--expected-base", base, "--check-new-against", str(artifact))


def check_term_dependencies(paths: set[str], index: Path | None, revision: str | None,
                            *, fix: bool = False) -> None:
    """The author preflight must not skip references for lack of an index."""
    from check_term_import_cycles import apply_term_imports, check_worktree, term_references

    if bool(index) != bool(revision):
        raise ValueError("Supply both the full terminology index and its exact commit.")
    production = {path for path in paths if path.startswith("CnLaw/Semantics/")
                  and path.endswith(".lean") and not is_semantics_test(ROOT / path, ROOT)}
    uses = any(
        term_references((ROOT / path).read_text(encoding="utf-8"))
        for path in sorted(production)
    )
    if not uses:
        return
    if index is None or revision is None:
        raise ValueError("Term references require --base-index or --term-import-index with --term-index-commit.")
    proposed = check_worktree(ROOT, production, index, revision)
    for module, owners in proposed.items():
        for owner in owners:
            print(f"{module} needs: import {owner}", flush=True)
    if proposed and not fix:
        raise ValueError("Missing term imports; no source files were changed. Add --fix-term-imports to apply.")
    if proposed:
        apply_term_imports(ROOT, proposed)
        print("Added only missing term imports; review the file headers with git diff.", flush=True)
    print("Term references and import dependencies passed.", flush=True)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", help="exact target-branch commit (default: local merge base with main)")
    parser.add_argument("--terminology", action="store_true", help="also run the full CI terminology comparison")
    parser.add_argument("--base-index", type=Path, help="downloaded terminology-index JSON for the exact target commit")
    parser.add_argument("--term-import-index", type=Path, help="check proposed term imports against a pinned full index")
    parser.add_argument("--term-index-commit", help="40-character commit that produced --term-import-index")
    parser.add_argument("--fix-term-imports", action="store_true", help="write validated missing Lean imports before building")
    parser.add_argument("--structure", action="store_true", help="run the architecture gate and inspect bindings in selected articles")
    parser.add_argument("--full", action="store_true", help="also run the repository's full local PR suite")
    parser.add_argument("--affected", action="store_true",
                        help="also validate all actual downstream modules and tests")
    parser.add_argument("--affected-cache", type=Path,
                        help="trusted local dependency index (default: .lake/affected-validation.sqlite; requires --affected)")
    parser.add_argument("paths", nargs="*", help="optionally check only these repository-relative Lean paths")
    args = parser.parse_args(argv)
    try:
        base = baseline_sha(args.base)
        print(f"Baseline: {base}", flush=True)
        paths = set() if args.paths else changed_files(base)
        for path in args.paths:
            parsed = PurePosixPath(path)
            if (parsed.is_absolute() or ".." in parsed.parts or parsed.suffix != ".lean"
                    or not any(check_scope({parsed.as_posix()}))
                    or not (ROOT / path).is_file()):
                raise ValueError(f"Expected an existing repository-relative Lean file: {path}")
            paths.add(parsed.as_posix())
        if args.affected_cache and not args.affected:
            raise ValueError("--affected-cache requires --affected")
        modules, tests = check_scope(paths)
        if not modules and not tests and not (args.full or args.terminology or args.base_index):
            raise ValueError("No changed Lean module or test. Use --full for non-Lean changes.")
        if bool(args.term_import_index) != bool(args.term_index_commit):
            raise ValueError("--term-import-index and --term-index-commit must be supplied together.")
        if args.structure:
            run(sys.executable, "scripts/verification/check_architecture_imports.py", "--base", base)
            authored = sorted(path for path in paths
                              if path.startswith("CnLaw/Semantics/") and path.endswith(".lean")
                              and (ROOT / path).is_file() and not is_semantics_test(ROOT / path, ROOT))
            if authored:
                run("lake", "build", "CnLaw.Kernel.Syntax.Article")
                run(sys.executable, "scripts/verification/article_layer_advisory.py",
                    "--bindings", "--reject-unbound-content", *authored)
        check_term_dependencies(
            paths,
            args.term_import_index or args.base_index,
            args.term_index_commit or (base if args.base_index else None),
            fix=args.fix_term_imports,
        )
        from verification.article_boundary import check_article_boundary
        check_article_boundary(paths, ROOT)
        embedded_articles = selected_embedded_articles(paths)
        replay_tests = set()
        if args.affected:
            from verification.affected_plan import plan_affected
            # Explicit paths remain local scope. For a whole PR, preserve
            # removed paths and non-Lean changes in the affected planner.
            cache = args.affected_cache or ROOT / ".lake" / "affected-validation.sqlite"
            if args.affected_cache is None:
                cache.parent.mkdir(parents=True, exist_ok=True)
            plan = plan_affected(ROOT, paths, cache,
                                 base=None if args.paths else base)
            if plan.status == "full-required":
                raise ValueError("Affected scope cannot be certified: " + "; ".join(plan.reasons) +
                                 ". Run --full without --affected.")
            modules.extend(plan.targets)
            for test in plan.tests:
                if test.kind == "embedded":
                    if test.path not in embedded_articles:
                        embedded_articles.append(test.path)
                else:
                    if test.path not in tests:
                        tests.append(test.path)
                    if test.replay:
                        replay_tests.add(test.path)
            print(f"Affected: {plan.affected_production} production modules, "
                  f"{len(plan.tests)} suites; index reuse={plan.graph_reused}; "
                  f"updated inputs={plan.updated_paths}. Full CI remains required.")

        for path in embedded_articles:
            modules.extend(test_imports(read_embedded_article_tests(ROOT / path)))
        if args.terminology or args.base_index:
            for audit in registered_audits("terminology"):
                path = audit.file.relative_to(ROOT).as_posix()
                if path not in tests:
                    tests.append(path)
        for path in tests:
            modules.extend(test_imports((ROOT / path).read_text(encoding="utf-8")))
        # Replaying an audit with a main entry point is distinct from
        # elaboration; preserve the existing registered runner contract.
        for command in quick_commands(list(dict.fromkeys(modules)), tests):
            if command[-1] in replay_tests and command[:3] == ["lake", "env", "lean"]:
                command.insert(-1, "--run")
            run(*command)
        for path in embedded_articles:
            run_selected_embedded_article(path)
        if args.terminology or args.base_index:
            terminology(base, args.base_index.resolve() if args.base_index else None)
        else:
            print("NOT RUN: full terminology comparison. Add --terminology for new or renamed terms, or new competing interpretations.")
        if args.full:
            run(sys.executable, "scripts/verify_all.py", "--pr", "--base", base)
        else:
            print("NOT RUN: repository-wide checks. Add --full for the local PR suite.")
        print("Selected local checks passed. Only GitHub reports the actual CI result.")
        return 0
    except (OSError, ValueError, RuntimeError, subprocess.CalledProcessError) as error:
        print(f"Preflight failed: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
