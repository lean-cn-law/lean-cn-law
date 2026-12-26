"""Reject article-authoring style findings in changed production files."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
import os
import re
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from article_layer_advisory import CONTENT_ROLES, ROOT, STRUCTURAL_ROLES, run_article_layer_parser
from check_term_import_cycles import header_imports
from sync_registry import is_semantics_test
from verification.embedded_article_tests import has_embedded_test_marker, validate_embedded_source


def git(*args, check=True):
    return subprocess.run(["git", *args], cwd=ROOT, capture_output=True, check=check)


def changed_articles(base, head):
    revisions = [base, head] if base else ["--cached"]
    paths = git(
        "diff", *revisions, "--name-only", "-z", "--no-renames", "--diff-filter=ACM",
        "--", "CnLaw/Semantics",
    ).stdout.decode("utf-8").split("\0")
    for path in paths:
        if not path.endswith(".lean") or is_semantics_test(ROOT / path, ROOT):
            continue
        after = git("show", f"{head if base else ''}:{path}").stdout
        before = git("show", f"{base or 'HEAD'}:{path}", check=False).stdout
        if b"formalized_article" in after or b"formalized_article" in before:
            yield path, after


def embedded_retention_errors(base, head):
    """Compare actual surviving or renamed sources, not a manually kept inventory."""
    revisions = [base, head] if base else ["--cached"]
    changes = iter(git("diff", *revisions, "--name-status", "-z", "-M", "--diff-filter=AMR",
                       "--", "CnLaw/Semantics").stdout.decode("utf-8").split("\0"))
    errors = []
    for status in changes:
        if not status:
            continue
        original = next(changes)
        path = next(changes) if status.startswith("R") else original
        if not (path.endswith(".lean") and path.startswith("CnLaw/Semantics/")):
            continue
        before = git("show", f"{base or 'HEAD'}:{original}", check=False)
        after = git("show", f"{head if base else ''}:{path}").stdout.decode("utf-8")
        if not has_embedded_test_marker(after):
            if before.returncode == 0 and has_embedded_test_marker(before.stdout.decode("utf-8")):
                errors.append(f"{path}: existing embedded regression block disappeared")
        try:
            validate_embedded_source(ROOT, ROOT / path, after)
        except ValueError as error:
            errors.append(str(error))
    return errors


def kernel_import_errors(revision):
    listing = (
        git("ls-tree", "-r", "--name-only", "-z", revision, "--", "CnLaw/Kernel")
        if revision else git("ls-files", "-z", "--", "CnLaw/Kernel")
    ).stdout
    paths = [path for path in listing.decode("utf-8").split("\0") if path.endswith(".lean")]
    with TemporaryDirectory() as tmp:
        headers = []
        for index, path in enumerate(paths):
            candidate = Path(tmp) / f"{index}.lean"
            candidate.write_bytes(git("show", f"{revision or ''}:{path}").stdout)
            headers.append(str(candidate))
        dependencies = header_imports(ROOT, headers, native=True) if headers else []
    upper_layers = ("CnLaw.Syntax.", "CnLaw.Semantics.", "CnLaw.Generated.", "CnLawNormVerify.")
    return [
        f"{path}: kernel module imports upper layer {dependency}"
        for path, imports in zip(paths, dependencies, strict=True)
        for dependency in sorted(imports)
        if dependency.startswith(upper_layers) or dependency in {"CnLaw", "CnLawNormVerify"}
    ]


def rollout_base(base, branch):
    policy = Path(__file__).resolve().relative_to(ROOT).as_posix()
    if git("cat-file", "-e", f"{base}:{policy}", check=False).returncode == 0:
        return base
    initial = git("log", "--first-parent", "--diff-filter=A", "--reverse",
                  "--format=%H", branch, "--", policy).stdout.decode().splitlines()
    if len(initial) != 1:
        raise ValueError("Cannot locate a unique article style policy introduction on the PR branch")
    return git("rev-parse", "--verify", f"{initial[0]}^1").stdout.decode().strip()


# The old spelling is translated only in immutable comparison input. Keeping
# it out of the candidate lets Lean enforce the current author grammar.
LEGACY_COLLECTION_HEADER = re.compile(
    rb"(?m)^([ \t]*\|[ \t]+[A-Z][A-Z0-9_]*"
    rb"(?:[ \t]+\.[A-Za-z_][A-Za-z0-9_]*|"
    rb"[ \t]+(?:retained_from|through)[ \t]+\.[A-Za-z_][A-Za-z0-9_]*)*"
    rb"[ \t]+)collect(?=[ \t]+[A-Za-z_])"
)


def normalize_baseline_authoring(source):
    return LEGACY_COLLECTION_HEADER.sub(rb"\g<1>as     ", source)


def findings(document):
    if not document["articles"]:
        return []
    rows = list(document["style"])
    for article in document["articles"]:
        for leaf in article["bareLeaves"]:
            if leaf["role"] in CONTENT_ROLES | STRUCTURAL_ROLES:
                rows.append({
                    "line": leaf["line"], "kind": leaf["reason"],
                    "text": leaf["quotation"],
                    "scope": leaf.get("ownerText"),
                })
    return rows


def new_manual_models(before, after):
    def key(row):
        return (row["owner"], row["model"],
                json.dumps(row["key"], ensure_ascii=False, separators=(",", ":")))

    existing = Counter(key(row) for row in before.get("modelAdvisories", []))
    for row in after.get("modelAdvisories", []):
        model = key(row)
        if existing[model]:
            existing[model] -= 1
        elif row.get("gateCandidate", True):
            yield row


def changed_typed_models(before, after):
    """Compare every authored binding, including simple aliases."""
    def key(row):
        return (row["owner"], row["model"],
                json.dumps(row["key"], ensure_ascii=False, separators=(",", ":")))
    existing = Counter(key(row) for row in before.get("modelInventory", []))
    for row in after.get("modelInventory", []):
        k = key(row)
        if existing[k]:
            existing[k] -= 1
        else:
            yield row


def typed_source_query_probe(rows):
    if not rows:
        return ""
    def lean_name(parts):
        name = "Lean.Name.anonymous"
        for part in parts:
            name = f"(Lean.Name.str {name} {json.dumps(part, ensure_ascii=False)})"
        return name

    targets = []
    for row in rows:
        suffix = lean_name([*row["sentence"].split("."), *row["model"].split(".")])
        targets.append(f"({suffix}, {row['line']})")
    # Check actual elaborated declarations in the existing staged Lean pass.
    # Only changed source bindings are matched; imported payloads do not enter
    # the local tag state. A simple alias cannot hide a source-tree argument.
    return ("\n\nrun_cmd do\n"
            "  let env ← Lean.getEnv\n"
            "  let names := CnLaw.Syntax.formalizedNodePayloadTag.ext.getState env |>.toList\n"
            "  let wanted : List (Lean.Name × Nat) := [" + ", ".join(targets) + "]\n"
            "  for (suffix, sourceLine) in wanted do\n"
            "    for name in names do\n"
            "      if suffix.isSuffixOf name && (← CnLaw.Syntax.sourceQueryConsumesTree name) then\n"
            '        Lean.logError m!"manual source-tree query at original line {sourceLine}: {name}; use generated query"\n')


DEPRECATION_KINDS = {
    "Lean.Linter.deprecatedAttr",
    "Lean.deprecatedModuleExt",
    "linter.deprecated.syntax",
    "linter.deprecated.module",
}


def deprecation_errors(path, candidate, env, typed_models=()):
    # Lake builds the candidate's imports; Lean elaborates the staged bytes.
    # Only diagnostics for the candidate count, never warnings emitted while
    # building its dependencies.
    probe = typed_source_query_probe(typed_models)
    if probe:
        with candidate.open("a", encoding="utf-8") as handle:
            handle.write(probe)
    output = subprocess.run(
        ["lake", "lean", str(candidate), "--", "--json",
         "-Dlinter.deprecated=true", "-Dlinter.deprecated.syntax=true",
         "-Dlinter.deprecated.module=true"],
        cwd=ROOT, capture_output=True, text=True, encoding="utf-8", env=env,
    )
    failures = []
    for line in output.stdout.splitlines():
        if not line.startswith("{"):
            continue
        try:
            diagnostic = json.loads(line)
        except json.JSONDecodeError:
            continue
        if Path(diagnostic.get("fileName", "")).resolve() != candidate.resolve():
            continue
        if diagnostic["severity"] == "error" or diagnostic["kind"] in DEPRECATION_KINDS:
            message = diagnostic["data"].partition("\n")[0]
            finding = f'{path}:{diagnostic["pos"]["line"]}: {message}'
            if finding not in failures:
                failures.append(finding)
    if output.returncode and not failures:
        detail = (output.stderr or output.stdout).strip().splitlines()
        failures.append(f"{path}: Lean deprecation audit could not elaborate the candidate")
        failures.extend(detail[-12:])
    return failures


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", help="compare committed revisions instead of staged changes")
    parser.add_argument("--head", default="HEAD", help="candidate revision when using --base")
    parser.add_argument("--rollout-branch", help="PR head for the first policy rollout")
    args = parser.parse_args()
    if args.rollout_branch and not args.base:
        parser.error("--rollout-branch requires --base")
    if args.head != "HEAD" and not args.base:
        parser.error("--head requires --base")
    base = rollout_base(args.base, args.rollout_branch) if args.rollout_branch else args.base
    errors = kernel_import_errors(args.head if base else None) + embedded_retention_errors(base, args.head)
    if errors:
        print("\n".join(errors), file=sys.stderr)
        return 1
    articles = list(changed_articles(base, args.head))
    if not articles:
        return 0
    with TemporaryDirectory() as tmp:
        directory = Path(tmp)
        inputs = []
        baselines = {}
        for number, (path, staged) in enumerate(articles):
            after = directory / f"{number}-staged.lean"
            after.write_bytes(staged)
            inputs.append((path, after))
            original = git("show", f"{base or 'HEAD'}:{path}", check=False)
            if original.returncode == 0 and b"formalized_article" in original.stdout:
                before = directory / f"{number}-base.lean"
                before.write_bytes(normalize_baseline_authoring(original.stdout))
                baselines[path] = before
        manifest = directory / "inputs.txt"
        manifest.write_text(
            "\n".join(str(file) for file in [*(after for _, after in inputs), *baselines.values()]),
            encoding="utf-8",
        )
        # A Git hook inherits index and worktree variables. Lake may launch Git
        # in a dependency checkout, where those variables refer to the wrong repo.
        git_environment = set(git("rev-parse", "--local-env-vars").stdout.decode().split())
        parser_environment = {k: v for k, v in os.environ.items() if k not in git_environment}
        output = run_article_layer_parser(manifest, parser_environment, include_style=True)
        if output.returncode:
            print(output.stdout + output.stderr, file=sys.stderr, end="")
            print("Article style audit failed. Build CnLaw.Kernel.Syntax.Article and retry.", file=sys.stderr)
            return 1
        documents = json.loads(output.stdout)

        failed = False
        for path, candidate in inputs:
            document = documents[str(candidate)]
            if document["parseError"]:
                print(f"{path}: cannot parse the candidate article for style audit", file=sys.stderr)
                failed = True
                continue
            baseline = documents.get(str(baselines.get(path)), {})
            for row in new_manual_models(baseline, document):
                print(f'{path}:{row["line"]}: hand-built model {row["model"]}. '
                      'Bind roles and conditions on their source nodes and use the generated query.',
                      file=sys.stderr)
                failed = True
            for row in findings(document):
                first_line = next((line.strip() for line in row["text"].splitlines() if line.strip()), "")
                print(f'{path}:{row["line"]}: {row["kind"]}: {first_line[:130]}', file=sys.stderr)
                failed = True
        if failed:
            return 1

        def audit(entry):
            path, candidate = entry
            baseline = documents.get(str(baselines.get(path)), {})
            changed = list(changed_typed_models(baseline, documents[str(candidate)]))
            return deprecation_errors(path, candidate, parser_environment, changed)

        if len(inputs) > 1:
            # Build shared dependencies once before overlapping read-only elaboration
            # of the distinct staged documents.
            dependencies = set().union(*header_imports(
                ROOT, [str(candidate) for _, candidate in inputs], native=True))
            import_root = directory / "deprecation-imports.lean"
            import_root.write_text(
                "".join(f"import {module}\n" for module in sorted(dependencies)), encoding="utf-8")
            setup = subprocess.run(
                ["lake", "lean", str(import_root)],
                cwd=ROOT, capture_output=True, text=True, encoding="utf-8",
                env=parser_environment,
            )
            if setup.returncode:
                print(setup.stdout + setup.stderr, file=sys.stderr, end="")
                return 1

        with ThreadPoolExecutor(max_workers=min(4, len(inputs))) as workers:
            for messages in workers.map(audit, inputs):
                for message in messages:
                    print(message, file=sys.stderr)
                    failed = True
        return int(failed)


if __name__ == "__main__":
    raise SystemExit(main())
