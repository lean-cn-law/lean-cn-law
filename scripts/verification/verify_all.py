#!/usr/bin/env python3
"""Run the full local verification suite or one stage of CI."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import sys

from legacy_import_baseline import context_for_run, dispatch_branch, sha


ROOT = Path(__file__).resolve().parents[2]
STAGES = {
    "topic": (
        ("sync_registry.py", "--check-topic"),
        ("build_skeleton.py", "--check-topic"),
        ("defect_findings.py", "--check"),
        ("build_defect_ledger.py", "--check-topic"),
        ("verification/repo_layout.py", "--check"),
        ("generated_hotspots.py", "--check-topic"),
        ("article_dedup_index.py", "--check-topic"),
    ),
    "regenerate": (
        ("corpus_checksums.py",),
        ("build_skeleton.py", "--exclude-global"),
        ("build_site.py", "--exclude-phase3"),
    ),
    "checks": (
        ("build_site.py", "--check-topic", "--check-links"),
        ("check_time_period_hygiene.py", "--check-topic"),
        ("check_anti_false_negative.py", "--check-topic"),
        ("verification/audit_source_quotes.py", "--check-topic"),
        ("search_boundaries.py", "--check"),
        ("sync_contributors.py", "--check"),
    ),
    "departments": (("check_department_builds.py",),),
    "core": (("verify.py",),),
    "core-proofs": (("verify.py", "--external-regressions"),),
    "national": (("verify_national.py",),),
    "norm-verify": (("verify_norm_verify_audit.py",),),
}
# Locally, the topic site check and verify.py check generated files on disk.
LOCAL_STAGES = ("topic", "checks", "departments", "core", "national", "norm-verify")


def resolve_commit(ref: str) -> str:
    return subprocess.check_output(
        ["git", "rev-parse", "--verify", "--end-of-options", ref + "^{commit}"],
        cwd=ROOT, text=True,
    ).strip()


def dispatched_comparison_ref(root: Path, env: dict[str, str]) -> str:
    # A manual draft can merge official main as its SECOND parent. The
    # protected-baseline setup already authenticated the real common ancestor;
    # revalidate that exact pin, including repository and history completeness.
    if dispatch_branch(env):
        context = context_for_run(root, env) if sha(env.get("GITHUB_SHA")) else None
        if context is None:
            raise ValueError("manual draft requires a verified protected comparison base")
        return context["base"]
    # Keep the existing first-parent comparison for main and the two
    # single-commit official sync walls. This does not grant a hotspot exemption.
    ref = env.get("GITHUB_REF")
    if ref == "refs/heads/main" or (
            ref in ("refs/heads/bot/sync-status", "refs/heads/bot/sync-contributors")
            and env.get("GITHUB_REPOSITORY") == "lean-cn-law/lean-cn-law"
            and env.get("GITHUB_ACTOR") == "github-actions[bot]"):
        return "HEAD^1"
    raise ValueError("unsupported workflow_dispatch ref for comparison")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage", choices=STAGES, help="run only this stage")
    parser.add_argument("--pr", action="store_true", help="check a locally committed PR; automatically resolve the baseline")
    baseline = parser.add_mutually_exclusive_group()
    baseline.add_argument("--base", help="compare against this local Git commit or ref")
    baseline.add_argument("--no-base", action="store_true", help="check main without a comparison base")
    baseline.add_argument("--ci", action="store_true", help="use the GitHub Actions checkout and event")
    parser.add_argument("--allow-hotspots", action="store_true",
                        help="allow generated files during local preflight, retaining manifest isolation")
    args = parser.parse_args(argv)
    if args.allow_hotspots and not args.base:
        parser.error("--allow-hotspots requires local --base and cannot be used with --ci")

    if args.pr and (args.stage or args.ci or args.no_base):
        parser.error("--pr can only be combined with an explicit --base override")

    stages = (args.stage,) if args.stage else LOCAL_STAGES
    commands = [command for stage in stages for command in STAGES[stage]]
    base = None
    if any("--check-topic" in command for command in commands):
        ref = args.base
        try:
            if args.ci:
                event = os.environ.get("GITHUB_EVENT_NAME")
                if event == "pull_request":
                    # The event base can differ from the checked-out merge commit's first parent.
                    resolve_commit("HEAD^2")
                    ref = "HEAD^1"
                elif event == "workflow_dispatch":
                    ref = dispatched_comparison_ref(ROOT, os.environ)
                elif event != "push":
                    parser.error("--ci requires a pull_request, workflow_dispatch or push event")
            elif args.pr and ref is None:
                for candidate in ("upstream/main", "origin/main"):
                    result = subprocess.run(
                        ["git", "merge-base", candidate, "HEAD"], cwd=ROOT,
                        capture_output=True, text=True,
                    )
                    if result.returncode == 0:
                        ref = result.stdout.strip()
                        break
                if ref is None:
                    parser.error("cannot find a PR baseline; fetch the base branch or use --base")
            elif ref is None and not args.no_base:
                parser.error("specify --base for a topic branch or --no-base for main")
            if ref is not None:
                base = resolve_commit(ref)
                if args.pr and base == resolve_commit("HEAD"):
                    parser.error("--pr requires commits after the baseline")
        except ValueError as exc:
            parser.error(str(exc))
        except (OSError, subprocess.CalledProcessError):
            parser.error("cannot resolve the comparison base or the PR merge parents")

    if args.pr:
        assert base is not None
        commands.append(("check_semantics_conformance.py", "--base", base))

    def execute(spec):
        script, *options = spec
        if script == "verification/repo_layout.py":
            # Omitting --base means HEAD^1 for layout (including push CI).
            # Only an explicit local --no-base disables the parent comparison.
            if base or args.no_base:
                options.extend(("--base", base or ""))
        elif base and "--check-topic" in options:
            options.extend(("--base", base))
            if args.ci and script == "generated_hotspots.py":
                options.append("--ci")
            if args.allow_hotspots and script == "generated_hotspots.py":
                options.append("--allow-hotspots")
        command = [sys.executable, f"scripts/{script}", *options]
        print("+", *command, flush=True)
        status = subprocess.run(command, cwd=ROOT).returncode
        return status if status >= 0 else 128 - status

    # These two stages only read the checkout and generate in private
    # directories. Preserve the barriers around regeneration and builds.
    if args.ci and args.stage in ("topic", "checks"):
        with ThreadPoolExecutor(max_workers=len(commands)) as pool:
            statuses = list(pool.map(execute, commands))
        return next((code for code in statuses if code), 0)
    for spec in commands:
        status = execute(spec)
        if status:
            return status
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
