"""Reviewed exact manual registered Lean audit qualification, not required CI."""
from pathlib import Path
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from verification.history_qualification import require_reviewed_source
from verification.partition_trial import build, resolve_packages
from lean_module_path import module_name_for_path, source_path_for_module
from verification.embedded_article_tests import discover_embedded_suite
from verification.check_architecture_imports import module_roles
from sync_registry import is_semantics_test
from verification.run_registered_audits import Audit, external_commands, law_test_audit, registered_groups, run_audits, run_external_commands


def select_audits(value: str, *, sources: str = "", allow_external: bool = False, root: Path = ROOT) -> list[Audit]:
    tags = value.split(",") if value else []
    paths = sources.split(",") if sources else []
    if allow_external and paths:
        raise ValueError("external qualification requires registered tags, not individual source paths")
    if (not all(re.fullmatch(r"[a-z0-9][a-z0-9-]{0,79}", tag) for tag in tags)
            or len(tags) != len(set(tags)) or len(paths) != len(set(paths))
            or len(tags) > 8 or not 1 <= len(tags) + len(paths) <= 12):
        raise ValueError("invalid registered Lean audit tag selection")
    tracked = set(subprocess.check_output(
        ["git", "ls-files", "-z", "--", "*.lean"],
        cwd=root, text=True, encoding="utf-8").split("\0"))
    selected = []
    seen = set()
    has_external = False
    groups = None
    for tag in tags:
        commands = external_commands(tag, root=root)
        if commands and not allow_external:
            raise ValueError(f"external audit not supported by Lean-only qualification: {tag}")
        has_external |= bool(commands)
        if groups is None:
            groups = registered_groups(root)
        audits = groups.get(tag, [])
        # The ordinary registry runner also accepts a registered external-only
        # tag. In reviewed manual mode this requires explicit external opt-in,
        # and selected_external_commands still authenticates every target.
        if not audits and not (allow_external and commands):
            raise ValueError(f"unknown registered Lean audit tag: {tag}")
        for audit in audits:
            path = audit.file.relative_to(root).as_posix()
            if (path not in tracked or audit.file.resolve() != audit.file or
                    path in seen or audit.tag != tag):
                raise ValueError(f"invalid selected registered audit: {path}")
            seen.add(path)
            selected.append(audit)
    # Exact paths can select an individual original registered law test for
    # ordinary module qualification, or an untagged native EOF suite.
    for path in paths:
        relative = Path(path)
        source = root / relative
        if (path not in tracked or relative.as_posix() != path or
                relative.parts[:2] != ("CnLaw", "Semantics") or
                ".." in relative.parts or relative.suffix != ".lean" or
                source.resolve() != source or path in seen or not source.is_file()):
            raise ValueError(f"invalid selected embedded article or registered module: {path}")
        if is_semantics_test(source, root):
            if groups is None:
                groups = registered_groups(root)
            audit = law_test_audit(source, root)
            if (audit is None or audit.tag is None or external_commands(audit.tag, root=root)
                    or groups.get(audit.tag, []).count(audit) != 1):
                raise ValueError(f"invalid selected registered module: {path}")
            selected.append(audit)
        else:
            if (not module_roles(relative, source.read_text(encoding="utf-8"))[0]
                    or discover_embedded_suite(root, source) is None):
                raise ValueError(f"invalid selected embedded article: {path}")
            selected.append(Audit(source, embedded=True))
        seen.add(path)
    if allow_external and not has_external:
        raise ValueError("external qualification requires at least one selected registered external check")
    return selected


def selected_external_commands(tags: str, *, root: Path = ROOT) -> list[list[str]]:
    """Additional fixed-tree membership check for reviewed manual dispatch.

    Command syntax/target validation and execution remain the ordinary audit
    runner's implementation; neither raw command strings nor untracked files
    can enter the reviewed qualification.
    """
    commands = [command for tag in tags.split(",")
                for command in external_commands(tag, root=root)]
    tracked = set(subprocess.check_output(
        ["git", "ls-files", "-z"], cwd=root, text=True, encoding="utf-8").split("\0"))
    if "scripts/verification/audit_cases.json" not in tracked:
        raise ValueError("external audit registration is not tracked")
    for command in commands:
        if command[:2] == ["lake", "build"]:
            paths = [source_path_for_module(name).as_posix() for name in command[2:]]
        elif command[0] == sys.executable:
            paths = [command[1]]
        else:
            raise ValueError("unexpected registry-decoded external command")
        for relative in paths:
            source = root / relative
            if relative not in tracked or not source.is_file() or source.resolve() != source:
                raise ValueError(f"external audit target not tracked in reviewed tree: {relative}")
    if not commands:
        raise ValueError("no selected registered external commands")
    return commands


def main() -> None:
    require_reviewed_source(os.environ["APPROVED_SEMANTIC_SHA"], root=ROOT)
    tags = os.environ["REGISTERED_SEMANTIC_TAGS"]
    sources = os.environ.get("REGISTERED_SEMANTIC_SOURCES", "")
    ordinary = os.environ.get("REGISTERED_SEMANTIC_ORDINARY", "false")
    if ordinary not in {"true", "false"}:
        raise ValueError("invalid ordinary registered module qualification mode")
    external = os.environ.get("REGISTERED_SEMANTIC_EXTERNAL", "false")
    if external not in {"true", "false"}:
        raise ValueError("invalid external registered audit qualification mode")
    if external == "true" and (ordinary == "true" or sources):
        raise ValueError("external qualification cannot be combined with ordinary or exact-source mode")
    audits = (select_audits(tags, sources=sources, allow_external=True, root=ROOT)
              if external == "true" else select_audits(tags, sources=sources, root=ROOT))
    commands = selected_external_commands(tags, root=ROOT) if external == "true" else []
    if ordinary == "true" and (tags or len(audits) != 1 or audits[0].embedded
                                or audits[0].file.relative_to(ROOT).as_posix() != sources):
        raise ValueError("ordinary qualification requires one exact registered law-test module path")
    for audit in audits:
        print(f"REGISTERED SEMANTIC AUDIT {audit.tag or 'embedded'} {audit.file.relative_to(ROOT).as_posix()}", flush=True)
    resolve_packages()
    if ordinary == "true":
        # Qualification of the actual ordinary module, including its original
        # guards/proofs. No alternate test logic, no change to the tag gate.
        module = module_name_for_path(audits[0].file.relative_to(ROOT))
        print(f"REGISTERED ORDINARY MODULE START {module}", flush=True)
        build([module], label="registered-module-qualification", maximum_threads=1)
        build([module], stock=True, label="registered-module-qualification")
        print(f"REGISTERED ORDINARY MODULE PASS {module}", flush=True)
    else:
        run_audits(audits, root=ROOT, collect_failures=True)
        if commands:
            print(f"REGISTERED EXTERNAL AUDIT START {len(commands)}", flush=True)
            run_external_commands(commands, root=ROOT)
            print(f"REGISTERED EXTERNAL AUDIT PASS {len(commands)}", flush=True)


if __name__ == "__main__":
    main()
