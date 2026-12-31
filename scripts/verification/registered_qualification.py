"""Reviewed exact manual registered Lean audit qualification, not required CI."""
from pathlib import Path
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from verification.history_qualification import require_reviewed_source
from verification.partition_trial import resolve_packages
from verification.embedded_article_tests import discover_embedded_suite
from verification.check_architecture_imports import module_roles
from sync_registry import is_semantics_test
from verification.run_registered_audits import Audit, external_commands, law_test_audit, registered_audits, run_audits


def select_audits(value: str, *, sources: str = "", root: Path = ROOT) -> list[Audit]:
    tags = value.split(",") if value else []
    paths = sources.split(",") if sources else []
    if (not all(re.fullmatch(r"[a-z0-9][a-z0-9-]{0,79}", tag) for tag in tags)
            or len(tags) != len(set(tags)) or len(paths) != len(set(paths))
            or len(tags) > 8 or not 1 <= len(tags) + len(paths) <= 12):
        raise ValueError("invalid registered Lean audit tag selection")
    tracked = set(subprocess.check_output(
        ["git", "ls-files", "-z", "--", "*.lean"],
        cwd=root, text=True, encoding="utf-8").split("\0"))
    selected = []
    seen = set()
    for tag in tags:
        if external_commands(tag, root=root):
            raise ValueError(f"external audit not supported by Lean-only qualification: {tag}")
        audits = registered_audits(tag, root=root)
        if not audits:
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
            audit = law_test_audit(source, root)
            if (audit is None or audit.tag is None or external_commands(audit.tag, root=root)
                    or registered_audits(audit.tag, root=root).count(audit) != 1):
                raise ValueError(f"invalid selected registered module: {path}")
            selected.append(audit)
        else:
            if (not module_roles(relative, source.read_text(encoding="utf-8"))[0]
                    or discover_embedded_suite(root, source) is None):
                raise ValueError(f"invalid selected embedded article: {path}")
            selected.append(Audit(source, embedded=True))
        seen.add(path)
    return selected


def main() -> None:
    require_reviewed_source(os.environ["APPROVED_SEMANTIC_SHA"], root=ROOT)
    audits = select_audits(os.environ["REGISTERED_SEMANTIC_TAGS"],
                           sources=os.environ.get("REGISTERED_SEMANTIC_SOURCES", ""), root=ROOT)
    for audit in audits:
        print(f"REGISTERED SEMANTIC AUDIT {audit.tag or 'embedded'} {audit.file.relative_to(ROOT).as_posix()}", flush=True)
    resolve_packages()
    run_audits(audits, root=ROOT, collect_failures=True)


if __name__ == "__main__":
    main()
