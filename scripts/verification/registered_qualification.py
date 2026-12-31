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
from verification.run_registered_audits import Audit, external_commands, registered_audits, run_audits


def select_audits(value: str, *, root: Path = ROOT) -> list[Audit]:
    tags = value.split(",")
    if (not all(re.fullmatch(r"[a-z0-9][a-z0-9-]{0,79}", tag) for tag in tags)
            or len(tags) != len(set(tags)) or len(tags) > 8):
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
    return selected


def main() -> None:
    require_reviewed_source(os.environ["APPROVED_SEMANTIC_SHA"], root=ROOT)
    audits = select_audits(os.environ["REGISTERED_SEMANTIC_TAGS"], root=ROOT)
    for audit in audits:
        print(f"REGISTERED SEMANTIC AUDIT {audit.tag} {audit.file.relative_to(ROOT).as_posix()}", flush=True)
    resolve_packages()
    run_audits(audits, root=ROOT)


if __name__ == "__main__":
    main()
