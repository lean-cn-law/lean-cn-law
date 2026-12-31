"""Reviewed exact manual native-history qualification, not a replacement for Core CI."""
from pathlib import Path
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from verification.constitution_history_audit import build_targets
from verification.partition_trial import build, resolve_packages
from verification.verify import verify_constitution_history
from verification.run_registered_audits import registered_audits, run_audits


def require_reviewed_source(sha: str, *, root: Path = ROOT) -> None:
    if (not re.fullmatch(r"[0-9a-f]{40}", sha) or
            os.environ.get("GITHUB_REPOSITORY") != "lean-cn-law/lean-cn-law" or
            os.environ.get("GITHUB_EVENT_NAME") != "workflow_dispatch" or
            sha != os.environ.get("GITHUB_SHA") or
            subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip() != sha or
            subprocess.check_output(["git", "status", "--porcelain", "--untracked-files=no"],
                                    cwd=root, text=True).strip()):
        raise ValueError("qualification requires the reviewed current official Git commit")


def main() -> None:
    require_reviewed_source(os.environ["APPROVED_HISTORY_SHA"], root=ROOT)
    subprocess.run([sys.executable, "scripts/verification/generate_constitution_historical_corpus.py"], cwd=ROOT, check=True)
    targets = build_targets(ROOT)
    resolve_packages()
    build(targets, label="history-qualification", maximum_threads=2)
    build(targets, stock=True, label="history-qualification")
    verify_constitution_history()
    # Existing registered native-source regression, not a legal model in CI.
    audits = registered_audits("supervisory-source-geometry", root=ROOT)
    if not audits:
        raise ValueError("missing registered supervisory source-geometry audit")
    run_audits(audits, root=ROOT)


if __name__ == "__main__":
    main()
