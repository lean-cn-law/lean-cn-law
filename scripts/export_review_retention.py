"""Export explicit retained case groups from compiled Semantics declarations."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from export_review_comparison_examples import ROOT


def export_retention(root=ROOT):
    modules = sorted(".".join(p.relative_to(root).with_suffix("").parts)
                     for p in (root / "CnLaw/Semantics").rglob("*.lean")
                     if "legal_versioned_model" in p.read_text(encoding="utf-8"))
    subprocess.run(["lake", "build", "+CnLawNormVerify.ReviewExport", *("+" + m for m in modules)],
                   cwd=root, check=True)
    with tempfile.TemporaryDirectory() as temp:
        driver = Path(temp) / "Retention.lean"
        names = ", ".join("`" + m for m in modules)
        driver.write_text("import CnLawNormVerify.ReviewExport\n" +
                          "".join(f"import {m}\n" for m in modules) +
                          f"#eval exportReviewRetention #[{names}]\n", encoding="utf-8")
        result = subprocess.run(["lake", "env", "lean", str(driver)], cwd=root, capture_output=True, check=True)
    prefix = "REVIEW RETENTION "
    return [json.loads(line[len(prefix):]) for line in result.stdout.decode().splitlines() if line.startswith(prefix)]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    rows = export_retention()
    if not rows:
        parser.error("No compiled retention data exported")
    args.output.write_text(json.dumps(rows, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n",
                           encoding="utf-8", newline="\n")
