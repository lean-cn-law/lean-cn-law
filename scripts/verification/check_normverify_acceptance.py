"""Require a declared article/edition range from a fresh actual NormVerify run.

The selector is an acceptance scope, not a legal registry or handwritten result.
No statute, edition or article is special-cased by this checker.
"""
import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))


def acceptance_errors(report, law, edition, first, last):
    if first <= 0 or last < first:
        raise ValueError("Invalid numbered article range")
    if report.get("schema") != 1 or report.get("selection") != "discovered":
        raise ValueError("Acceptance requires a full discovered machine report")
    rows = report.get("articles", [])
    errors = []
    for number in range(first, last + 1):
        found = [r for r in rows if (r.get("law"), r.get("edition"), r.get("article"), r.get("suffix")) ==
                 (law, edition, number, 0)]
        if len(found) != 1:
            errors.append({"article": number, "reason": "missing or ambiguous machine result"})
        elif (found[0].get("status") != "complete" or not found[0].get("currentSnapshot") or
              found[0].get("approvedDeferrals")):
            errors.append({"article": number, "reason": "scope remains incomplete",
                           "status": found[0].get("status"),
                           "mapped": found[0].get("mapped"), "material": found[0].get("material"),
                           "extracted": found[0].get("extracted")})
    return errors


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--report", type=Path, required=True)
    p.add_argument("--law", required=True)
    p.add_argument("--edition", required=True)
    p.add_argument("--first", type=int, required=True)
    p.add_argument("--last", type=int, required=True)
    args = p.parse_args()
    from generation.build_norm_verify import conclusions_fresh
    if not conclusions_fresh(args.report):
        p.error("Machine report is stale; rerun the independent NormVerify report")
    report = json.loads(args.report.read_text(encoding="utf-8"))
    errors = acceptance_errors(report, args.law, args.edition, args.first, args.last)
    for row in errors:
        print("ERROR [declared NormVerify acceptance] " + json.dumps(row, ensure_ascii=False))
    if errors:
        raise SystemExit(f"Declared scope incomplete: {len(errors)} article(s)")
    print(f"Declared scope passed: {args.last - args.first + 1} article(s); selected projections, not all legal judgments")


if __name__ == "__main__":
    main()
