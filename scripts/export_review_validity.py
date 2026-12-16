"""Generate review-only validity evidence from the existing repository windows."""
import argparse
import json
from pathlib import Path

from norm_sources import CorpusIndex


def build_validity(index, family_rows):
    def identity(row):
        return (row.get("historical_edition_of") or row["id"],
                row.get("amended_date") or row["enacted_date"])

    editions = {}
    provisions = []
    for (corpus, rank, article, suffix, path), (start, ending) in index.windows.items():
        law, edition = identity(index.meta[corpus])
        end_day, reason = ending or (None, None)
        row = dict(law=law, edition=edition, firstDay=start, endDay=end_day, endReason=reason,
                   source="CnLaw/Generated/EditionHistory.lean")
        if rank == 0:
            editions[(law, edition)] = row
        elif rank == 1:
            provisions.append(dict(row, article=article, suffix=suffix, path=list(path),
                                   source="CnLaw/Generated/ValidityEvents.lean"))
    for row in family_rows:
        key = row["law"], row["edition"]
        other = editions.get(key)
        if other is not None and any(row[k] != other[k] for k in ("firstDay", "endDay", "endReason")):
            raise ValueError(f"Conflicting edition windows: {key}")
        editions[key] = row
    return {"editions": [editions[k] for k in sorted(editions)], "provisions": provisions}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean_output", type=Path, help="JSON from ExportReviewEditionValidity.lean")
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    payload = build_validity(CorpusIndex(), json.loads(args.lean_output.read_bytes()))
    args.output.write_text(json.dumps(payload, sort_keys=True, ensure_ascii=False, indent=2)+"\n",
                           encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
