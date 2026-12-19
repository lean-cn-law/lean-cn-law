"""AI: Compare every retained sentence with the independently registered constitution text."""
from collections import defaultdict
from datetime import date
import json
from pathlib import Path
import re
import sys

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO / "corpus" / "constitution-history"))
from reconstruct import EDITION_DATES, editions, source  # noqa: E402


def article_paragraphs(text):
    matches = re.findall(r"^第一条[ \t\u3000]*(.*?)\n(.*?)^第二条[ \t\u3000]*",
                         text, flags=re.MULTILINE | re.DOTALL)
    if len(matches) != 1:
        raise ValueError("Expected one independently located Article 1")
    first, rest = matches[0]
    return [first.strip(), *(line.strip() for line in rest.splitlines() if line.strip())]


def check(rows):
    replayed = editions()
    actual = defaultdict(list)
    for row in rows:
        if row.get("registration") != "registered" or row.get("pendingTitle") is not None:
            raise ValueError("Pending or unverified source cannot match the registered Article 1")
        if row["article"] != "1" or row["law"] != rows[0]["law"]:
            raise ValueError("Unexpected provision in the Article 1 export")
        actual[(row["edition"], int(row["paragraph"]))].append(row["quotation"])
    for year, day in EDITION_DATES.items():
        if year < 1982:
            continue
        iso = date(day // 10000, day // 100 % 100, day % 100).isoformat()
        text = replayed[year] if year in replayed else source("edition", year)
        for paragraph, expected in enumerate(article_paragraphs(text), 1):
            key = (iso, paragraph)
            quotations = actual.pop(key, [])
            if not quotations or "".join(quotations) != expected:
                raise ValueError(f"{iso} paragraph {paragraph}: compiled text differs from the registered text")
    if actual:
        raise ValueError(f"Unexpected versions or paragraphs: {sorted(actual)}")


if __name__ == "__main__":
    data = json.loads(Path(sys.argv[1]).read_text(encoding="utf-8-sig"))
    check(data)
    print(f"Matched {len(data)} sentences to their registered paragraphs across all retained editions.")
