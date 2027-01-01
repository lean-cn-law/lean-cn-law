"""Check formal sentence addresses against each registered independent archive."""
from __future__ import annotations

import argparse
from collections import defaultdict
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))


def verify_positions(rows, projects, archive) -> tuple[int, int]:
    formal = defaultdict(dict)
    formal_items = {}
    formal_item_sources = {}
    expected_item_sources = defaultdict(dict)
    for row in rows:
        key = row["article"], row["edition"], row["paragraph"]
        ordinal = row["ordinal"]
        if ordinal in formal[key]:
            raise ValueError(f"Duplicate declared sentence address {key}[{ordinal}]")
        formal[key][ordinal] = row["quotation"]
        if "item_groups" in row:
            formal_items[key, ordinal] = row["item_groups"]
        if row.get("item_sources"):
            formal_item_sources[key, ordinal] = row["item_sources"]

    expected = set()
    for article in projects:
        for edition in archive(article):
            for paragraph in edition["paragraphs"]:
                key = article, edition["edition"], paragraph["address"]
                if key in expected:
                    raise ValueError(f"Duplicate archive paragraph address {key}")
                expected.add(key)
                sentences = paragraph["sentences"]
                if not sentences:
                    raise ValueError(f"No independent sentence boundaries registered for {key}")
                wanted = dict(enumerate(sentences, start=1))
                actual = formal.get(key, {})
                if actual != wanted:
                    positions = sorted(set(actual) | set(wanted))
                    mismatches = [number for number in positions if actual.get(number) != wanted.get(number)]
                    raise ValueError(f"Source mismatch at {key}, sentence positions {mismatches}")
            for group in edition.get("numbered_groups", ()):
                key = (article, edition["edition"], group["paragraph"])
                sentence = key, group["sentence"]
                items = group["items"]
                groups = formal_items.get(sentence, [])
                if groups.count(items) != 1:
                    raise ValueError(f"Numbered items at {sentence} do not match a unique formal child group")
                parent = group.get("path", [])
                for number, text in enumerate(items, 1):
                    item_path = (*parent, number)
                    if item_path in expected_item_sources[sentence]:
                        raise ValueError(f"Duplicate archive item address at {sentence}{item_path}")
                    expected_item_sources[sentence][item_path] = text
    for sentence in formal_item_sources.keys() | expected_item_sources.keys():
        items = formal_item_sources.get(sentence, [])
        actual = {tuple(path): text for path, text in items}
        if len(actual) != len(items) or actual != expected_item_sources.get(sentence, {}):
            raise ValueError(f"Declared item addresses at {sentence} do not match the archive")
    if extra := set(formal) - expected:
        raise ValueError(f"Unexpected formal sentence parents: {sorted(extra)}")
    return len(formal), len(rows)


def main(argv: list[str] | None = None) -> int:
    """Use the same compiled native history gate as Core, including independent items."""
    from verification.generate_constitution_historical_corpus import archive_presence, editions
    from verification.verify import verify_constitution_history
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--law", help="registered independent law")
    parser.add_argument("--article", action="append", help="require a printed article in the authenticated corpus")
    args = parser.parse_args(argv)
    # Full history checks cross-article references. A requested article is
    # a required selection, not permission to omit the other source checks.
    # The historical provider is registered to this instrument; the
    # current archive generator owns this identity.
    import json
    instruments = {row["law_id"] for row in json.loads((ROOT/"corpus/manifest.json").read_text("utf8"))["archived_texts"]
                   if Path(row["local_file"]).parent.as_posix() == "corpus/constitution-history"}
    if len(instruments) != 1 or args.law is not None and args.law not in instruments:
        parser.error("no independently registered historical archive for requested law")
    if args.article:
        available = {str(n) for n in archive_presence(editions())} | {"0","body"}
        if not set(args.article) <= available:
            parser.error("requested article is absent from the independent archive")
    verify_constitution_history()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
