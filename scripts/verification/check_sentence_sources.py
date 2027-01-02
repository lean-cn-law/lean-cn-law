"""Check formal sentence addresses against each registered independent archive."""
from __future__ import annotations

import argparse
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))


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
