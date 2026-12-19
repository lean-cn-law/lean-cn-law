"""Render selected exact paragraph evidence from the pinned Constitution corpus."""
import argparse
import json
import re
from collections import defaultdict
from pathlib import Path

from reconstruct import article_evidence

OUTPUT = Path(__file__).resolve().parents[2] / "CnLaw/Generated/Constitution/RetainedParagraphs.lean"


def plain_sentences(text):
    segments = text.split("。")
    plain = (segments[-1] == "" and all(segments[:-1]) and
             not any(token in text for token in ("！", "？", "“", "”", "「", "」")))
    return [body + "。" for body in segments[:-1]] if plain else []


_ITEM_HEADING = re.compile(r"^[（(][〇零一二三四五六七八九十百两0-9]+[）)]")


def _addressable_editions(article):
    rows = article_evidence(article)["editions"]
    for row in rows:
        paragraphs = row["paragraphs"] or []
        items = [text for text in paragraphs if _ITEM_HEADING.match(text.lstrip())]
        if not items:
            continue
        # The archive stores Art. 30's three printed items as lines. They are
        # source segments of the first paragraph, not its own legal paragraphs.
        expected = ["（一）", "（二）", "（三）"]
        if (article == 30 and len(paragraphs) == 6 and len(items) == 3 and
                paragraphs[0].endswith("如下：") and
                all(part.startswith(mark) for part, mark in zip(paragraphs[1:4], expected)) and
                [part[-1:] for part in paragraphs[1:4]] == ["；", "；", "。"]):
            row["paragraphs"] = ["".join(paragraphs[:4]), *paragraphs[4:]]
        else:
            raise ValueError(
                f"article {article} has printed items in {row['edition']}; "
                "the paragraph-only renderer cannot derive item addresses"
            )
    return rows


def render(addresses, articles=()):
    """Keep one quotation per distinct body; all matching edition keys are explicit."""
    by_address = defaultdict(list)
    complete = sorted(set(articles))
    grouped = defaultdict(list)
    addresses = sorted(set(addresses))
    editions_by_article = {a: _addressable_editions(a) for a in sorted(set(complete) | {a for a, _ in addresses})}
    for article, paragraph in addresses:
        if paragraph <= 0:
            raise ValueError("paragraph must be positive")
        if article in complete:
            continue
        for row in editions_by_article[article]:
            paragraphs = row["paragraphs"] or []
            if len(paragraphs) < paragraph:
                raise ValueError(f"article {article}, paragraph {paragraph} absent in {row['edition']}")
            grouped[article, paragraph, paragraphs[paragraph - 1]].append(row["edition"])
    for article in complete:
        for row in editions_by_article[article]:
            if not row["paragraphs"]:
                raise ValueError(f"article {article} absent in {row['edition']}")
            for paragraph, text in enumerate(row["paragraphs"], 1):
                grouped[article, paragraph, text].append(row["edition"])
    # Sort addresses, preserving archive order for variants at the same address.
    for (article, paragraph, text), editions in sorted(grouped.items(), key=lambda item: item[0][:2]):
        keys = json.dumps(editions, ensure_ascii=False)
        quotation = json.dumps(text, ensure_ascii=False)
        sentences = json.dumps(plain_sentences(text), ensure_ascii=False)
        by_address[article, paragraph].append(f"({keys}, {quotation}, {sentences})")
    # Precompute unique sentence locations from full archived editions. The
    # Lean proof only checks the six (or fewer) sentence keys and matching
    # location rows, rather than traversing every archived paragraph per use.
    located = defaultdict(lambda: defaultdict(list))
    for article in complete:
        for row in editions_by_article[article]:
            sentences = [plain_sentences(body) for body in row["paragraphs"]]
            if not all(sentences):
                continue
            positions = defaultdict(list)
            for para, phrases in enumerate(sentences, 1):
                for phrase in phrases:
                    positions[phrase].append(para)
            for phrase, paragraphs in positions.items():
                if len(paragraphs) == 1:
                    located[article, phrase][paragraphs[0]].append(row["edition"])
    entries = defaultdict(list)
    for (article, phrase), locations in located.items():
        rows = ", ".join(f"({json.dumps(editions)}, {json.dumps(str(para))})" for para, editions in locations.items())
        entries[article].append(f"({json.dumps(phrase, ensure_ascii=False)}, [{rows}])")
    body = "\n".join(
        f"  | {article}, {para} => [" + ",\n      ".join(cases) + "]"
        for (article, para), cases in by_address.items())
    sentence_index = ",\n".join(
        f"  (.ordinary {a}, [" + ",\n    ".join(sentences) + "])"
        for a, sentences in entries.items()
    )
    return f'''-- Generated from manifest-checked fixed texts and amendments.
import CnLaw.Kernel.LawSource

namespace CnLaw.Generated.Constitution.RetainedParagraphs

private def rowsAt : Nat → Nat → List (List String × String × List String)
{body}
  | _, _ => []

/-- AI: Exact sentence addresses generated from the pinned article bodies. -/
def sentenceIndex : CnLaw.LawSource.PrintedSentenceIndex :=
  ⟨"cn_01_001", [
{sentence_index}
]⟩

/-- Select the actual source paragraph of this instrument and edition.
Ambiguous, missing or foreign evidence does not supply a quotation. -/
def sourceAt? (edition : CnLaw.Edition.Reference) (article paragraph : Nat) :
    Option CnLaw.LawSource.SourceText :=
  if edition.instrument != "cn_01_001" then none else
    match (rowsAt article paragraph).filter (fun (keys, _, _) => keys.contains edition.key) with
    | [(_, quote, _)] =>
      some (CnLaw.LawSource.SourceText.inEdition edition (.ordinary article) (toString paragraph) quote)
    | _ => none

/-- Select a nonempty sentence in a pinned, unquoted, full-stop-delimited
paragraph. The index is zero-based and never changes the provision locator;
other sentence delimiters require independently registered source boundaries. -/
def fullStopSentenceAt? (edition : CnLaw.Edition.Reference) (article paragraph sentence : Nat) :
    Option CnLaw.LawSource.SourceText := do
  if edition.instrument != "cn_01_001" then none else
    match (rowsAt article paragraph).filter (fun (keys, _, _) => keys.contains edition.key) with
    | [(_, _, sentences)] =>
      sentences[sentence]?.map (CnLaw.LawSource.SourceText.inEdition edition
        (.ordinary article) (toString paragraph))
    | _ => none

/-- An exact complete sentence can identify a renumbered paragraph only within
an independently supplied full article of the requested edition. Multiple
occurrences, omitted coverage, or unrecognized sentence boundaries fail closed. -/
def uniqueSentenceSource? :=
  sentenceIndex.find?

end CnLaw.Generated.Constitution.RetainedParagraphs

/-- Indexed sources for the matching article edition namespace. -/
abbrev CnLaw.Semantics.Constitution.articleSentenceIndex :=
  CnLaw.Generated.Constitution.RetainedParagraphs.sentenceIndex
'''


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("addresses", nargs="*", help="article:paragraph")
    parser.add_argument("--article", action="append", type=int, default=[],
                        help="include all paragraphs as printed in each archived edition")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if not args.addresses and not args.article:
        parser.error("give at least one paragraph address or complete article")
    try:
        text = render([tuple(map(int, addr.split(":"))) for addr in args.addresses], args.article)
    except (ValueError, TypeError) as error:
        parser.error(str(error))
    if args.check:
        if OUTPUT.read_text(encoding="utf-8") != text:
            parser.error("generated evidence is stale")
    else:
        OUTPUT.write_text(text, encoding="utf-8")
