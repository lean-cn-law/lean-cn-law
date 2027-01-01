"""Generate or check the independent, compressed Lean Constitution archive."""

import argparse
import collections
import hashlib
import json
import sys
from pathlib import Path

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root / "scripts"))
sys.path.insert(0, str(root / "corpus/constitution-history"))
from parsers import quotation_expr
from archive_addresses import sentence_source_evidence, body_source_evidence
from reconstruct import editions, numbered_articles, source

# Source presence is derived independently from verified physical headings,
# never from an author's current filename or an inferred renumbering map.
fixed = {
    "1982-12-04": "enacted1982",
    "1988-04-12": "amended1988",
    "1993-03-29": "amended1993",
    "1999-03-15": "amended1999",
    "2004-03-14": "amended2004",
    "2018-03-11": "amended2018",
}

def archive_presence(reconstructed):
    result = collections.defaultdict(set)
    for day in fixed:
        year = int(day[:4])
        text = reconstructed[year] if year in reconstructed else source("edition", year)
        for number in numbered_articles(text):
            result[number].add(day)
    return dict(result)


def numbered_ranges(row, sentences):
    """Exact character ranges from independent printed groups, not author nodes."""
    by_sentence = {(p,n):q for p,n,q in sentences}
    ranges = {}
    for group in row.get("numbered_groups", ()):
        p,n = group["paragraph"],group["sentence"]
        quote = by_sentence.get((p,n))
        path = group.get("path", [])
        items = group["items"]
        if not quote or not items or any(not isinstance(t,str) or not t for t in items) or any(
                type(i) is not int or i <= 0 for i in path):
            raise ValueError("invalid independently printed item group")
        # Unique ordered, non-overlapping occurrence assignment, including
        # punctuation/spacing between independently printed members.
        def spans(reverse):
            bound = len(quote) if reverse else 0
            result = []
            for item in reversed(items) if reverse else items:
                first = quote.rfind(item,0,bound) if reverse else quote.find(item,bound)
                if first < 0:
                    raise ValueError("printed item absent from its actual sentence")
                stop = first + len(item)
                result.append((first,stop))
                bound = first if reverse else stop
            return list(reversed(result)) if reverse else result
        actual = spans(False)
        if actual != spans(True):
            raise ValueError("printed item group not unique in its actual sentence")
        for number,(first,stop) in enumerate(actual,1):
            address = (p,n,(*path,number))
            if address in ranges:
                raise ValueError("duplicate independently printed item address")
            ranges[address] = (first,stop)
    return tuple((p,n,path,first,stop) for (p,n,path),(first,stop) in ranges.items())


def encode_address(number, expected, rows, totals, *, share_rows=False, item_ranges=None):
    """Encode one real source identity using the same strict archive checks."""
    records = collections.defaultdict(list)
    seen_editions = set()
    actual_presence = set()
    for row in rows:
        day = row["edition"]
        if day not in fixed:
            continue
        if day in seen_editions:
            raise ValueError(f"Duplicate archive edition for printed article {number}: {day}")
        seen_editions.add(day)
        present = row["present"]
        if type(present) is not bool or present != (day in expected):
            raise ValueError(f"Archive presence mismatch for printed article {number}: {day}")
        if not present:
            if row["paragraphs"] or row.get("numbered_groups"):
                raise ValueError(f"Absent printed article has source rows: {number} {day}")
            continue
        actual_presence.add(day)
        paragraphs = row["paragraphs"]
        if not paragraphs or any(not paragraph["sentences"] for paragraph in paragraphs):
            raise ValueError(f"Incomplete sentence rows for printed article {number}: {day}")
        labels = [paragraph["address"] for paragraph in paragraphs]
        if labels != [str(i) for i in range(1, len(paragraphs) + 1)]:
            raise ValueError(f"Invalid paragraph addresses for printed article {number}: {day}")
        sentences = tuple(
            (paragraph["address"], i + 1, quotation)
            for paragraph in paragraphs
            for i, quotation in enumerate(paragraph["sentences"])
        )
        if any(not quotation for _, _, quotation in sentences):
            raise ValueError(f"Empty quotation for printed article {number}: {day}")
        if item_ranges is not None:
            ranges = numbered_ranges(row,sentences)
            if ranges:
                item_ranges[number,ranges].append(fixed[day])
        records[sentences].append(fixed[day])
        totals["sourceRows"] += len(sentences)
    if seen_editions != set(fixed) or actual_presence != expected:
        raise ValueError(f"Incomplete archive presence for printed article {number}")
    if share_rows:
        # A long body can change one sentence while retaining all the others.
        # Share identical source rows by their exact edition membership.
        memberships = collections.defaultdict(set)
        for sentences, active_editions in records.items():
            for sentence in sentences:
                memberships[sentence].update(active_editions)
        grouped = collections.defaultdict(list)
        for sentence, membership in memberships.items():
            key = tuple(edition for edition in fixed.values() if edition in membership)
            grouped[key].append(sentence)
        records = {tuple(sentences): list(membership)
                   for membership, sentences in grouped.items()}
    groups = []
    for sentences, active_editions in records.items():
        terms = [
            f'⟨{int(paragraph)},{ordinal},{quotation_expr(quotation)}⟩'
            for paragraph, ordinal, quotation in sentences
        ]
        groups.append(f'([{",".join("." + e for e in active_editions)}],[{",".join(terms)}])')
        totals["distinctRows"] += len(sentences)
    return f'[{",".join(groups)}]'


def collect_rows(presence, reader=sentence_source_evidence, *, item_ranges=None):
    """Strict archive rows for each printed address and its actual editions."""
    lines = []
    totals = collections.Counter()
    for number, expected in sorted(presence.items()):
        groups = encode_address(number, expected, reader(number), totals, item_ranges=item_ranges)
        lines.append(f'  | {number} => {groups}')
        totals["articles"] += 1
    return lines, totals


def collect_body():
    totals = collections.Counter()
    groups = encode_address("body", set(fixed), body_source_evidence(), totals, share_rows=True)
    return groups, totals


def archive_metadata(reconstructed):
    manifest = json.loads((root / "corpus/manifest.json").read_text(encoding="utf-8"))["archived_texts"]
    meta = []
    for day, edition in fixed.items():
        year = day[:4]
        archived = next(
            (row for row in manifest
             if row["edition"] == day and row.get("local_file", "").endswith(f"edition-{year}.txt")),
            None,
        )
        if archived:
            digest = hashlib.sha256((root / archived["local_file"]).read_bytes()).hexdigest()
            if digest != archived["sha256"]:
                raise ValueError(f"Archive digest mismatch: {day}")
            snapshot = f"edition-{year}"
        else:
            digest = hashlib.sha256(reconstructed[int(year)].encode()).hexdigest()
            snapshot = f"reconstructed-{year}"
        meta.append(f'  | .{edition} => some (⟨"cn_01_001","{day}"⟩,"{snapshot}","{digest}")')
    return meta

head='''-- Generated by scripts/verification/generate_constitution_historical_corpus.py.
import CnLaw.Kernel.Syntax.Source.Corpus
import CnLaw.Semantics.Constitution.Editions

/-! Independent compressed source data (pinned editions and deterministic
amendment replays). This module supplies no author models or query logic. -/
namespace CnLaw.Generated.Corpus.Constitution
open CnLaw CnLaw.Syntax.Static.Corpus
open CnLaw.Semantics.Constitution

def metadata : Edition → Option (CnLaw.Edition.Reference × String × String)
'''
common=r'''
  | _ => none

private def rows : Nat → List (List Edition × List CorpusRow)
'''
body=r'''
  | 0 => __BODY_ROWS__
  | _ => []

def archive : CorpusData Edition where
  editions := [__EDITIONS__]
  documents := [__DOCUMENTS__]
  metadata := metadata
  rows := fun number =>
    if number.extension == .plain then some (rows number.base) else none

/-- Independent character ranges of printed item addresses. The sentence
quotation in archive is still the sole independently pinned text. -/
def numberedItemRanges (edition : Edition) (article : ArticleId) :
    List (LawSource.ArticlePosition × Nat × Nat) :=
__ITEM_RANGES__
  []

end CnLaw.Generated.Corpus.Constitution
'''


test_body = r'''-- @audit-support
-- Generated by scripts/verification/generate_constitution_historical_corpus.py.
import CnLaw.Kernel.Syntax.Tree.Audit
import CnLaw.Kernel.Syntax.Tree.Operations
import CnLaw.Kernel.Syntax.Tree.Powers
import CnLaw.Kernel.Syntax.Tree.Threshold
import CnLaw.Generated.Corpus.Constitution

namespace CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
open CnLaw CnLaw.Syntax.Static

abbrev archive := CnLaw.Generated.Corpus.Constitution.archive
abbrev supportedEditions := archive.editions
abbrev metadata := archive.metadata
abbrev indexed := Corpus.indexed archive
abbrev registryFor := Corpus.registryFor archive articlePreparedWindows.referenceFor?
abbrev pin := Corpus.pin archive
abbrev corpus := Corpus.corpus archive

/-- For source-only comparisons with an independent national extraction.
Each selected sentence must agree with the pinned archive at its actual
location; the returned text is therefore checked, not read from the tree
without verifying the source. This is a test helper, not a production history. -/
private def checkedSitesIn (db : Registry Edition) (article : Article Edition Label Bindings)
    (e : Edition) (verify : Site → Index Label Bindings → Bool) : Option (List Site) := do
  let (ref,_,_) ← metadata e
  let sources ← indexed article e
  sources.mapM fun independent => do
    let chosen ← (select db independent.identity (.unique e ref)).toOption
    guard (chosen.record.site == independent &&
      chosen.record.tree.index.text == independent.source.quotation &&
      verify independent chosen.record.tree.index)
    return independent

/-- Check only the selected edition, without materializing the historical corpus. -/
def checkedSitesAt (articles : List (Article Edition Label Bindings))
    (article : Article Edition Label Bindings) (e : Edition)
    (verify : Site → Index Label Bindings → Bool := fun _ _ => true) : Option (List Site) := do
  let db ← (registryFor articles).toOption
  checkedSitesIn db article e verify

/-- Check all supported editions with one registry, reusing the single-edition check. -/
def checkedSites (articles : List (Article Edition Label Bindings))
    (article : Article Edition Label Bindings)
    (verify : Site → Index Label Bindings → Bool := fun _ _ => true) : Option (List Site) := do
  let db ← (registryFor articles).toOption
  let editions ← supportedEditions.mapM fun e => checkedSitesIn db article e verify
  return editions.flatten

/-- Direct child spellings of each occurrence in the selected source index.
Offsets are character offsets, not bytes. Missing child IDs abort the check. -/
def childSpellings (index : Index Label Bindings) : Option (List (List String)) :=
  let characters := index.text.toList.toArray
  index.nodes.toList.mapM fun node =>
    node.children.mapM fun child => do
      let occurrence ← index.nodes[child]?
      guard (occurrence.first ≤ occurrence.stop && occurrence.stop ≤ characters.size)
      return String.ofList (characters.extract occurrence.first occurrence.stop).toList

end CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
'''
def render():
    reconstructed = editions()
    meta = archive_metadata(reconstructed)
    presence = archive_presence(reconstructed)
    item_ranges = collections.defaultdict(list)
    lines, totals = collect_rows(presence, item_ranges=item_ranges)
    ranges = []
    for (article,items),active in sorted(item_ranges.items()):
        members = ",".join(f'(.sentence "{p}" {n} [{",".join(map(str,path))}],{first},{stop})'
                           for p,n,path,first,stop in items)
        ranges.append(f'  if article == .ordinary {article} && [{",".join("."+e for e in active)}].contains edition then [{members}] else')
    unnumbered, body_totals = collect_body()
    totals["bodySourceRows"] = body_totals["sourceRows"]
    totals["bodyDistinctRows"] = body_totals["distinctRows"]
    assert body.count("__BODY_ROWS__") == 1
    return (head + "\n".join(meta) + common + "\n".join(lines) +
            body.replace("__BODY_ROWS__", unnumbered)
                .replace("__ITEM_RANGES__", "\n".join(ranges))
                .replace("__EDITIONS__", ",".join("." + e for e in fixed.values()))
                .replace("__DOCUMENTS__", ",".join(f"ArticleId.ordinary {n}" for n in [0, *sorted(presence)]))).encode("utf-8"), totals


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate the archive and test helpers")
    args = parser.parse_args(argv)
    fixture = root / "CnLaw/Semantics/Constitution/Tests/Sources/HistoricalCorpus.lean"
    generated, totals = render()
    archive = root / "CnLaw/Generated/Corpus/Constitution.lean"
    if args.write:
        archive.parent.mkdir(parents=True, exist_ok=True)
    for path, data in [(archive, generated), (fixture, test_body.encode("utf-8"))]:
        if args.write:
            path.write_bytes(data)
        elif not path.exists() or path.read_bytes() != data:
            raise SystemExit(f"{path.name} is out of date; regenerate with --write")
    print(dict(totals), "bytes",len(generated),"SHA256",hashlib.sha256(generated).hexdigest())


if __name__ == "__main__":
    main()
