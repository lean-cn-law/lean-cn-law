"""Generate or check the independent, compressed Lean Constitution archive."""

import argparse
import collections
import hashlib
import json
import sys
from pathlib import Path

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root / "corpus/constitution-history"))
from archive_addresses import sentence_source_evidence, body_source_evidence
from reconstruct import editions, numbered_articles, source

def quotation_expr(text: str) -> str:
    """Bound kernel UTF-8 conversion work without changing the source text.

    Lean reduces a string literal by repeatedly pushing bytes. Short literal
    chunks avoid quadratic intermediate terms in closed source proofs.
    """
    chunks = [text[i:i + 12] for i in range(0, len(text), 12)]
    return " ++ ".join(json.dumps(s, ensure_ascii=False) for s in chunks) or '""'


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


def encode_address(number, expected, rows, totals, *, share_rows=False):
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


def collect_rows(presence, reader=sentence_source_evidence):
    """Strict archive rows for each printed address and its actual editions."""
    lines = []
    totals = collections.Counter()
    for number, expected in sorted(presence.items()):
        groups = encode_address(number, expected, reader(number), totals)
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
import CnLaw.Kernel.Syntax.Tree.Audit
import CnLaw.Kernel.Syntax.Tree.Operations
import CnLaw.Kernel.Syntax.Tree.Powers
import CnLaw.Kernel.Syntax.Tree.Threshold
import CnLaw.Semantics.Constitution.EditionRegistry

/-! Independent Constitution archive. Text is extracted from the
three pinned complete editions plus the three deterministic amendment replays;
identical printed sentence rows are shared across editions. No author model or
query supplies the quotation. The binder checks exact printed source geometry. -/
namespace CnLaw.Semantics.Constitution.History
open CnLaw CnLaw.Syntax.Static

structure CorpusRow where
  paragraph : Nat
  sentence : Nat
  quotation : String

def metadata : Edition → Option (CnLaw.Edition.Reference × String × String)
'''
common=r'''
  | _ => none

private def rows : Nat → List (List Edition × List CorpusRow)
'''
body=r'''
  | _ => []

/-- Unnumbered preamble source: distinct from all positive printed numbers. -/
private def bodyRows : List (List Edition × List CorpusRow) :=
  __BODY_ROWS__

def supportedEditions : List Edition :=
  [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018]

def indexed (article : Article Edition Label Bindings) (e : Edition) :
    Option (List Site) := do
  let (ref,snapshot,digest) ← metadata e
  let i ← article.domain.ordinal? e
  if !article.scope.contains i then return []
  let active := article.sentences.filter fun s => s.scope.contains i
  let first ← active.head?
  let [(_,number)] := first.numbers.filter (fun w => w.1.contains i) | none
  let sourceGroups : List (List Edition × List CorpusRow) ←
    if number == ArticleId.body then some bodyRows
    else if number.extension == .plain && number.base != 0 then some (rows number.base)
    else none
  let sourceRows := (sourceGroups.filter (fun w => w.1.contains e)).flatMap (·.2)
  guard (!sourceRows.isEmpty && active.length == sourceRows.length)
  -- Declaration order may group related historical clauses. Match the
  -- printed paragraph first; within a paragraph an explicit sentence
  -- ordinal takes precedence, otherwise retain local declaration order.
  let located ← active.mapM fun sentence => do
    let [(_,actualNumber)] := sentence.numbers.filter (fun w => w.1.contains i) | none
    guard (actualNumber == number)
    let [(_,address)] := sentence.addresses.filter (fun w => w.1.contains i) | none
    let label ← match address with
      | .paragraph label => some label
      | .sentence label _ nodes => if nodes.isEmpty then some label else none
      | .article => some "1"
    return (sentence,address,label)
  let bindings ← located.zipIdx.mapM fun ((sentence,address,label),j) => do
    let localOrdinal := ((located.take j).filter (fun row => row.2.2 == label)).length + 1
    let ordinal ← match address with
      | .paragraph _ => some localOrdinal
      | .sentence _ position _ => some position
      | .article => if sourceRows.length == 1 then some 1 else none
    let [row] := sourceRows.filter (fun row => toString row.paragraph == label && row.sentence == ordinal) | none
    let para := row.paragraph
    let id := article.key sentence.owner
    let site : Site := ⟨id,⟨snapshot,digest,number,[para,ordinal]⟩,address,
      LawSource.SourceText.inEdition ref number address.key row.quotation⟩
    return (site,(label,ordinal))
  guard ((bindings.map (·.2)).eraseDups.length == sourceRows.length)
  return bindings.map (·.1)

private abbrev Input := Article Edition Label Bindings

private def lookupSite (article : Input) (id : ProvisionId) (e : Edition) : Option Site := do
  let [site] := (← indexed article e).filter (·.identity == id) | none
  return site

def pin (articles : List Input) (id : ProvisionId) (e : Edition) : Option Site := do
  let [article] := articles.filter fun a => a.sentences.any (fun s => a.key s.owner == id) | none
  lookupSite article id e

private def readCorpus (resolve : ProvisionId → Edition → Option Site)
    (id : ProvisionId) (ref : CnLaw.Edition.Reference) : Option Site := do
  let [e] := supportedEditions.filter (fun e => (metadata e).map (·.1) == some ref) | none
  resolve id e

def corpus (articles : List Input) := readCorpus (pin articles)

-- Actual owner entries retain the declaring article. The list is local to an
-- article; only the shared checked map is carried between articles.
private abbrev OwnerRow := ProvisionId × Input
private def ownerRows (article : Input) : List OwnerRow :=
  article.sentences.map fun sentence => (article.key sentence.owner, article)

/-- Proof-only flat owner roster, not called by ownerIndex. -/
def ownerEntries (articles : List Input) : List OwnerRow :=
  articles.flatMap ownerRows

/-- Actual source membership implies membership in the proof roster. -/
theorem memOwnerEntries (articles : List Input) (article : Input) (sentence : Sentence Label Bindings)
    (articleMem : article ∈ articles) (sentenceMem : sentence ∈ article.sentences) :
    (article.key sentence.owner,article) ∈ ownerEntries articles := by
  exact List.mem_flatMap.mpr ⟨article,articleMem,List.mem_map.mpr ⟨sentence,sentenceMem,rfl⟩⟩

def ownerIndex (articles : List Input) :
    Except Failure (Std.TreeMap String OwnerRow) :=
  checkedIndexGroups (·.1.key) ownerRows {} articles

private theorem ownerRow_nonempty (articles : List Input) (row : OwnerRow)
    (member : row ∈ (ownerEntries articles)) : ¬ row.1.key.isEmpty := by
  obtain ⟨article, _, rowMem⟩ := List.mem_flatMap.mp member
  obtain ⟨sentence, _, eqRow⟩ := List.mem_map.mp rowMem
  rw [← eqRow]
  exact article.key_nonempty sentence.owner

private theorem ownerIndex_complete (articles : List Input)
    (unique : ((ownerEntries articles).map (·.1.key)).Nodup) :
    ∃ owners, ownerIndex articles = .ok owners ∧
      ∀ row ∈ (ownerEntries articles), owners[row.1.key]? = some row := by
  obtain ⟨owners, built⟩ := checkedIndex_complete (·.1.key) (ownerEntries articles)
    {} unique (ownerRow_nonempty articles) (fun _ _ => Std.TreeMap.getElem?_emptyc)
  refine ⟨owners, ?_, ?_⟩
  · simpa [ownerIndex, checkedIndexGroups_flatMap, ownerEntries] using built
  · intro row member
    exact checkedIndex_lookupNew (·.1.key) _ built member

/-- The actual indexed corpus reads the declared article, not a same-spelling
term or an arbitrary source from another historical edition. -/
def ownerPin (owners : Std.TreeMap String OwnerRow) (id : ProvisionId) (e : Edition) :
    Option Site := do
  let (_, article) ← owners[id.key]?
  lookupSite article id e

private theorem ownerPin_exact {owners : Std.TreeMap String OwnerRow}
    {id : ProvisionId} {article : Input} {e : Edition}
    (found : owners[id.key]? = some (id,article)) :
    ownerPin owners id e = lookupSite article id e := by
  simp [ownerPin, found]

/-- With exactly one author owner for an identity, the independent original
corpus lookup uses that same article. This includes every historical edition. -/
private theorem pin_unique_owner (articles : List Input) (id : ProvisionId)
    (article : Input) (e : Edition)
    (unique : articles.filter (fun a => a.sentences.any (fun s => a.key s.owner == id)) = [article]) :
    pin articles id e = lookupSite article id e := by
  simp [pin, unique]

/-- Produce the unique owner witness from source-only membership and cardinality,
without deciding equality of complete authored article values. -/
theorem uniqueOwnerOfCardinality (articles : List Input) (id : ProvisionId)
    (article : Input) (member : article ∈ articles)
    (owned : article.sentences.any (fun s => article.key s.owner == id) = true)
    (one : (articles.filter (fun a => a.sentences.any (fun s => a.key s.owner == id))).length = 1) :
    articles.filter (fun a => a.sentences.any (fun s => a.key s.owner == id)) = [article] := by
  have hit : article ∈ articles.filter (fun a => a.sentences.any (fun s => a.key s.owner == id)) :=
    List.mem_filter.mpr ⟨member, owned⟩
  obtain ⟨only, eqList⟩ := List.length_eq_one_iff.mp one
  rw [eqList] at hit
  have same := List.mem_singleton.mp hit
  simpa [same] using eqList

/-- Index logical sentence keys once. An edition request materializes only
the matching article's address table. No trees or per-edition programs are
constructed by this lookup. -/
def registryFor (articles : List Input) : Except Failure (Registry Edition) := do
  let owners ← ownerIndex articles
  let resolve := ownerPin owners
  registry articlePreparedWindows.referenceFor? (readCorpus resolve) resolve articles

/-- The precise owner-index read used by registryFor agrees with the independently
pinned corpus entry whenever the actual legal identity has its unique owner.
This statement does not claim that the subsequent term registry has succeeded. -/
theorem registryOwnerPin (articles : List Input)
    (uniqueKeys : ((ownerEntries articles).map (·.1.key)).Nodup)
    (id : ProvisionId) (article : Input)
    (member : (id,article) ∈ (ownerEntries articles))
    (uniqueOwner : articles.filter (fun a => a.sentences.any (fun s => a.key s.owner == id)) = [article]) :
    ∃ owners, ownerIndex articles = .ok owners ∧
      ∀ e, ownerPin owners id e = pin articles id e := by
  obtain ⟨owners, built, found⟩ := ownerIndex_complete articles uniqueKeys
  refine ⟨owners, built, ?_⟩
  intro e
  exact (ownerPin_exact (found (id,article) member)).trans
    (pin_unique_owner articles id article e uniqueOwner).symm

end CnLaw.Semantics.Constitution.History
'''

test_body = r'''-- @audit-support
-- Generated by scripts/verification/generate_constitution_historical_corpus.py.
import CnLaw.Semantics.Constitution.History

namespace CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
open CnLaw CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution.History
export CnLaw.Semantics.Constitution.History (supportedEditions registryFor pin corpus)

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
    lines, totals = collect_rows(archive_presence(reconstructed))
    unnumbered, body_totals = collect_body()
    totals["bodySourceRows"] = body_totals["sourceRows"]
    totals["bodyDistinctRows"] = body_totals["distinctRows"]
    assert body.count("__BODY_ROWS__") == 1
    return (head + "\n".join(meta) + common + "\n".join(lines) +
            body.replace("__BODY_ROWS__", unnumbered)).encode("utf-8"), totals


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate the archive and test helpers")
    args = parser.parse_args(argv)
    fixture = root / "CnLaw/Semantics/Constitution/Tests/Sources/HistoricalCorpus.lean"
    generated, totals = render()
    archive = root / "CnLaw/Semantics/Constitution/History.lean"
    for path, data in [(archive, generated), (fixture, test_body.encode("utf-8"))]:
        if args.write:
            path.write_bytes(data)
        elif not path.exists() or path.read_bytes() != data:
            raise SystemExit(f"{path.name} is out of date; regenerate with --write")
    print(dict(totals), "bytes",len(generated),"SHA256",hashlib.sha256(generated).hexdigest())


if __name__ == "__main__":
    main()
