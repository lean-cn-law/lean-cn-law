-- @audit-support
-- Test helpers for the independently generated historical corpus.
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

/-- Check the whole historical roster and each selected edition with one registry
and one source reading per edition, retaining the independent expectations. -/
def checkSitesHistory (articles : List (Article Edition Label Bindings))
    (article : Article Edition Label Bindings) (each : Edition → List Site → Bool)
    (whole : List Site → Bool := fun _ => true) (editions : List Edition := supportedEditions)
    (verify : Edition → Site → Index Label Bindings → Bool := fun _ _ _ => true) : Bool :=
  let db := (registryFor articles).toOption
  let readings := editions.map fun e => (e, db.bind fun r => checkedSitesIn r article e (verify e))
  whole (((readings.mapM Prod.snd).map List.flatten).getD []) &&
    readings.all (fun (e, rows) => rows.any (each e))

/-- Check independently expected historical row count, edition count and article
number at each pinned source. Failure to read any selected source remains false. -/
def checkOrdinarySites (article : Article Edition Label Bindings)
    (rowsExpected editionsExpected : Nat) (articleAt : String → Nat) : Bool := Id.run do
  let some rows := checkedSites [article] article | return false
  return rows.length == rowsExpected &&
    (rows.map (·.source.provision.edition)).eraseDups.length == editionsExpected &&
    rows.all (fun row => row.source.provision.article == .ordinary
      (articleAt row.source.provision.edition))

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
