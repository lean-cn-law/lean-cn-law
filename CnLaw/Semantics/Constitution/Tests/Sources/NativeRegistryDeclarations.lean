-- @audit-tag native-registry-declarations
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«060-CongressTerm»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«095-LocalInstitutions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«098-LocalCongressTerms»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«101-LocalPersonnel»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«106-LocalExecutiveTerm»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«112-AutonomousOrganComposition»

open CnLaw.Semantics.Constitution.Tests.Sources

namespace Native106DeclarationProof
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Semantics.Constitution
private def articles := [GeneralPrinciple.article1,GeneralPrinciple.article2,
  GeneralPrinciple.article30,CongressTerm.article60,LocalInstitutions.article95,
  LocalCongressTerms.article98,LocalPersonnel.article101,LocalExecutiveTerm.article106,
  StateInstitution.article112]

private def first := GeneralPrinciple.article1
private def rest := [GeneralPrinciple.article2,GeneralPrinciple.article30,
  CongressTerm.article60,LocalInstitutions.article95,LocalCongressTerms.article98,
  LocalPersonnel.article101,LocalExecutiveTerm.article106,StateInstitution.article112]
private def pin := HistoricalCorpus.pin articles
private def corpus := HistoricalCorpus.corpus articles
private def sourceEntries := (first :: rest).mapM (·.entries pin)
private def noTargets (_ : ProvisionId) (_ : Edition) (_ : Lean.Name) :
    List (ProvisionId × Lean.Name) := []

-- Actual whole nine-source geometry, no declaration tables computed.
private theorem geometry : declarationGeometryValid (first :: rest) = true := by
  decide +kernel
private theorem instrument : (first :: rest).all (·.instrument == first.instrument) = true := by
  decide +kernel

private theorem validRoster : (sourceEntries.toOption.map fun rows =>
    decide ((rows.flatten.map (·.identity.key)).Nodup) &&
      rows.flatten.all (fun r => !r.identity.key.isEmpty)) = some true := by
  decide +kernel

-- Closed success of the actual core registry and exact source reader
-- equality. No whole map construction is normalized in the proof.
-- This uses the independent HistoricalCorpus.pin directly; the surrounding History
-- owner-index equivalence is an earlier separate actual test.
theorem actualRegistryRecords :
    ∃ db, registry articlePreparedWindows.referenceFor? corpus pin (first :: rest) noTargets = .ok db ∧
      db.reference = articlePreparedWindows.referenceFor? ∧ db.corpus = corpus := by
  have valid := validRoster
  cases h : sourceEntries with
  | error issue => simp [h, Except.toOption] at valid
  | ok entries =>
    have ok : decide ((entries.flatten.map (·.identity.key)).Nodup) &&
        entries.flatten.all (fun r => !r.identity.key.isEmpty) = true := by
      simpa [h, Except.toOption] using valid
    have parts := Bool.and_eq_true_iff.mp ok
    have unique : (entries.flatten.map (·.identity.key)).Nodup := of_decide_eq_true parts.1
    have nonempty : ∀ entry ∈ entries.flatten, ¬ entry.identity.key.isEmpty := by
      intro entry member
      have good := List.all_eq_true.mp parts.2 entry member
      simpa using good
    obtain ⟨db,built,ref,pinned,_⟩ := registry_record_complete articlePreparedWindows.referenceFor?
      corpus pin first rest noTargets entries instrument geometry h unique nonempty
    exact ⟨db,built,ref,pinned⟩

-- Exercise the generic theorem with a real one-article source roster. Each
-- supplied premise is an exact source-registration equation, not a legal
-- assertion. Closing these premises for the larger procedure is a separate proof.
theorem actualIndexedRecord
    (owners : Std.TreeMap String (ProvisionId × Article Edition Label Bindings))
    (indexed : Corpus.ownerIndex [first] = .ok owners)
    (entries : List (List (Entry Edition Label Bindings)))
    (instrument : [first].all (·.instrument == first.instrument) = true)
    (geometry : declarationGeometryValid [first] = true)
    (sourceEntries : [first].mapM (·.entries (Corpus.ownerPin HistoricalCorpus.archive owners)) = .ok entries)
    (unique : (entries.flatten.map (·.identity.key)).Nodup)
    (nonempty : ∀ entry ∈ entries.flatten, ¬ entry.identity.key.isEmpty) :
    ∃ db, HistoricalCorpus.registryFor [first] = .ok db ∧
      db.reference = articlePreparedWindows.referenceFor? ∧
      (∀ entry ∈ entries.flatten, ∀ edition,
        db.record entry.identity edition = entry.read edition) := by
  obtain ⟨db,built,ref,_,records⟩ := Corpus.registryFor_record_complete
    HistoricalCorpus.archive articlePreparedWindows.referenceFor? first [] owners indexed
    entries instrument geometry sourceEntries unique nonempty
  exact ⟨db,built,ref,records⟩

private def realIndexedSource : Bool := (do
  let owners ← (Corpus.ownerIndex [first]).toOption
  let db ← (HistoricalCorpus.registryFor [first]).toOption
  let key := first.key `stateNature
  let actual ← (db.record key .amended2018).toOption
  let pinned ← Corpus.ownerPin HistoricalCorpus.archive owners key .amended2018
  let independent ← HistoricalCorpus.pin [first] key .amended2018
  return actual.site == pinned && pinned == independent).getD false

#guard realIndexedSource
#guard match HistoricalCorpus.registryFor [first,first] with
  | .error .conflict => true
  | _ => false

end Native106DeclarationProof
