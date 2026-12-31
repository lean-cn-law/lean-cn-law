-- @audit-tag personal-freedom-record-certificate
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«037-PersonalFreedom»

open CnLaw CnLaw.Syntax.Static CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.Tests.Sources
open GeneralPrinciple PersonalFreedom

namespace PersonalFreedomRecordCertificate
private def sources := [article3,article37]
private def key := article37.key `arrestProtection
private def sourceTemplates := sources.mapM Article.entryTemplates

private theorem ownerRoster : ((Corpus.ownerEntries sources).map (·.1.key)).Nodup := by
  decide +kernel

private theorem instruments : sources.all (·.instrument == article3.instrument) = true := by
  decide +kernel

private theorem geometry : declarationGeometryValid sources = true := by
  decide +kernel

private theorem templateRoster : (sourceTemplates.toOption.map fun rows =>
    (decide ((rows.flatten.map (·.identity.key)).Nodup) &&
      rows.flatten.all (fun r => !r.identity.key.isEmpty)) &&
      decide (key ∈ rows.flatten.map (·.identity))) = some true := by
  decide +kernel

private theorem owned : article37.sentences.any (fun s => article37.key s.owner == key) = true := by
  decide +kernel

private theorem ownerCount :
    (sources.filter (fun a => a.sentences.any (fun s => a.key s.owner == key))).length = 1 := by
  decide +kernel

/-- Exact registered source read for the actual Article 37 procedure. The
owner and registry maps remain abstract; local Entry.read is unchanged. -/
theorem actualSelectedRecord :
    ∃ (db : Registry Edition) (template : EntryTemplate Edition Label Bindings),
      HistoricalCorpus.registryFor sources = .ok db ∧
      db.reference = articlePreparedWindows.referenceFor? ∧ template.identity = key ∧
      ∀ edition, db.record key edition =
        (template.bindPin (HistoricalCorpus.pin sources)).read edition := by
  have roster := templateRoster
  cases h : sourceTemplates with
  | error issue => simp [h, Except.toOption] at roster
  | ok templates =>
    have valid : (decide ((templates.flatten.map (·.identity.key)).Nodup) &&
        templates.flatten.all (fun r => !r.identity.key.isEmpty)) &&
        decide (key ∈ templates.flatten.map (·.identity)) = true := by
      simpa [h, Except.toOption] using roster
    have parts := Bool.and_eq_true_iff.mp valid
    have shape := Bool.and_eq_true_iff.mp parts.1
    have unique : (templates.flatten.map (·.identity.key)).Nodup := of_decide_eq_true shape.1
    have nonempty : ∀ entry ∈ templates.flatten, ¬ entry.identity.key.isEmpty := by
      intro entry member
      have good := List.all_eq_true.mp shape.2 entry member
      simpa using good
    have memberDecision : decide (key ∈ templates.flatten.map (·.identity)) = true :=
      of_decide_eq_true parts.2
    have keyMember : key ∈ templates.flatten.map (·.identity) := of_decide_eq_true memberDecision
    obtain ⟨template,member,sameKey⟩ := List.mem_map.mp keyMember
    obtain ⟨owners,db,indexed,_,built,ref,_,records⟩ := Corpus.registryFor_templates_complete
      HistoricalCorpus.archive articlePreparedWindows.referenceFor? article3 [article37]
      templates ownerRoster instruments geometry h unique nonempty
    have exactlyOne := Corpus.uniqueOwnerOfCardinality sources key article37
      (by simp [sources]) owned ownerCount
    obtain ⟨sentence,sentenceMem,sentenceKey⟩ := List.any_eq_true.mp owned
    have ownerKey : article37.key sentence.owner = key := beq_iff_eq.mp sentenceKey
    have ownerMem : (key,article37) ∈ Corpus.ownerEntries sources := by
      rw [← ownerKey]
      exact Corpus.memOwnerEntries sources article37 sentence (by simp [sources]) sentenceMem
    obtain ⟨sameOwners,ownerBuilt,localPin⟩ := Corpus.registryOwnerPin
      HistoricalCorpus.archive sources ownerRoster key article37 ownerMem exactlyOne
    have ownerEq : owners = sameOwners := Except.ok.inj (indexed.symm.trans ownerBuilt)
    refine ⟨db,template,built,ref,sameKey,?_⟩
    intro edition
    have pinEq : ∀ e, Corpus.ownerPin HistoricalCorpus.archive owners template.identity e =
        HistoricalCorpus.pin sources template.identity e := by
      rw [sameKey, ownerEq]
      exact localPin
    rw [← sameKey, records template member edition, template.bindPin_congr _ _ pinEq]

-- Direct actual positive and wrong-source controls for the same template.
-- Dropping unrelated pins may not affect the selected source; changing its
-- own identity must fail, rather than becoming an unknown legal fact.
private def localReadControls : Bool := (show Option Bool from do
  let templates ← article37.entryTemplates.toOption
  let [template] := templates.filter (fun (item : EntryTemplate Edition Label Bindings) => item.identity == key) | none
  let full := HistoricalCorpus.pin sources
  let localOnly := fun id e => if id == key then full id e else none
  let changed := fun id e => if id == key then full (article37.key `personalFreedomInviolable) e
    else full id e
  return HistoricalCorpus.supportedEditions.all fun e =>
    ((show Option Bool from do
      let original ← (template.bindPin full |>.read e).toOption
      let localRecord ← (template.bindPin localOnly |>.read e).toOption
      let .error .wrongSource := (template.bindPin changed).read e | none
      let .error .missingEvidence := (template.bindPin (fun _ _ => none)).read e | none
      return original.site == localRecord.site &&
        original.tree.index.text == localRecord.tree.index.text).getD false)).getD false

#guard localReadControls

end PersonalFreedomRecordCertificate
