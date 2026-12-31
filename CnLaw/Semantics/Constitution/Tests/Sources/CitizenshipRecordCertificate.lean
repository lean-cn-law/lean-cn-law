-- @audit-tag citizenship-record-certificate
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Kernel.Syntax.Tree.Nominal
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«033-CitizenshipAndRights»

open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Semantics.Constitution CnLaw.Objects CnLaw.Organization
open CnLaw.Semantics.Constitution.Tests.Sources
open GeneralPrinciple PrivateProperty CitizenshipAndRights

namespace CitizenshipRecordCertificate
private def first := Preamble.Paragraph05.preamble
private def rest := [article1,article13,article33]
private def sources := first :: rest
private def sourceTemplates := sources.mapM Article.entryTemplates

def citizenKey := article33.key `defineCitizenship
def citizenOriginOld := article13.key `protectListedOwnership
def citizenOrigin := article13.key `privatePropertyRight

private def stableTemplate (key : ProvisionId) : Option (EntryTemplate Edition Label Bindings) := do
  let rows ← sourceTemplates.toOption
  rows.flatten.find? (fun item => item.identity == key)

def localRecord (key : ProvisionId) (edition : Edition) : Except Failure (Record Label Bindings) := do
  let some template := stableTemplate key | throw .absent
  (template.bindPin (HistoricalCorpus.pin sources)).read edition

private theorem ownerRoster : ((Corpus.ownerEntries sources).map (·.1.key)).Nodup := by
  decide +kernel
private theorem instruments : sources.all (·.instrument == first.instrument) = true := by
  decide +kernel
private theorem geometry : declarationGeometryValid sources = true := by
  decide +kernel
private theorem templateRoster : (sourceTemplates.toOption.map fun rows =>
    decide ((rows.flatten.map (·.identity.key)).Nodup) &&
      rows.flatten.all (fun r => !r.identity.key.isEmpty)) = some true := by
  decide +kernel

/-- Instantiate the same generic stable-template certificate for a real
source owner. Both the defining and cited provisions use this proof. -/
private theorem certificateForKey (key : ProvisionId) (article : Article Edition Label Bindings)
    (articleMem : article ∈ sources)
    (owned : article.sentences.any (fun s => article.key s.owner == key) = true)
    (one : (sources.filter (fun a => a.sentences.any (fun s => a.key s.owner == key))).length = 1)
    (present : (stableTemplate key).isSome = true) :
    ∃ db, HistoricalCorpus.registryFor sources = .ok db ∧
      db.reference = articlePreparedWindows.referenceFor? ∧
      db.corpus key = HistoricalCorpus.corpus sources key ∧
      ∀ edition, db.record key edition = localRecord key edition := by
  have roster := templateRoster
  cases h : sourceTemplates with
  | error issue => simp [h,Except.toOption] at roster
  | ok templates =>
    have valid : decide ((templates.flatten.map (·.identity.key)).Nodup) &&
        templates.flatten.all (fun r => !r.identity.key.isEmpty) = true := by
      simpa [h,Except.toOption] using roster
    have parts := Bool.and_eq_true_iff.mp valid
    have unique : (templates.flatten.map (·.identity.key)).Nodup := of_decide_eq_true parts.1
    have nonempty : ∀ entry ∈ templates.flatten, ¬ entry.identity.key.isEmpty := by
      intro entry member
      have good := List.all_eq_true.mp parts.2 entry member
      simpa using good
    have uniqueOwner := Corpus.uniqueOwnerOfCardinality sources key article articleMem owned one
    obtain ⟨sentence,sentenceMem,sentenceKey⟩ := List.any_eq_true.mp owned
    have sameKey : article.key sentence.owner = key := beq_iff_eq.mp sentenceKey
    have ownerMember : (key,article) ∈ Corpus.ownerEntries sources := by
      rw [← sameKey]
      exact Corpus.memOwnerEntries sources article sentence articleMem sentenceMem
    cases found : templates.flatten.find? (fun item => item.identity == key) with
    | none => simp [stableTemplate,h,Except.toOption,found] at present
    | some template =>
      obtain ⟨db,built,ref,corpus,_,records⟩ := Corpus.registryFor_stableTemplate_complete
        HistoricalCorpus.archive articlePreparedWindows.referenceFor? first rest templates
        ownerRoster instruments geometry h unique nonempty key article template found ownerMember uniqueOwner
      refine ⟨db,built,ref,corpus,?_⟩
      intro edition
      rw [records]
      simp [localRecord,stableTemplate,h,Except.toOption,found]

/-- Exact defining and cited records are in the same actual registry.
Being the cited legal identity is not inferred from equal spelling. -/
theorem actualCitizenRecords :
    ∃ db, HistoricalCorpus.registryFor sources = .ok db ∧
      db.reference = articlePreparedWindows.referenceFor? ∧
      db.corpus citizenKey = HistoricalCorpus.corpus sources citizenKey ∧
      db.corpus citizenOrigin = HistoricalCorpus.corpus sources citizenOrigin ∧
      db.corpus citizenOriginOld = HistoricalCorpus.corpus sources citizenOriginOld ∧
      ∀ edition, db.record citizenKey edition = localRecord citizenKey edition ∧
        db.record citizenOrigin edition = localRecord citizenOrigin edition ∧
        db.record citizenOriginOld edition = localRecord citizenOriginOld edition := by
  obtain ⟨db,built,ref,corpus,records⟩ := certificateForKey citizenKey article33
    (by simp [sources,rest]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨source,sourceBuilt,_,sourceCorpus,sourceRecords⟩ := certificateForKey citizenOrigin article13
    (by simp [sources,rest]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨oldSource,oldBuilt,_,oldCorpus,oldRecords⟩ := certificateForKey citizenOriginOld article13
    (by simp [sources,rest]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have same : db = source := Except.ok.inj (built.symm.trans sourceBuilt)
  have oldSame : db = oldSource := Except.ok.inj (built.symm.trans oldBuilt)
  subst source
  subst oldSource
  exact ⟨db,built,ref,corpus,sourceCorpus,oldCorpus,
    fun edition => ⟨records edition,sourceRecords edition,oldRecords edition⟩⟩

private theorem checkedGet {A F : Type} (result : Except F A)
    (ready : result.toOption.isSome = true) :
    result = .ok (result.toOption.get ready) := by
  cases result <;> simp [Except.toOption] at ready ⊢

private def definitionRecord : Record Label Bindings :=
  (localRecord citizenKey .amended2018).toOption.get (by decide +kernel)
private def originRecord : Record Label Bindings :=
  (localRecord citizenOrigin .amended2018).toOption.get (by decide +kernel)
private def written := `protectListedOwnership.citizenTerm

-- The 2018 export occurrence is the actual post-2004 privatePropertyRight
-- node. Its alias and the defining provision's alias both resolve to the
-- same neutral originally declared Article 13 identity.
private theorem citizenPayload (base : Registry Edition) :
    ∃ value : SourcePayloadBinding,
      modelFromDeclarations base first rest citizenOriginOld .amended2018
        `protectListedOwnership.citizen = .ok [value] ∧
      (value.identity.isSome || value.referent.isSome) = true ∧
      payloadReference value = .ok (.object protectListedOwnership.citizen) := by
  refine ⟨_,rfl,rfl,rfl⟩

private theorem definitionAlias (base : Registry Edition) :
    modelFromDeclarations base first rest citizenKey .amended2018 `defineCitizenship.citizenClass =
    modelFromDeclarations base first rest citizenOriginOld .amended2018 `protectListedOwnership.citizen := by rfl

private theorem exportedAlias (base : Registry Edition) :
    modelFromDeclarations base first rest citizenOrigin .amended2018 `privatePropertyRight.citizenScope =
    modelFromDeclarations base first rest citizenOriginOld .amended2018 `protectListedOwnership.citizen := by rfl

private theorem actualTarget :
    targetsFromDeclarations first rest (fun _ _ _ => []) citizenKey .amended2018 written =
      .ok [(citizenOrigin,written)] := by rfl

/-- Actual selected defining source and checked citation to the 2018
export occurrence. The original citizenPlan guards (modality and the
same concrete source identity) follow from the normal reader. -/
theorem actualCitizenAvailable :
    ∃ (db : Registry Edition) (selected : Selected db citizenKey)
      (root : Hit selected `defineCitizenship)
      (kind : Hit selected `defineCitizenship.definitionKind)
      (citizen : Hit selected `defineCitizenship.citizenClass),
      HistoricalCorpus.registryFor sources = .ok db ∧
      db.atEdition citizenKey .amended2018 = .ok selected ∧
      query selected `defineCitizenship = .ok root ∧
      query selected `defineCitizenship.definitionKind = .ok kind ∧
      query selected `defineCitizenship.citizenClass = .ok citizen ∧
      selected.record = definitionRecord ∧
      kind.cursor.modality = some .definition ∧
      citizen.cursor.objectId = .ok protectListedOwnership.citizen := by
  obtain ⟨db,built,refEq,defCorpus,originCorpus,_,records⟩ := actualCitizenRecords
  let ref := (articlePreparedWindows.referenceFor? .amended2018).get (by decide +kernel)
  have identified : db.reference .amended2018 = some ref := by rw [refEq]; rfl
  have definitionRead : db.record citizenKey .amended2018 = .ok definitionRecord :=
    (records .amended2018).1.trans (checkedGet _ (by decide +kernel))
  have originRead : db.record citizenOrigin .amended2018 = .ok originRecord :=
    (records .amended2018).2.1.trans (checkedGet _ (by decide +kernel))
  have definitionVerified : verify db citizenKey ref definitionRecord = true := by
    unfold verify
    rw [defCorpus]
    rfl
  have originVerified : verify db citizenOrigin ref originRecord = true := by
    unfold verify
    rw [originCorpus]
    rfl
  let selected : Selected db citizenKey :=
    ⟨.amended2018,ref,definitionRecord,identified,definitionRead,definitionVerified⟩
  let target : Selected db citizenOrigin :=
    ⟨.amended2018,ref,originRecord,identified,originRead,originVerified⟩
  have chosen := db.atEdition_fromRecord citizenKey .amended2018 ref definitionRecord
    identified definitionRead definitionVerified
  have targetChosen := select_unique_fromRecord db citizenOrigin .amended2018 ref originRecord
    identified originRead originVerified
  let root := (query selected `defineCitizenship).toOption.get (by rfl)
  let kind := (query selected `defineCitizenship.definitionKind).toOption.get (by rfl)
  let citizen := (query selected `defineCitizenship.citizenClass).toOption.get (by rfl)
  let origin := (target.term written).toOption.get (by rfl)
  have rootBuilt : query selected `defineCitizenship = .ok root := checkedGet _ _
  have kindBuilt : query selected `defineCitizenship.definitionKind = .ok kind := checkedGet _ _
  have citizenBuilt : query selected `defineCitizenship.citizenClass = .ok citizen := checkedGet _ _
  have termBuilt : target.term written = .ok origin := checkedGet _ _
  obtain ⟨owners,indexed,_⟩ := Corpus.ownerIndex_complete sources ownerRoster
  obtain ⟨base,modelEq⟩ := Corpus.registryFor_model_usesDeclarations HistoricalCorpus.archive
    articlePreparedWindows.referenceFor? first rest owners indexed db built
  obtain ⟨value,atom,bearing,valueRef⟩ := citizenPayload base
  have localModel : db.model citizenKey .amended2018 `defineCitizenship.citizenClass = .ok [value] := by
    rw [modelEq,definitionAlias]
    exact atom
  have originModel : db.model citizenOrigin .amended2018 `privatePropertyRight.citizenScope = .ok [value] := by
    rw [modelEq,exportedAlias]
    exact atom
  have actualTargets := Corpus.registryFor_targets_usesDeclarations HistoricalCorpus.archive
    articlePreparedWindows.referenceFor? first rest owners indexed db built citizenKey .amended2018 written
  have targets : db.targets citizenKey .amended2018 written = [(citizenOrigin,written)] :=
    Except.ok.inj (actualTargets.trans actualTarget)
  have linkProof := citizen.cursor.resolveIn_fromOccurrence written db (.unique .amended2018 ref)
    citizenOrigin written target origin (by decide +kernel) targets targetChosen (by simp [selected,target]) rfl termBuilt
  have linkReady : (citizen.cursor.resolve written).toOption.isSome = true := by
    rw [Cursor.resolve,linkProof]
    rfl
  let link := (citizen.cursor.resolve written).toOption.get linkReady
  have linkBuilt : citizen.cursor.resolve written = .ok link := checkedGet _ linkReady
  have localPayload := citizen.cursor.semanticPayloads_fromAlias citizen.cursor
    `defineCitizenship.citizenClass value (by rfl) (by rfl) (by rfl) (by rfl) localModel
  have originPayload := origin.origin.semanticPayloads_fromAlias origin.origin
    `privatePropertyRight.citizenScope value (by rfl) (by rfl) (by rfl) (by rfl) originModel
  have canonicalPayload : link.origin.semanticPayloads = .ok [value] := by
    simpa [link,Cursor.resolve,linkProof,Except.toOption] using originPayload
  have reconciled : reconcileReferencePayload value value = .ok value := by
    simp [reconcileReferencePayload,valueRef,bind,Except.bind] <;> rfl
  have actualReference : citizen.cursor.objectReference = .ok (.object protectListedOwnership.citizen) := by
    rw [citizen.cursor.objectReference_fromExport written link value value value
      (by rfl) (by rfl) localPayload linkBuilt canonicalPayload bearing bearing reconciled bearing]
    exact valueRef
  have citizenId : citizen.cursor.objectId = .ok protectListedOwnership.citizen := by
    simp [Cursor.objectId,actualReference,bind,Except.bind] <;> rfl
  exact ⟨db,selected,root,kind,citizen,built,chosen,rootBuilt,kindBuilt,citizenBuilt,rfl,by rfl,citizenId⟩

private def localCitizenPlan : Option (CompiledCondition Facts) :=
  (compileConditionStatusIndex definitionRecord.tree.index `defineCitizenship).toOption

def citizenFacts (person nationality : FactStatus) : Facts := fun key =>
  if key == `defineCitizenship.person then person
  else if key == `defineCitizenship.nationality then nationality else .undetermined

/-- Exact nine-case structural proof from the actual local source record.
Source/citation applicability is checked separately by actualCitizenAvailable. -/
theorem localCitizenPrepared (person nationality : FactStatus) :
    localCitizenPlan.map (fun plan => plan.evaluate (citizenFacts person nationality)) =
      some (person.and nationality) := by
  first
  | change some (person.and nationality) = some (person.and nationality)
  | change some (nationality.and person) = some (person.and nationality)
  cases person <;> cases nationality <;> rfl

theorem selectedCitizenPrepared {db : Registry Edition} {selected : Selected db citizenKey}
    (root : Hit selected `defineCitizenship) (recorded : selected.record = definitionRecord)
    (person nationality : FactStatus) :
    (interpret root).toOption.map (fun plan => plan.evaluate (citizenFacts person nationality)) =
      some (person.and nationality) := by
  rw [interpret_status_index,recorded]
  exact localCitizenPrepared person nationality

end CitizenshipRecordCertificate
