-- @audit-tag personal-freedom-record-certificate
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Semantics.Constitution.Tests.Sources.PersonalFreedomRoleCertificate
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«037-PersonalFreedom»

open CnLaw CnLaw.Syntax.Static CnLaw.Semantics.Constitution CnLaw.Organization
open CnLaw.Semantics.Constitution.Tests.Sources
open GeneralPrinciple PersonalFreedom

namespace PersonalFreedomRecordCertificate
private def sources := [article3,article37]
private def key := article37.key `arrestProtection
private def sourceTemplates := sources.mapM Article.entryTemplates
private def stableTemplate : Option (EntryTemplate Edition Label Bindings) := do
  let rows ← sourceTemplates.toOption
  rows.flatten.find? (fun item => item.identity == key)

/-- Only the stable selected source template is forced at this edition. -/
def stableRecord (edition : Edition) : Except Failure (Record Label Bindings) := do
  let some template := stableTemplate | throw .absent
  (template.bindPin (HistoricalCorpus.pin sources)).read edition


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
theorem actualSelectedRecordWithStableKey :
    ∃ (db : Registry Edition) (template : EntryTemplate Edition Label Bindings),
      HistoricalCorpus.registryFor sources = .ok db ∧
      db.reference = articlePreparedWindows.referenceFor? ∧
      db.corpus key = HistoricalCorpus.corpus sources key ∧
      stableTemplate = some template ∧ template.identity = key ∧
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
    obtain ⟨witness,witnessMem,witnessKey⟩ := List.mem_map.mp keyMember
    have present : (templates.flatten.find? (fun item => item.identity == key)).isSome :=
      List.find?_isSome.mpr ⟨witness,witnessMem,by simp [witnessKey]⟩
    cases found : templates.flatten.find? (fun item => item.identity == key) with
    | none => simp [found] at present
    | some template =>
      have member := List.mem_of_find?_eq_some found
      have sameKey : template.identity = key := beq_iff_eq.mp (List.find?_some found)
      obtain ⟨owners,db,indexed,_,built,ref,pinned,records⟩ := Corpus.registryFor_templates_complete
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
      have pointPin : ∀ e, Corpus.ownerPin HistoricalCorpus.archive owners key e =
          HistoricalCorpus.pin sources key e := by
        rw [ownerEq]
        exact localPin
      have pointCorpus : db.corpus key = HistoricalCorpus.corpus sources key := by
        rw [pinned]
        exact Corpus.ownerCorpus_key_exact HistoricalCorpus.archive sources owners key pointPin
      have chosen : stableTemplate = some template := by
        simp [stableTemplate,h,Except.toOption,found]
      refine ⟨db,template,built,ref,pointCorpus,chosen,sameKey,?_⟩
      intro edition
      have pinEq : ∀ e, Corpus.ownerPin HistoricalCorpus.archive owners template.identity e =
          HistoricalCorpus.pin sources template.identity e := by
        rw [sameKey]
        exact pointPin
      rw [← sameKey, records template member edition, template.bindPin_congr _ _ pinEq]

/-- Original source theorem is retained, with its exact statement. -/
theorem actualSelectedRecord :
    ∃ (db : Registry Edition) (template : EntryTemplate Edition Label Bindings),
      HistoricalCorpus.registryFor sources = .ok db ∧
      db.reference = articlePreparedWindows.referenceFor? ∧ template.identity = key ∧
      ∀ edition, db.record key edition =
        (template.bindPin (HistoricalCorpus.pin sources)).read edition := by
  obtain ⟨db,template,built,ref,_,_,sameKey,records⟩ := actualSelectedRecordWithStableKey
  exact ⟨db,template,built,ref,sameKey,records⟩

/-- Exact local record equality for all editions, without an opaque
existential template or normalization of the complete registry. -/
theorem actualStableRecord :
    ∃ db, HistoricalCorpus.registryFor sources = .ok db ∧
      db.reference = articlePreparedWindows.referenceFor? ∧
      db.corpus key = HistoricalCorpus.corpus sources key ∧
      ∀ edition, db.record key edition = stableRecord edition := by
  obtain ⟨db,template,built,ref,pointCorpus,chosen,_,records⟩ := actualSelectedRecordWithStableKey
  refine ⟨db,built,ref,pointCorpus,?_⟩
  intro edition
  rw [records]
  simp [stableRecord,chosen]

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

/-- Check the actual local record against the independent printed corpus.
The entire registry is not part of this closed decision. -/
private def localRecordVerified : Option Bool := do
  let ref ← articlePreparedWindows.referenceFor? .amended2018
  let record ← (stableRecord .amended2018).toOption
  return record.site.matches key ref &&
    HistoricalCorpus.corpus sources key ref == some record.site &&
    record.tree.index.text == record.site.source.quotation

private theorem localRecordVerified_true : localRecordVerified = some true := by decide +kernel

/-- The actual selected-source witness from the canonical reader, with the
same exact local record. No proof of role resolution is inferred here. -/
theorem actualSelectedAt2018 :
    ∃ (db : Registry Edition) (selected : Selected db key),
      HistoricalCorpus.registryFor sources = .ok db ∧
      db.atEdition key .amended2018 = .ok selected ∧
      stableRecord .amended2018 = .ok selected.record := by
  obtain ⟨db,built,refEq,corpusEq,records⟩ := actualStableRecord
  have checked := localRecordVerified_true
  cases refFound : articlePreparedWindows.referenceFor? .amended2018 with
  | none => simp [localRecordVerified,refFound] at checked
  | some ref =>
    cases recordFound : stableRecord .amended2018 with
    | error issue => simp [localRecordVerified,refFound,recordFound,Except.toOption] at checked
    | ok record =>
      have exactCheck : record.site.matches key ref &&
          HistoricalCorpus.corpus sources key ref == some record.site &&
          record.tree.index.text == record.site.source.quotation = true := by
        simpa [localRecordVerified,refFound,recordFound,Except.toOption] using checked
      have identified : db.reference .amended2018 = some ref := by rw [refEq]; exact refFound
      have registered : db.record key .amended2018 = .ok record := (records .amended2018).trans recordFound
      have verified : verify db key ref record = true := by
        unfold verify
        rw [corpusEq]
        exact exactCheck
      refine ⟨db,⟨.amended2018,ref,record,identified,registered,verified⟩,built,?_,recordFound⟩
      exact db.atEdition_fromRecord key .amended2018 ref record identified registered verified

private def localPlan : Option (CompiledCondition Facts) := do
  let record ← (stableRecord .amended2018).toOption
  let pair ← (compileConditionIndex record.tree.index `arrestProtection).toOption
  return pair.1

def procedureFacts (a b c d : FactStatus) : Facts := fun key =>
  if key == `arrestProtection.procuratorateApproval then a
  else if key == `arrestProtection.procuratorateDecision then b
  else if key == `arrestProtection.courtDecision then c
  else if key == `arrestProtection.publicSecurityExecution then d
  else .undetermined

/-- Symbolic geometry of the real selected source. This executes only the
single source index compiler; no archive or actor/model registry is in
the reduction. All 81 assignments are proven by arbitrary facts. -/
theorem localConditionPrepared (a b c d : FactStatus) :
    (localPlan.map fun plan => plan.evaluate (procedureFacts a b c d)) =
      some ((a.or (b.or c)).and d).not := by
  change some (((a.or b).or c).and d).not = some ((a.or (b.or c)).and d).not
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- The actual checked procedure, if all its actor and structural witnesses
have resolved, inherits the proven local geometry. The success requirement
is not weakened to a record or matching name. -/
theorem selectedProcedurePrepared {db : Registry Edition} {s : Selected db key}
    (root : Hit s `arrestProtection) (p : Procedure s)
    (recorded : stableRecord .amended2018 = .ok s.record)
    (built : root.procedure = .ok p) (a b c d : FactStatus) :
    p.plan.evaluate (procedureFacts a b c d) = ((a.or (b.or c)).and d).not := by
  have compiled : (interpretLocated root).toOption.map Prod.fst = localPlan := by
    rw [interpretLocated_index]
    unfold localPlan
    rw [recorded]
    cases geometry : compileConditionIndex s.record.tree.index `arrestProtection <;> rfl
  have exactPlan := root.procedure_plan_projection p built
  have projected : (interpretLocated root).toOption.map Prod.fst = some p.plan := by
    cases found : interpretLocated root with
    | error issue => simp [found,Except.map] at exactPlan
    | ok pair =>
      rcases pair with ⟨plan,locations⟩
      have same : plan = p.plan := by simpa [found,Except.map] using exactPlan
      simp [found,Except.toOption,same]
  have localProof := localConditionPrepared a b c d
  rw [← compiled, projected] at localProof
  exact Option.some.inj localProof

-- Extract a checked success without evaluating unrelated fields again.
private theorem checkedGet {A F : Type} (result : Except F A)
    (ready : result.toOption.isSome = true) :
    result = .ok (result.toOption.get ready) := by
  cases result <;> simp [Except.toOption] at ready ⊢

private def knownRecord : Record Label Bindings :=
  (stableRecord .amended2018).toOption.get (by decide +kernel)

private theorem knownRecordExact : stableRecord .amended2018 = .ok knownRecord :=
  checkedGet _ _

/-- Actual procedure success, factored through the selected local record and
the checked model callback. Every operand/action/actor is read from the
actual source, and the only reused model payloads are the two verified
Article 3 aliases. No case or legal authority is assumed. -/
theorem actualProcedureAvailable :
    ∃ (db : Registry Edition) (selected : Selected db key)
      (root : Hit selected `arrestProtection) (p : Procedure selected),
      HistoricalCorpus.registryFor sources = .ok db ∧
      db.atEdition key .amended2018 = .ok selected ∧
      query selected `arrestProtection = .ok root ∧
      stableRecord .amended2018 = .ok selected.record ∧
      root.procedure = .ok p := by
  obtain ⟨db,built,refEq,corpusEq,records⟩ := actualStableRecord
  let ref := (articlePreparedWindows.referenceFor? .amended2018).get (by decide +kernel)
  have identified : db.reference .amended2018 = some ref := by rw [refEq]; rfl
  have registered : db.record key .amended2018 = .ok knownRecord :=
    (records .amended2018).trans knownRecordExact
  have verified : verify db key ref knownRecord = true := by
    unfold verify
    rw [corpusEq]
    rfl
  let selected : Selected db key := ⟨.amended2018,ref,knownRecord,identified,registered,verified⟩
  have selection := db.atEdition_fromRecord key .amended2018 ref knownRecord identified registered verified
  have rootReady : (query selected `arrestProtection).toOption.isSome = true := by rfl
  let root := (query selected `arrestProtection).toOption.get rootReady
  have rootBuilt : query selected `arrestProtection = .ok root := checkedGet _ rootReady
  have geometryReady : root.procedureGeometry.toOption.isSome = true := by rfl
  let geometry := root.procedureGeometry.toOption.get geometryReady
  have geometryBuilt : root.procedureGeometry = .ok geometry := checkedGet _ geometryReady
  have conditionReady : root.conditionPlan.toOption.isSome = true := by rfl
  let located := root.conditionPlan.toOption.get conditionReady
  have conditionBuilt : root.conditionPlan = .ok located := checkedGet _ conditionReady
  have inputCount : located.inputs.length = 4 := by rfl
  let input0 := located.inputs[0]'(by omega)
  let input1 := located.inputs[1]'(by omega)
  let input2 := located.inputs[2]'(by omega)
  let input3 := located.inputs[3]'(by omega)
  have inputOrder : located.inputs = [input0,input1,input2,input3] := by rfl
  obtain ⟨proc,court,procModel,procBearing,procRef,courtModel,courtBearing,courtRef⟩ :=
    PersonalFreedomRoleCertificate.actualAliasPayloads db built
  let actor0 := input0.binding.conditionSubject.toOption.get (by rfl)
  let actor1 := input1.binding.conditionSubject.toOption.get (by rfl)
  let actor2 := input2.binding.conditionSubject.toOption.get (by rfl)
  let actor3 := input3.binding.conditionSubject.toOption.get (by rfl)
  let head0 := actor0.head.get (by rfl)
  let head1 := actor1.head.get (by rfl)
  let head2 := actor2.head.get (by rfl)
  let head3 := actor3.head.get (by rfl)
  have payload0 := actor0.semanticPayloads_fromAlias head0 `arrestProtection.procuratorateOrganization
    proc (by rfl) (by rfl) (by rfl) (by rfl) procModel
  have payload1 := actor1.semanticPayloads_fromAlias head1 `arrestProtection.procuratorateOrganization
    proc (by rfl) (by rfl) (by rfl) (by rfl) procModel
  have payload2 := actor2.semanticPayloads_fromAlias head2 `arrestProtection.courtOrganization
    court (by rfl) (by rfl) (by rfl) (by rfl) courtModel
  have ref0 := (actor0.objectReference_fromPayload proc (by rfl) payload0 procBearing).trans procRef
  have ref1 := (actor1.objectReference_fromPayload proc (by rfl) payload1 procBearing).trans procRef
  have ref2 := (actor2.objectReference_fromPayload court (by rfl) payload2 courtBearing).trans courtRef
  let value3 := (head3.node.row.value.getD []).head!
  have payload3 := actor3.semanticPayloads_fromDirect head3 value3 (by rfl) (by rfl) (by rfl)
  have ref3 : actor3.objectReference = .ok arrestProtection.publicSecurityOrganization := by
    rw [actor3.objectReference_fromPayload value3 (by rfl) payload3 (by rfl)]
    rfl
  have step0 := geometry.readStep_fromChecks input0 actor0 PersonalFreedomRoleCertificate.procuratorateRole
    arrestProtection.procuratorateApproval (by rfl) (by rfl) (by rfl) ref0 (by rfl)
  have step1 := geometry.readStep_fromChecks input1 actor1 PersonalFreedomRoleCertificate.procuratorateRole
    arrestProtection.procuratorateDecision (by rfl) (by rfl) (by rfl) ref1 (by rfl)
  have step2 := geometry.readStep_fromChecks input2 actor2 PersonalFreedomRoleCertificate.courtRole
    arrestProtection.courtDecision (by rfl) (by rfl) (by rfl) ref2 (by rfl)
  have step3 := geometry.readStep_fromChecks input3 actor3 arrestProtection.publicSecurityOrganization
    arrestProtection.publicSecurityExecution (by rfl) (by rfl) (by rfl) ref3 (by rfl)
  let stepList := [ (geometry.readStep input0).toOption.get (by simp [step0,Except.toOption]),
    (geometry.readStep input1).toOption.get (by simp [step1,Except.toOption]),
    (geometry.readStep input2).toOption.get (by simp [step2,Except.toOption]),
    (geometry.readStep input3).toOption.get (by simp [step3,Except.toOption]) ]
  have stepReads : located.inputs.mapM geometry.readStep = .ok stepList := by
    rw [inputOrder]
    simp [stepList,List.mapM_cons,step0,step1,step2,step3,Except.toOption,bind,Except.bind] <;> rfl
  have ordered : (located.plan.inputs == stepList.map (·.input)) = true := by
    simp [stepList,step0,step1,step2,step3,Except.toOption] <;> rfl
  have unique : (stepList.map (·.predicate.id)).Nodup := by
    simp [stepList,step0,step1,step2,step3,Except.toOption] <;> decide
  have stepsBuilt := geometry.readSteps_fromChecks located stepList (by rfl) stepReads ordered unique
  have certificateReady : (located.certify (stepList.map (·.predicate))).toOption.isSome = true := by
    simp [stepList,step0,step1,step2,step3,Except.toOption] <;> rfl
  let certificate := (located.certify (stepList.map (·.predicate))).toOption.get certificateReady
  have certified := checkedGet (located.certify (stepList.map (·.predicate))) certificateReady
  obtain ⟨procedure,procedureBuilt,_⟩ := root.procedure_fromChecks geometry located stepList
    certificate arrestProtection.arrest geometryBuilt conditionBuilt stepsBuilt certified (by rfl)
  exact ⟨db,selected,root,procedure,built,selection,rootBuilt,knownRecordExact,procedureBuilt⟩

end PersonalFreedomRecordCertificate
