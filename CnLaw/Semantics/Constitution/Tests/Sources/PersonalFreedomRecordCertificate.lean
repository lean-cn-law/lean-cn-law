-- @audit-tag personal-freedom-record-certificate
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Kernel.Syntax.Tree.Proof.SourceEvidence
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Kernel.Syntax.Tree.Predication.ProofAssembly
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
    decide ((rows.flatten.map (·.identity.key)).Nodup) &&
      rows.flatten.all (fun r => !r.identity.key.isEmpty)) = some true := by
  decide +kernel

private theorem optionGetExact {α : Type} (value : Option α)
    (ready : value.isSome = true) : value = some (value.get ready) := by
  cases value with
  | none => simp at ready
  | some value => rfl

private theorem stableTemplateReady : stableTemplate.isSome = true := by
  decide +kernel

private def knownTemplate := stableTemplate.get stableTemplateReady

private theorem knownTemplateExact : stableTemplate = some knownTemplate :=
  optionGetExact _ stableTemplateReady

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
  obtain ⟨db,built,ref,points⟩ := Corpus.registryFor_checkedTemplatePoints
    HistoricalCorpus.archive articlePreparedWindows.referenceFor? article3 [article37]
    ownerRoster instruments geometry templateRoster
  have exactlyOne := Corpus.uniqueOwnerOfCardinality sources key article37
    (by simp [sources]) owned ownerCount
  obtain ⟨pointCorpus,sameKey,records⟩ := points key article37 knownTemplate
    knownTemplateExact exactlyOne
  exact ⟨db,knownTemplate,built,ref,pointCorpus,knownTemplateExact,sameKey,records⟩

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

-- Close source receipts before introducing the dependent actual registry.
private theorem checkedGet {A F : Type} (result : Except F A)
    (ready : result.toOption.isSome = true) :
    result = .ok (result.toOption.get ready) := by
  cases result <;> simp [Except.toOption] at ready ⊢

private theorem knownRecordReady :
    (stableRecord .amended2018).toOption.isSome = true := by decide +kernel

private def knownRecord : Record Label Bindings :=
  (stableRecord .amended2018).toOption.get knownRecordReady

private theorem knownRecordExact : stableRecord .amended2018 = .ok knownRecord :=
  checkedGet _ knownRecordReady

private theorem currentRefReady :
    (articlePreparedWindows.referenceFor? .amended2018).isSome = true := by decide +kernel

private def currentRef := (articlePreparedWindows.referenceFor? .amended2018).get currentRefReady

private theorem currentRefExact :
    articlePreparedWindows.referenceFor? .amended2018 = some currentRef :=
  optionGetExact _ currentRefReady

private theorem knownRecordVerified :
    (knownRecord.site.matches key currentRef &&
      HistoricalCorpus.corpus sources key currentRef == some knownRecord.site &&
      knownRecord.tree.index.text == knownRecord.site.source.quotation) = true := by
  have checked := localRecordVerified_true
  unfold localRecordVerified at checked
  rw [currentRefExact, knownRecordExact] at checked
  exact Option.some.inj checked

/-- Abstract record attachment: both registered source and local independent
verification are required. No closed source or registry is unfolded here. -/
private theorem attachRecord (db : Registry Edition) (record : Record Label Bindings)
    (ref : Edition.Reference)
    (identified : db.reference .amended2018 = some ref)
    (registered : db.record key .amended2018 = .ok record)
    (verified : verify db key ref record = true) :
    ∃ (selected : Selected db key),
      db.atEdition key .amended2018 = .ok selected ∧ selected.record = record ∧ selected.edition = .amended2018 := by
  let selected : Selected db key := ⟨.amended2018,ref,record,identified,registered,verified⟩
  exact ⟨selected,db.atEdition_fromRecord key .amended2018 ref record identified registered verified,rfl,rfl⟩

/-- The actual selected-source witness from the canonical reader, with the
same exact local record. No proof of role resolution is inferred here. -/
private theorem actualSelectedAt2018WithEdition :
    ∃ (db : Registry Edition) (selected : Selected db key),
      HistoricalCorpus.registryFor sources = .ok db ∧
      db.atEdition key .amended2018 = .ok selected ∧
      stableRecord .amended2018 = .ok selected.record ∧ selected.edition = .amended2018 := by
  obtain ⟨db,built,refEq,corpusEq,records⟩ := actualStableRecord
  have identified : db.reference .amended2018 = some currentRef := by
    rw [refEq]
    exact currentRefExact
  have registered : db.record key .amended2018 = .ok knownRecord :=
    (records .amended2018).trans knownRecordExact
  have verified : verify db key currentRef knownRecord = true := by
    unfold verify
    rw [corpusEq]
    exact knownRecordVerified
  obtain ⟨selected,actual,recordEq,editionEq⟩ := attachRecord db knownRecord currentRef
    identified registered verified
  exact ⟨db,selected,built,actual,knownRecordExact.trans (congrArg Except.ok recordEq.symm),editionEq⟩

theorem actualSelectedAt2018 :
    ∃ (db : Registry Edition) (selected : Selected db key),
      HistoricalCorpus.registryFor sources = .ok db ∧
      db.atEdition key .amended2018 = .ok selected ∧
      stableRecord .amended2018 = .ok selected.record := by
  obtain ⟨db,s,built,chosen,recorded,_⟩ := actualSelectedAt2018WithEdition
  exact ⟨db,s,built,chosen,recorded⟩

private def localPlan : Option (CnLaw.Syntax.CompiledCondition Facts) :=
  (compileConditionIndex knownRecord.tree.index `arrestProtection).toOption.map Prod.fst

-- Compare the actual finite formula, not a closed higher-order evaluator.
-- The same located fold proves its complete shape and the ordinary status
-- evaluation is inherited by the generic compiler theorem.
private def arrestFormula : CnLaw.Syntax.ConditionFormula :=
  .negation (.conjunction
    (.disjunction (.disjunction
      (.atom `arrestProtection.procuratorateApproval)
      (.atom `arrestProtection.procuratorateDecision))
      (.atom `arrestProtection.courtDecision))
    (.atom `arrestProtection.publicSecurityExecution))

private theorem arrestFormulaExact :
    (proofConditionFormulaIndex knownRecord.tree.index `arrestProtection).toOption.map
      (fun receipt => receipt.1.1) = some arrestFormula := by decide +kernel

private theorem localPlanEvaluation (facts : Facts) :
    (localPlan.map fun plan => plan.evaluate facts) =
      some ((((facts `arrestProtection.procuratorateApproval).or
        (facts `arrestProtection.procuratorateDecision)).or
        (facts `arrestProtection.courtDecision)).and
        (facts `arrestProtection.publicSecurityExecution)).not := by
  have evaluated := compileConditionIndex_evaluate_fromFormula knownRecord.tree.index
    `arrestProtection arrestFormula arrestFormulaExact facts
  -- The only remaining reduction is the four named first-order formula atoms.
  simpa only [localPlan,Option.map_map,Function.comp_def,arrestFormula,CnLaw.Syntax.ConditionFormula.evaluate] using evaluated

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
  rw [localPlanEvaluation]
  simp only [procedureFacts]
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
    have sameRecord : knownRecord = s.record := Except.ok.inj (knownRecordExact.symm.trans recorded)
    unfold localPlan
    rw [sameRecord]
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

-- Read the already checked first-order condition receipt and each actual
-- raw input coordinate once, before introducing the dependent registry.
private theorem readyOfMapped {A B : Type} (value : Option A) (project : A → B)
    (expected : B) (known : value.map project = some expected) : value.isSome = true := by
  cases value with
  | none => simp at known
  | some value => rfl

private theorem rawReceiptReady :
    (proofConditionFormulaIndex knownRecord.tree.index `arrestProtection).toOption.isSome = true :=
  readyOfMapped _ _ arrestFormula arrestFormulaExact

private def rawReceipt :=
  (proofConditionFormulaIndex knownRecord.tree.index `arrestProtection).toOption.get rawReceiptReady
private theorem rawReceiptExact :
    proofConditionFormulaIndex knownRecord.tree.index `arrestProtection = .ok rawReceipt :=
  checkedGet _ rawReceiptReady

private def rawPlan : CnLaw.Syntax.CompiledCondition Facts :=
  ⟨fun facts => rawReceipt.1.1.evaluate facts,rawReceipt.1.2⟩
private theorem rawPlanExact :
    compileConditionIndex knownRecord.tree.index `arrestProtection = .ok (rawPlan,rawReceipt.2) := by
  rw [compileConditionIndex_formulaReceipt,rawReceiptExact] <;> rfl

private theorem rootNameReady :
    (knownRecord.tree.index.named[`arrestProtection]?).isSome = true := by decide +kernel
private def rootId := (knownRecord.tree.index.named[`arrestProtection]?).get rootNameReady
private theorem rootNameExact : knownRecord.tree.index.named[`arrestProtection]? = some rootId :=
  optionGetExact _ rootNameReady
private theorem rootNodeReady : (knownRecord.tree.index.nodes[rootId]?).isSome = true := by decide +kernel
private def rootNode := (knownRecord.tree.index.nodes[rootId]?).get rootNodeReady
private theorem rootNodeExact : knownRecord.tree.index.nodes[rootId]? = some rootNode :=
  optionGetExact _ rootNodeReady

private def rawInputResult := knownRecord.tree.index.conditionInputPoints rootId rawPlan.inputs rawReceipt.2
private theorem rawInputsCountChecked : rawInputResult.toOption.map List.length = some 4 := by
  decide +kernel
private theorem rawInputsReady : rawInputResult.toOption.isSome = true :=
  readyOfMapped _ List.length 4 rawInputsCountChecked
private def rawInputs := rawInputResult.toOption.get rawInputsReady
private theorem rawInputsExact : rawInputResult = .ok rawInputs := checkedGet _ rawInputsReady
private theorem rawInputsCount : rawInputs.length = 4 := by
  have counted := rawInputsCountChecked
  rw [rawInputsExact] at counted
  exact Option.some.inj counted

private def expectedOperandCoords : List (Lean.Name × Nat × Nat) :=
  [(`arrestProtection.procuratorateApproval,7,7),
   (`arrestProtection.procuratorateDecision,9,9),
   (`arrestProtection.courtDecision,14,14),
   (`arrestProtection.publicSecurityExecution,21,21)]

private theorem rawInputCoordinates :
    rawInputs.map (fun p => (p.name,p.ownerId,p.bindingId)) = expectedOperandCoords := by
  decide +kernel

private theorem rawInputNames : rawPlan.inputs = expectedOperandCoords.map (·.1) := by
  decide +kernel

-- The actual index accepts the real four inputs and rejects a swapped
-- name order or an invented same-owner location, before any legal facts.
#guard
  let index := knownRecord.tree.index
  (match index.conditionInputPoints rootId rawPlan.inputs.reverse rawReceipt.2 with
   | .error .invalidScope => true
   | _ => false) &&
  (match index.conditionInputPoints rootId rawPlan.inputs
    (rawReceipt.2.map fun (name,_) => (name,rootId)) with
   | .error .invalidScope => true
   | _ => false)

private theorem listFour {α : Type} (xs : List α) (size : xs.length = 4) :
    xs = [xs[0]'(by omega),xs[1]'(by omega),xs[2]'(by omega),xs[3]'(by omega)] := by
  cases xs with
  | nil => simp at size
  | cons a xs =>
    cases xs with
    | nil => simp at size
    | cons b xs =>
      cases xs with
      | nil => simp at size
      | cons c xs =>
        cases xs with
        | nil => simp at size
        | cons d xs =>
          cases xs with
          | nil => rfl
          | cons e xs => simp at size <;> omega

-- Seal the already verified raw source data before any dependent Selected
-- value is introduced. Every dependent field mentions one abstract record.
private theorem actualRawConditionPoints :
    ∃ (record : Record Label Bindings) (id : Nat) (node : Occurrence Label Bindings)
      (plan : CnLaw.Syntax.CompiledCondition Facts) (locations : List (Lean.Name × Nat))
      (points : List (ConditionInputPoint record.tree.index)),
      stableRecord .amended2018 = .ok record ∧
      record.tree.index.named[`arrestProtection]? = some id ∧
      record.tree.index.nodes[id]? = some node ∧
      compileConditionIndex record.tree.index `arrestProtection = .ok (plan,locations) ∧
      record.tree.index.conditionInputPoints id plan.inputs locations = .ok points ∧
      points.length = 4 ∧
      points.map (fun p => (p.name,p.ownerId,p.bindingId)) = expectedOperandCoords ∧
      plan.inputs = expectedOperandCoords.map (·.1) := by
  exact ⟨knownRecord,rootId,rootNode,rawPlan,rawReceipt.2,rawInputs,knownRecordExact,
    rootNameExact,rootNodeExact,rawPlanExact,rawInputsExact,rawInputsCount,rawInputCoordinates,rawInputNames⟩

private theorem actualConditionPoints :
    ∃ (db : Registry Edition) (selected : Selected db key)
      (root : Hit selected `arrestProtection) (located : LocatedConditionPlan selected),
      HistoricalCorpus.registryFor sources = .ok db ∧
      db.atEdition key .amended2018 = .ok selected ∧
      query selected `arrestProtection = .ok root ∧
      stableRecord .amended2018 = .ok selected.record ∧
      root.conditionPlan = .ok located ∧ located.inputs.length = 4 ∧
      located.inputs.map (fun p => (p.name,p.owner.id,p.binding.id)) = expectedOperandCoords ∧
      located.plan.inputs = expectedOperandCoords.map (·.1) ∧ selected.edition = .amended2018 := by
  obtain ⟨record,id,node,plan,locations,points,recorded,named,nodeFound,compiled,checked,count,coords,names⟩ :=
    actualRawConditionPoints
  obtain ⟨db,selected,built,selection,selectedRecord,editionEq⟩ := actualSelectedAt2018WithEdition
  have recordEq : selected.record = record := Except.ok.inj (selectedRecord.symm.trans recorded)
  subst record
  let root : Hit selected `arrestProtection := ⟨id,node,named,nodeFound⟩
  have actualCompiled : interpretLocated root = .ok (plan,locations) := by
    rw [interpretLocated_index]
    exact compiled
  have actualChecked : selected.record.tree.index.conditionInputPoints root.id
      plan.inputs locations = .ok points := checked
  obtain ⟨inputs,inputsBuilt,actualCoords⟩ := root.conditionInputs_fromIndex
    plan locations points actualCompiled actualChecked
  obtain ⟨located,actualPlan,planEq,inputsEq⟩ :=
    root.conditionPlan_fromInputs plan inputs inputsBuilt
  have exactCoords : located.inputs.map (fun p => (p.name,p.owner.id,p.binding.id)) =
      expectedOperandCoords := by rw [inputsEq]; exact actualCoords.trans coords
  have actualCount : located.inputs.length = 4 := by
    have counted := congrArg List.length exactCoords
    simpa [expectedOperandCoords] using counted
  have actualNames : located.plan.inputs = expectedOperandCoords.map (·.1) := by
    rw [planEq]; exact names
  exact ⟨db,selected,root,located,built,selection,root.query_exact,selectedRecord,actualPlan,actualCount,exactCoords,actualNames,editionEq⟩

-- Exact actual geometry coordinates, authenticated by one sparse row
-- witness and the already selected cursor reader (no separate raw tree).
private def actualGeometryIds : List Nat := [32,2,3,24,25,26,27,28,29,30,31]
private def actualGeometryRows : knownRecord.tree.index.CheckedSparseRows actualGeometryIds :=
  checked_sparse_rows% knownRecord.tree.index at actualGeometryIds
private theorem actualRootId : rootId = 32 := by decide +kernel
private theorem actualRootName :
    knownRecord.tree.index.named[`arrestProtection]? = some 32 := by
  rw [← actualRootId]; exact rootNameExact

-- The same certified cursor hydrates exactly the literal source row.
-- Decide only these closed projections, never a Selected or registry.
private def r32 := actualGeometryRows.rowAt 0 (by decide +kernel)
private def r2 := actualGeometryRows.rowAt 1 (by decide +kernel)
private def r3 := actualGeometryRows.rowAt 2 (by decide +kernel)
private def r24 := actualGeometryRows.rowAt 3 (by decide +kernel)
private def r25 := actualGeometryRows.rowAt 4 (by decide +kernel)
private def r26 := actualGeometryRows.rowAt 5 (by decide +kernel)
private def r27 := actualGeometryRows.rowAt 6 (by decide +kernel)
private def r28 := actualGeometryRows.rowAt 7 (by decide +kernel)
private def r29 := actualGeometryRows.rowAt 8 (by decide +kernel)
private def r30 := actualGeometryRows.rowAt 9 (by decide +kernel)
private def r31 := actualGeometryRows.rowAt 10 (by decide +kernel)

private def rawFocusValue : CnLaw.Syntax.SourcePayloadBinding :=
  (r29.row.value.getD []).head?.get (by decide +kernel)

private theorem closedGeometryFacts :
    r32.children = [2,3,30,31] ∧ r30.children = [24,25,29] ∧
    r29.children = [26,27,28] ∧ r32.row.grammar.category = .S ∧
    (([(2,r2),(3,r3),(30,r30),(31,r31)] :
      List (Nat × Occurrence Label Bindings)).filter
      (fun p => p.2.row.grammar.dependency == some .nsubj)).map Prod.fst = [2] ∧
    (([(2,r2),(3,r3),(30,r30),(31,r31)] :
      List (Nat × Occurrence Label Bindings)).filter (fun p =>
        p.2.row.grammar.category == .lex .VERB && p.2.row.grammar.dependency.isNone &&
          !p.2.row.grammar.adjunction)).map Prod.fst = [30] ∧
    (([(24,r24),(25,r25),(29,r29)] : List (Nat × Occurrence Label Bindings)).filter
      (fun p => p.2.row.grammar.category != .lex .PUNCT)).map Prod.fst = [24,29] ∧
    (r24.row.grammar.link == some .conditional && r24.row.grammar.category == .S &&
      r29.row.grammar.category == .lex .VERB && !r29.row.grammar.adjunction &&
      r29.row.grammar.dependency.isNone) = true ∧
    (([(26,r26),(27,r27),(28,r28)] : List (Nat × Occurrence Label Bindings)).filter
      (fun p => p.2.row.grammar.category == .lex .VERB)).map Prod.fst = [28] ∧
    (r28.children.isEmpty && r28.row.grammar.dependency.isNone) = true ∧
    r29.row.value = some [rawFocusValue] ∧
    (r29.row.grammar.references.filterMap fun link => match link with
      | .alias n .. => some n | _ => none) = [] ∧
    rawFocusValue.meaning = some (.modality .prohibition) ∧ r24.start ≤ 6 := by
  decide +kernel

-- Negative controls still exercise the actual original public reader:
-- a named normative focus or nominal subject is not the clause root.
#guard
  (show Option Bool from do
    let db ← (HistoricalCorpus.registryFor sources).toOption
    let s ← (db.atEdition key .amended2018).toOption
    let focus ← (query s `arrestProtection.arrestRuleFromTree).toOption
    let subject ← (query s `arrestProtection.citizenForArrest).toOption
    return (match focus.procedureGeometry with | .error .wrongSource => true | _ => false) &&
      (match subject.procedureGeometry with | .error .wrongSource => true | _ => false)) == some true

private theorem actualGeometryFromAttached :
    ∃ (db : Registry Edition) (selected : Selected db key)
      (root : Hit selected `arrestProtection) (located : LocatedConditionPlan selected)
      (geometry : ProcedureGeometry selected),
      HistoricalCorpus.registryFor sources = .ok db ∧
      db.atEdition key .amended2018 = .ok selected ∧ query selected `arrestProtection = .ok root ∧
      stableRecord .amended2018 = .ok selected.record ∧
      root.conditionPlan = .ok located ∧ located.inputs.length = 4 ∧
      root.procedureGeometry = .ok geometry ∧
      located.inputs.map (fun p => (p.name,p.owner.id,p.binding.id)) = expectedOperandCoords ∧
      located.plan.inputs = expectedOperandCoords.map (·.1) ∧ selected.edition = .amended2018 ∧
      geometry.condition.node.start ≤ 6 ∧ geometry.condition.id = 24 ∧ geometry.act.id = 28 := by
  obtain ⟨db,s,root,located,built,selection,rootBuilt,recorded,conditionBuilt,count,coords,names,editionEq⟩ :=
    actualConditionPoints
  have recordEq : s.record = knownRecord := Except.ok.inj (recorded.symm.trans knownRecordExact)
  have same : s.record.tree.index = knownRecord.tree.index :=
    congrArg (fun r : Record Label Bindings => r.tree.index) recordEq
  have actualNamed : s.record.tree.index.named[`arrestProtection]? = some 32 := by
    rw [same]; exact actualRootName
  have rootRead : root.id = 32 := Option.some.inj (root.bound.symm.trans actualNamed)
  let p32 := actualGeometryRows.cursorAtReady s same 0 32 rfl (by decide +kernel)
  let p2 := actualGeometryRows.cursorAtReady s same 1 2 rfl (by decide +kernel)
  let p3 := actualGeometryRows.cursorAtReady s same 2 3 rfl (by decide +kernel)
  let p24 := actualGeometryRows.cursorAtReady s same 3 24 rfl (by decide +kernel)
  let p25 := actualGeometryRows.cursorAtReady s same 4 25 rfl (by decide +kernel)
  let p26 := actualGeometryRows.cursorAtReady s same 5 26 rfl (by decide +kernel)
  let p27 := actualGeometryRows.cursorAtReady s same 6 27 rfl (by decide +kernel)
  let p28 := actualGeometryRows.cursorAtReady s same 7 28 rfl (by decide +kernel)
  let p29 := actualGeometryRows.cursorAtReady s same 8 29 rfl (by decide +kernel)
  let p30 := actualGeometryRows.cursorAtReady s same 9 30 rfl (by decide +kernel)
  let p31 := actualGeometryRows.cursorAtReady s same 10 31 rfl (by decide +kernel)

  obtain ⟨rootChildren,bodyChildren,focusChildren,rootCategory,subjectIds,bodyIds,branchIds,
    scope,actionIds,valid,rawDirect,rawAliases,meaning,rawStart⟩ := closedGeometryFacts
  have direct : p29.node.row.value = some [rawFocusValue] := rawDirect
  have aliases : (p29.node.row.grammar.references.filterMap fun link =>
    match link with | .alias n .. => some n | _ => none) = [] := rawAliases
  have modal := p29.modality_fromDirectPayload rawFocusValue .prohibition aliases direct meaning
  have operator : p29.normativeOperator = true := by
    simp [Cursor.normativeOperator,Cursor.annotatedModal,direct,modal]
  have rootEq : root.cursor = p32 := Cursor.eq_of_id _ _ rootRead
  obtain ⟨geometry,geometryBuilt,conditionEq,actEq⟩ :=
    root.procedureGeometry_fromCursorCoordinates p32 p30 p2 p24 p29 p28
      [p2,p3,p30,p31] [p24,p25,p29] [p26,p27,p28] .prohibition rootEq
      rootChildren bodyChildren focusChildren rootCategory subjectIds bodyIds branchIds scope
      actionIds valid modal operator
  exact ⟨db,s,root,located,geometry,built,selection,rootBuilt,recorded,conditionBuilt,count,
    geometryBuilt,coords,names,editionEq,by rw [conditionEq]; exact rawStart,
    by rw [conditionEq]; rfl,by rw [actEq]; rfl⟩

-- Proof discovery is a hint from the original strict reader on the
-- actual selected condition operands. The assembler checks each step
-- against the exact abstract selected source; an empty discovery fails.
private def strictRoleRoutes : List (List (Nat × Nat × List Nat × Bool)) :=
  (show Option (List (List (Nat × Nat × List Nat × Bool))) from do
    let db ← (HistoricalCorpus.registryFor sources).toOption
    let s ← (db.atEdition key .amended2018).toOption
    let root ← (query s `arrestProtection).toOption
    let located ← root.conditionPlan.toOption
    located.inputs.mapM fun input => input.binding.conditionSubjectWalkDiscovery.toOption).getD []

private theorem rawRoleIndexSize : knownRecord.tree.index.nodes.size = 33 := by
  decide +kernel

private theorem actualStrictRoles {db : Registry Edition} (s : Selected db key)
    (recorded : stableRecord .amended2018 = .ok s.record) :
    ∃ receipts : List (CheckedConditionActor s),
      receipts.map (fun r => (r.predicate.id,r.actor.id)) =
        [(7,6),(9,6),(14,13),(21,20)] := by
  have recordEq : s.record = knownRecord := Except.ok.inj (recorded.symm.trans knownRecordExact)
  have indexEq : s.record.tree.index = knownRecord.tree.index :=
    congrArg (fun r : Record Label Bindings => r.tree.index) recordEq
  have sizeEq : s.record.tree.index.nodes.size = 33 :=
    (congrArg (fun i : Index Label Bindings => i.nodes.size) indexEq).trans rawRoleIndexSize
  let receipts : List (CheckedConditionActor s) :=
    assemble_condition_actors strictRoleRoutes, s, knownRecord.tree.index, indexEq, 33, sizeEq
  exact ⟨receipts, by rfl⟩


-- One checked source roster for the three actor heads, four actual
-- condition predicates, and actual normative action.
private def rolePayloadIds : List Nat := [6,7,9,13,14,20,21,28]
private def rolePayloadRows : knownRecord.tree.index.CheckedSparseRows rolePayloadIds :=
  checked_sparse_rows% knownRecord.tree.index at rolePayloadIds

/-- Actual procedure success, with every original condition and role
resolved by the same selected source. Source, role and geometry receipts
are joined on the selected occurrence coordinates, not on spelling. -/
theorem actualProcedureAvailable :
    ∃ (db : Registry Edition) (selected : Selected db key)
      (root : Hit selected `arrestProtection) (p : Procedure selected),
      HistoricalCorpus.registryFor sources = .ok db ∧
      db.atEdition key .amended2018 = .ok selected ∧
      query selected `arrestProtection = .ok root ∧
      stableRecord .amended2018 = .ok selected.record ∧
      root.procedure = .ok p := by
  obtain ⟨db,s,root,located,geometry,built,selection,rootBuilt,recorded,conditionBuilt,
    count,geometryBuilt,coords,names,editionEq,start,finish,actId⟩ := actualGeometryFromAttached
  have recordEq : s.record = knownRecord := Except.ok.inj (recorded.symm.trans knownRecordExact)
  have same : s.record.tree.index = knownRecord.tree.index :=
    congrArg (fun r : Record Label Bindings => r.tree.index) recordEq
  obtain ⟨roles,roleCoords⟩ := actualStrictRoles s recorded
  have roleCount : roles.length = 4 := by
    have h := congrArg List.length roleCoords
    simpa using h
  let i0 := located.inputs[0]'(by omega)
  let i1 := located.inputs[1]'(by omega)
  let i2 := located.inputs[2]'(by omega)
  let i3 := located.inputs[3]'(by omega)
  let r0 := roles[0]'(by omega)
  let r1 := roles[1]'(by omega)
  let r2 := roles[2]'(by omega)
  let r3 := roles[3]'(by omega)
  have inputOrder : located.inputs = [i0,i1,i2,i3] := listFour _ count
  have roleOrder : roles = [r0,r1,r2,r3] := listFour _ roleCount
  rw [inputOrder] at coords
  simp only [expectedOperandCoords,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq,and_true] at coords
  rcases coords with ⟨⟨n0,o0,b0⟩,⟨n1,o1,b1⟩,⟨n2,o2,b2⟩,n3,o3,b3⟩
  rw [roleOrder] at roleCoords
  simp only [List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq,and_true] at roleCoords
  rcases roleCoords with ⟨⟨p0,a0⟩,⟨p1,a1⟩,⟨p2,a2⟩,p3,a3⟩
  obtain ⟨proc,court,procModel,procBearing,procRef,courtModel,courtBearing,courtRef⟩ :=
    PersonalFreedomRoleCertificate.actualAliasPayloads db built
  have procActual : db.model key s.edition `arrestProtection.procuratorateOrganization = .ok [proc] := by
    rw [editionEq]; exact procModel
  have courtActual : db.model key s.edition `arrestProtection.courtOrganization = .ok [court] := by
    rw [editionEq]; exact courtModel
  have actor0 := rolePayloadRows.aliasReferenceAt s same r0.actor 0 6 a0 rfl (by decide +kernel)
    `arrestProtection.procuratorateOrganization proc _ (by decide +kernel) procActual procBearing procRef
  have actor1 := rolePayloadRows.aliasReferenceAt s same r1.actor 0 6 a1 rfl (by decide +kernel)
    `arrestProtection.procuratorateOrganization proc _ (by decide +kernel) procActual procBearing procRef
  have actor2 := rolePayloadRows.aliasReferenceAt s same r2.actor 3 13 a2 rfl (by decide +kernel)
    `arrestProtection.courtOrganization court _ (by decide +kernel) courtActual courtBearing courtRef
  have actor3 := rolePayloadRows.directReferenceAt s same r3.actor 5 20 a3 rfl
    (by decide +kernel) (by decide +kernel)
    (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.public_security_organ"⟩) (by decide +kernel)
  have action0 := rolePayloadRows.directObjectAt s same i0.binding 1 7 b0 rfl
    (by decide +kernel) (by decide +kernel) ⟨"cn.constitution.art37.procuratorateApproval"⟩ (by decide +kernel)
  have action1 := rolePayloadRows.directObjectAt s same i1.binding 2 9 b1 rfl
    (by decide +kernel) (by decide +kernel) ⟨"cn.constitution.art37.procuratorateDecision"⟩ (by decide +kernel)
  have action2 := rolePayloadRows.directObjectAt s same i2.binding 4 14 b2 rfl
    (by decide +kernel) (by decide +kernel) ⟨"cn.constitution.art37.courtDecision"⟩ (by decide +kernel)
  have action3 := rolePayloadRows.directObjectAt s same i3.binding 6 21 b3 rfl
    (by decide +kernel) (by decide +kernel) ⟨"cn.constitution.art37.publicSecurityExecution"⟩ (by decide +kernel)
  have subject0 : i0.binding.conditionSubject = .ok r0.actor := by
    rw [Cursor.eq_of_id i0.binding r0.predicate (b0.trans p0.symm)]
    exact r0.actual
  have step0 := geometry.readStep_fromBounds i0 r0.actor _ _
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    subject0 actor0 action0
  have subject1 : i1.binding.conditionSubject = .ok r1.actor := by
    rw [Cursor.eq_of_id i1.binding r1.predicate (b1.trans p1.symm)]
    exact r1.actual
  have step1 := geometry.readStep_fromBounds i1 r1.actor _ _
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    subject1 actor1 action1
  have subject2 : i2.binding.conditionSubject = .ok r2.actor := by
    rw [Cursor.eq_of_id i2.binding r2.predicate (b2.trans p2.symm)]
    exact r2.actual
  have step2 := geometry.readStep_fromBounds i2 r2.actor _ _
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    subject2 actor2 action2
  have subject3 : i3.binding.conditionSubject = .ok r3.actor := by
    rw [Cursor.eq_of_id i3.binding r3.predicate (b3.trans p3.symm)]
    exact r3.actual
  have step3 := geometry.readStep_fromBounds i3 r3.actor _ _
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    subject3 actor3 action3

  let steps := [
    (geometry.readStep i0).toOption.get (by simp [step0,Except.toOption]),
    (geometry.readStep i1).toOption.get (by simp [step1,Except.toOption]),
    (geometry.readStep i2).toOption.get (by simp [step2,Except.toOption]),
    (geometry.readStep i3).toOption.get (by simp [step3,Except.toOption])]
  have reads : located.inputs.mapM geometry.readStep = .ok steps := by
    rw [inputOrder]
    simp [steps,List.mapM_cons,step0,step1,step2,step3,Except.toOption,bind,Except.bind] <;> rfl
  have exactNames : located.plan.inputs = located.inputs.map (·.name) := by
    rw [names,inputOrder]
    simp [expectedOperandCoords,n0,n1,n2,n3]
  have nonempty : located.plan.inputs.isEmpty = false := by
    rw [names]; rfl
  have distinct : (located.inputs.map fun i => i.binding.id).Nodup := by
    rw [inputOrder]
    simp [b0,b1,b2,b3]
  have action := rolePayloadRows.directObjectAt s same geometry.act 7 28 actId rfl
    (by decide +kernel) (by decide +kernel) ⟨"cn.constitution.art37.arrest"⟩ (by decide +kernel)
  obtain ⟨p,procedureBuilt,_⟩ := root.procedure_fromRoleReads geometry located steps _
    geometryBuilt conditionBuilt reads exactNames nonempty distinct action
  exact ⟨db,s,root,p,built,selection,rootBuilt,recorded,procedureBuilt⟩

end PersonalFreedomRecordCertificate
