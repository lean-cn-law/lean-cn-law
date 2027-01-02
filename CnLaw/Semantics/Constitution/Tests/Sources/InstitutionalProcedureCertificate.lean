-- @audit-tag institutional-procedure-certificate
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers
import CnLaw.Kernel.Syntax.Tree.Nominal
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

open CnLaw.Semantics.Constitution.Tests.Sources

namespace CnLaw.Semantics.Constitution.LocalOrgans
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.GeneralPrinciple CnLaw.Syntax.Static
open CnLaw.Semantics.OrganizationAuthority (npcOrgId npcscOrgId)

private def regionInputs := [CnLaw.Semantics.Constitution.Preamble.Paragraph05.preamble,article1,article2,EthnicRelations.article4,RuleOfLaw.article5,article30,article31]

-- Both hits are tied to the same actual registry and their provision keys.
-- This is test data, with no second interpreter or synthetic law records.
private structure RegionRead where
  registry : Registry Edition
  first : Selected registry (article31.key `establishSpecialRegion)
  second : Selected registry (article31.key `prescribeSpecialRegionSystem)
  establishment : Hit first `establishSpecialRegion
  prescription : Hit second `prescribeSpecialRegionSystem

private def readRegion : Option RegionRead := do
  let db ← (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.registryFor regionInputs).toOption
  let first ← (db.atEdition (article31.key `establishSpecialRegion) .amended2018).toOption
  let second ← (db.atEdition (article31.key `prescribeSpecialRegionSystem) .amended2018).toOption
  let establishment ← (query first `establishSpecialRegion).toOption
  let prescription ← (query second `prescribeSpecialRegionSystem).toOption
  return ⟨db,first,second,establishment,prescription⟩

private def establishmentSource : Option Bool := do
  let source ← readRegion
  let [state,predicate,_] ← source.establishment.cursor.children | none
  let [_,modal,action,target] ← predicate.children | none
  return (← state.objectId.toOption) == ⟨"cn-prc"⟩ && modal.modality == some .power &&
    action.identity == some ⟨"cn.constitution.art31.establishRegion"⟩ &&
    (← target.nominalHead.toOption).identity ==
      some ⟨"cn.category.administrative-division.special-administrative-region"⟩

-- The two checks use distinct term occurrences on the actual second hit.
-- Swapping their citations must fail even though both are present in the registry.
private def prescriptionSource : Option Bool := do
  let source ← readRegion
  let [_,process,_] ← source.prescription.cursor.children | none
  let [circumstance,actor,instrument,act] ← process.children | none
  let [_,legislator] ← actor.children | none
  let [_,law] ← instrument.children | none
  let citation ← (legislator.resolve `powerOrgans.npcTerm).toOption
  let legal ← (law.resolve `constitutionalSupremacy.nationalLawTerm).toOption
  guard (citation.targetKey == article2.key `powerOrgans &&
    citation.origin.objectReference.toOption == some (.object ⟨"cn-npc"⟩) &&
    legal.targetKey == RuleOfLaw.article5.key `constitutionalSupremacy &&
    legal.origin.identity == some ⟨"cn.legal.nationalLaw"⟩ &&
    act.identity == some ⟨"cn.constitution.art31.prescribeRegime"⟩ &&
    circumstance.node.row.grammar.adjunction)
  guard (citation.target.record.site.source.provision.law ==
      source.first.record.site.source.provision.law &&
    citation.target.record.site.source.provision.edition == source.first.record.site.source.provision.edition &&
    legal.target.record.site.source.provision.law == source.second.record.site.source.provision.law &&
    legal.target.record.site.source.provision.edition == source.second.record.site.source.provision.edition)
  return (legislator.resolve `constitutionalSupremacy.nationalLawTerm).toOption.isNone &&
    (law.resolve `powerOrgans.npcTerm).toOption.isNone

private theorem establishmentSource_exact : establishmentSource = some true := by
  decide +kernel

private theorem prescriptionSource_exact : prescriptionSource = some true := by
  decide +kernel

private abbrev Plan := CompiledCondition CnLaw.Syntax.Static.Facts

private def establishmentPlan : Option Plan := do
  let source ← readRegion
  (interpret source.establishment).toOption

private def prescriptionPlan : Option Plan := do
  let source ← readRegion
  (interpret source.prescription).toOption

private def procedurePlans : Option (Plan × Plan) := do
  guard (← establishmentSource)
  guard (← prescriptionSource)
  return (← establishmentPlan, ← prescriptionPlan)

-- This is an independent specification of the actual source's predicate
-- shapes, not a second compiler or replacement for its selected provenance.
-- The arbitrary fact function stays symbolic in the expensive equality.
private def expectedPlans :
    CompiledCondition CnLaw.Syntax.Static.Facts × CompiledCondition CnLaw.Syntax.Static.Facts :=
  (⟨fun facts => facts `establishSpecialRegion.requirement,
      [`establishSpecialRegion.requirement]⟩,
   ⟨fun facts =>
      ((facts `prescribeSpecialRegionSystem.circumstances).and
        (facts `prescribeSpecialRegionSystem.legislator)).and
        (facts `prescribeSpecialRegionSystem.law),
      [`prescribeSpecialRegionSystem.circumstances,
        `prescribeSpecialRegionSystem.legislator,`prescribeSpecialRegionSystem.law]⟩)

-- Independent finite formula and input-order specification. The status
-- projection of the same actual fold proves the original arbitrary-facts
-- plans without comparing two closed registry-dependent closures.
private def expectedFormulas : (ConditionFormula × List Lean.Name) ×
    (ConditionFormula × List Lean.Name) :=
  ((.atom `establishSpecialRegion.requirement,[`establishSpecialRegion.requirement]),
   (.conjunction (.conjunction (.atom `prescribeSpecialRegionSystem.circumstances)
      (.atom `prescribeSpecialRegionSystem.legislator))
      (.atom `prescribeSpecialRegionSystem.law),
    [`prescribeSpecialRegionSystem.circumstances,`prescribeSpecialRegionSystem.legislator,
      `prescribeSpecialRegionSystem.law]))

private def actualFormulas : Option ((ConditionFormula × List Lean.Name) ×
    (ConditionFormula × List Lean.Name)) := do
  let source ← readRegion
  let first ← (proofConditionStatusFormulaIndex source.first.record.tree.index
    `establishSpecialRegion).toOption
  let second ← (proofConditionStatusFormulaIndex source.second.record.tree.index
    `prescribeSpecialRegionSystem).toOption
  return (first,second)

private theorem actualFormulas_exact : actualFormulas = some expectedFormulas := by decide +kernel

private theorem sourcePlans_exact :
    establishmentPlan = some expectedPlans.1 ∧ prescriptionPlan = some expectedPlans.2 := by
  have checked := actualFormulas_exact
  cases found : readRegion with
  | none => simp [actualFormulas,found] at checked
  | some source =>
    cases first : proofConditionStatusFormulaIndex source.first.record.tree.index
        `establishSpecialRegion with
    | error issue => simp [actualFormulas,found,first,Except.toOption] at checked
    | ok formula1 =>
      cases second : proofConditionStatusFormulaIndex source.second.record.tree.index
          `prescribeSpecialRegionSystem with
      | error issue => simp [actualFormulas,found,first,second,Except.toOption] at checked
      | ok formula2 =>
        have receiptEq : (formula1,formula2) = expectedFormulas := by
          simpa [actualFormulas,found,first,second,Except.toOption] using checked
        have firstEq : formula1 = expectedFormulas.1 := congrArg Prod.fst receiptEq
        have secondEq : formula2 = expectedFormulas.2 := congrArg Prod.snd receiptEq
        constructor
        · unfold establishmentPlan
          rw [found]
          change (interpret source.establishment).toOption = some expectedPlans.1
          rw [interpret_status_index,compileConditionStatusIndex_formulaReceipt,first,firstEq] <;> rfl
        · unfold prescriptionPlan
          rw [found]
          change (interpret source.prescription).toOption = some expectedPlans.2
          rw [interpret_status_index,compileConditionStatusIndex_formulaReceipt,second,secondEq] <;> rfl

private theorem establishmentPlan_exact : establishmentPlan = some expectedPlans.1 :=
  sourcePlans_exact.1
private theorem prescriptionPlan_exact : prescriptionPlan = some expectedPlans.2 :=
  sourcePlans_exact.2

private theorem procedurePlans_exact : procedurePlans = some expectedPlans := by
  unfold procedurePlans
  rw [establishmentSource_exact, prescriptionSource_exact,
    establishmentPlan_exact, prescriptionPlan_exact]
  rfl

private def checkPlans (firstPlan secondPlan : CompiledCondition CnLaw.Syntax.Static.Facts) :
    Option Bool := do
  let states := [FactStatus.established,.negated,.undetermined]
  guard (firstPlan.inputs == [`establishSpecialRegion.requirement] &&
    secondPlan.inputs == [`prescribeSpecialRegionSystem.circumstances,
      `prescribeSpecialRegionSystem.legislator,`prescribeSpecialRegionSystem.law])
  guard (states.all fun status =>
    firstPlan.evaluate (fun _ => status) == specialRegionEstablishment status &&
    states.all fun actorEvidence => states.all fun formEvidence =>
      secondPlan.evaluate (fun input =>
        if input == `prescribeSpecialRegionSystem.circumstances then status
        else if input == `prescribeSpecialRegionSystem.legislator then actorEvidence
        else if input == `prescribeSpecialRegionSystem.law then formEvidence
        else .undetermined) == status.and (actorEvidence.and formEvidence))
  return states.all fun status =>
    [true,false].all fun isCongress => [true,false].all fun isLaw =>
      secondPlan.evaluate (fun input =>
        if input == `prescribeSpecialRegionSystem.circumstances then status
        else if input == `prescribeSpecialRegionSystem.legislator then FactStatus.ofBool isCongress
        else if input == `prescribeSpecialRegionSystem.law then FactStatus.ofBool isLaw
        else .undetermined) ==
      specialRegionSystem (if isCongress then npcOrgId else npcscOrgId)
        (if isLaw then .law else .administrativeRegulation) status

private def procedureCertificate : Option Bool := do
  let (firstPlan, secondPlan) ← procedurePlans
  checkPlans firstPlan secondPlan

-- Rewriting by the checked symbolic plan avoids re-normalizing the source
-- registry for the finite truth matrix. The original theorem and checks remain.
private theorem certifiedProcedure : procedureCertificate = some true := by
  unfold procedureCertificate
  rw [procedurePlans_exact]
  decide +kernel

-- The same equality proves the source plan for arbitrary evidence rather
-- than requiring a chosen example or a fixed evidence table.
private theorem procedureForArbitraryFacts (facts : CnLaw.Syntax.Static.Facts) :
    procedurePlans.map (fun plans => (plans.1.evaluate facts, plans.2.evaluate facts)) =
      some (facts `establishSpecialRegion.requirement,
        ((facts `prescribeSpecialRegionSystem.circumstances).and
          (facts `prescribeSpecialRegionSystem.legislator)).and
          (facts `prescribeSpecialRegionSystem.law)) := by
  rw [procedurePlans_exact]
  rfl

#print axioms establishmentSource_exact
#print axioms prescriptionSource_exact
#print axioms establishmentPlan_exact
#print axioms prescriptionPlan_exact
#print axioms procedurePlans_exact
#print axioms procedureForArbitraryFacts
-- Retain the original kernel-checked certificate and audit its assumptions.
#print axioms certifiedProcedure

end CnLaw.Semantics.Constitution.LocalOrgans
