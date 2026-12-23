-- @audit-support
import CnLawNormVerify.CheckedSentence
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»

/-! Check the selected printed models against the independent snapshot.
The requirement to pursue a violation does not specify a punishment. -/
namespace CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionRuleOfLaw
open CnLawNormVerify
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.Organization
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLawNormVerify.ArticleAlignment

-- Independently select the reviewed edition. The generated driver selects
-- by the compiled article window and must produce this very model.
def governance := (ruleOfLawStateHistory.ruleAt? .amended2018).get (by decide +kernel)
def unity := (legalUnity.modelAt .amended2018).get (by decide +kernel)
def supremacy := (constitutionalSupremacy.modelAt .amended2018).get (by decide +kernel)
def compliance := (complianceDuty.modelAt .amended2018).get (by decide +kernel)
def pursuit := (accountability.modelAt .amended2018).get (by decide +kernel)
def privilege := (noPrivilege.modelAt .amended2018).get (by decide +kernel)

private def key (s : String) : ObjectId := ⟨"cn.constitution.art5." ++ s⟩

private def validGovernance : Bool :=
  let m := governance.expected
  m.state == stateNature.subject && m.socialist == stateNature.ideology &&
  ruleOfLawState.governanceBasis.subject == key "governUnderLaw" &&
  ruleOfLawState.governanceBasis.property == key "governanceLegalBasis" &&
  ruleOfLawState.governedObject.subject == m.governing &&
  ruleOfLawState.governedObject.property == m.state &&
  ruleOfLawState.goalCharacter.subject == key "socialistRuleOfLawState" &&
  ruleOfLawState.goalCharacter.property == (m.socialist, key "ruleOfLawStateKind") &&
  ruleOfLawState.stateTasks.map (fun r => (r.participants true, r.property, r.participants false)) ==
    [(.inl m.state, key "implementRuleOfLaw", .inr (key "governUnderLaw")),
     (.inl m.state, key "buildRuleOfLawState", .inr (key "socialistRuleOfLawState"))]

private def validUnity : Bool :=
  let m := unity.expected
  m.state == stateNature.subject && m.system == key "socialistLegalSystem" &&
  legalUnity.systemCharacter.subject == m.system && legalUnity.systemCharacter.property == stateNature.ideology &&
  legalUnity.maintenanceTargets.map (fun r => (r.participants true, r.property, r.participants false)) ==
    [(.inl m.state, m.modality, .inr (m.system, key "legalSystemUnity")),
     (.inl m.state, m.modality, .inr (m.system, key "legalSystemDignity"))]

private def validSupremacy : Bool :=
  let m := supremacy.expected
  let kinds := [key "nationalLaw", key "administrativeRegulation", key "localRegulation"]
  m.quantified == .universal && m.each == .universal && m.rule.effect == m.modality &&
  [m.nationalLaw, m.administrativeRegulation, m.localRegulation] == kinds &&
  constitutionalSupremacy.regulationForQualifier (key "administrativeScope") == some m.administrativeRegulation &&
  constitutionalSupremacy.regulationForQualifier (key "localScope") == some m.localRegulation &&
  kinds.all fun kind =>
    constitutionalSupremacy.conflictStatus .established
      (fun candidate => if candidate == kind then .established else .negated)
      (fun boundary action => if boundary == key "constitution" && action == key "constitutionalConflict"
        then .established else .undetermined) == .established

private def validCompliance : Bool :=
  let m := compliance.expected
  let kinds := [key "stateOrgans", key "armedForces", key "politicalParties",
    key "socialAssociations", key "enterpriseAndInstitutionOrganizations"]
  m.quantified == .universal && [m.stateOrgans, m.armedForces, m.parties, m.associations, m.units] == kinds &&
  complianceDuty.stateOrganClassFor stateNature.subject == some m.stateOrgans &&
  [key "enterpriseOrganization", key "institutionOrganization"].all
    (fun k => complianceDuty.unitConstituent k == some m.units) &&
  kinds.all fun kind =>
    (complianceDuty.complianceForSubject .established ⟨"subject"⟩ fun candidate =>
      some (⟨"subject"⟩, if candidate == kind then .established else .negated)).any fun duties =>
        duties.map (fun r => (r.subject, r.property)) ==
          [key "constitution", key "complianceLaws"].map fun law => (law, key "complyWithLaw", m.modality)

private def validPursuit : Bool :=
  let m := pursuit.expected
  m.quantified == .universal && m.modality == m.rule.effect &&
  [key "constitution", key "complianceLaws"].all fun law =>
    accountability.accountabilityOutcomeFor .established ⟨"act"⟩ (fun source relation =>
      if source == law && relation == key "violatesApplicableLaw" then some (⟨"act"⟩, .established)
      else none) == (.established, some (m.modality, key "pursueAccountability"))

private def validPrivilege : Bool :=
  let m := privilege.expected
  m.subjects == .universal && m.each == .universal && m.modality == m.rule.effect &&
  [key "organizations", key "persons"].all fun who =>
    noPrivilege.privilegeStatus .established (fun c => if c == who then .established else .negated)
      (fun act obj rel laws =>
        if (act, obj, rel, laws) == (key "holdsPrivilege", key "extraLegalPrivilege",
            key "exceedsConstitutionAndLaws", [key "constitution", key "complianceLaws"])
        then .established else .undetermined) == .established

private def project (name : Lean.Name) (sentence : SentenceProjection) (kind : NKind) : Option Norm := do
  let [original] := article5.reviewProjection.sentences.filter (·.source == sentence.source) | none
  guard (original.tree.shape == sentence.tree.shape && original.key == sentence.key &&
    name == `CnLaw.Semantics.Constitution.RuleOfLaw ++ original.legacyDeclarationKey)
  if sentence.source == governance.reading.source || sentence.source == unity.reading.source then
    return ← simplePredication sentence kind
  if sentence.source == pursuit.reading.source then
    let [subject, comma, predicate, stop] := sentence.tree.children | none
    guard (Tree.tokens comma == ["，"] && Tree.tokens stop == ["。"])
    return { kind, who := String.join (Tree.tokens subject), what := String.join (Tree.tokens predicate),
             quote := sentence.source.quotation }
  -- 都 distributes the predicate over the quantified groups. It is not
  -- part of the extracted action. The role checks above require this scope.
  let [subject, predicate, stop] := sentence.tree.children | none
  let "都" :: action := (Tree.tokens predicate) | none
  guard ((Tree.tokens stop) == ["。"] && !action.isEmpty)
  return { kind, who := String.join (Tree.tokens subject), what := String.join action, quote := sentence.source.quotation }

def compareArticle (snapshot : Snapshot) (articles : List CompiledArticle)
    (payloads : List CompiledModality) :=
  let select := fun (declaration : Lean.Name) (valid : Bool) (expectedKind : NKind) => do
    guard valid
    let [row] := payloads.filter (·.sentence == declaration.getPrefix) | none
    guard (row.declaration == declaration && row.effect == expectedKind)
    some row
  let effects := [
    select ``ruleOfLawState.principle validGovernance ruleOfLawState.principle,
    select ``legalUnity.modality validUnity unity.expected.modality,
    select ``constitutionalSupremacy.modality validSupremacy supremacy.expected.modality,
    select ``complianceDuty.modality validCompliance compliance.expected.modality,
    select ``accountability.modality validPursuit pursuit.expected.modality,
    select ``noPrivilege.modality validPrivilege privilege.expected.modality
  ].filterMap id
  let results := comparePayloads snapshot articles effects project
  let expected := article5.reviewProjection.sentences.filter
    (·.source.provision.edition == governance.provision.edition)
  expected.map fun sentence =>
    let result := match results.filter (·.1 == sentence.source) with
      | [(_, answer)] => answer
      | _ => .unavailable
    (sentence.source, result)

def results (snapshot : Snapshot) :=
  compareArticle snapshot normverify_compiled_articles normverify_modalities

def evidence (source : LawSource.SourceText) (snapshot : Snapshot) :=
  CheckedSentence.evidence source snapshot (results snapshot)

def checkedEvidence {α : Type} (model reviewed : LegalModel α) (snapshot : Snapshot)
    (_same : model = reviewed := by rfl) :=
  evidence model.reading.source snapshot

def regressions {α : Type} (model reviewed : LegalModel α) (snapshot : Snapshot)
    (_same : model = reviewed := by rfl) :=
  CheckedSentence.regressions model snapshot evidence

end CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionRuleOfLaw
