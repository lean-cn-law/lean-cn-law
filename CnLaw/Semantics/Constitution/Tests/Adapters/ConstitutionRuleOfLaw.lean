-- @audit-support
import CnLaw.Kernel.Syntax.Query.SourceQueries.Cases
import CnLaw.Kernel.Syntax.Query.SourceQueries.PredicateCases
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
def governance := (ruleOfLawState.modelAt .amended2018).get (by decide +kernel)
def unity := (legalUnity.modelAt .amended2018).get (by decide +kernel)
def supremacy := (constitutionalSupremacy.modelAt .amended2018).get (by decide +kernel)
def compliance := (complianceDuty.modelAt .amended2018).get (by decide +kernel)
def pursuit := (accountability.modelAt .amended2018).get (by decide +kernel)
def privilege := (noPrivilege.modelAt .amended2018).get (by decide +kernel)

private def key (s : String) : ObjectId := ⟨"cn.constitution.art5." ++ s⟩

private def validGovernance : Bool :=
  ruleOfLawState.state == stateNature.subject && ruleOfLawState.socialist == stateNature.ideology &&
  ruleOfLawState.governing.predicate == some (key "governUnderLaw") &&
  (ruleOfLawState.governing.singleBindingAt? .obl).bind (·.value) == some (key "governanceLegalBasis") &&
  ruleOfLawState.governing.membersAt? .obj == some [stateNature.subject] &&
  ruleOfLawState.target.head == key "socialistRuleOfLawState" &&
  ruleOfLawState.target.qualifiers.length == 2 &&
  ruleOfLawState.target.qualifiers.contains stateNature.ideology &&
  ruleOfLawState.target.qualifiers.contains (key "ruleOfLawStateKind") &&
  ruleOfLawState.target.directQualifications.all (·.role == .compound) &&
  ruleOfLawState.stateTasks.map (·.predicate) ==
    [some (key "implementRuleOfLaw"), some (key "buildRuleOfLawState")] &&
  ruleOfLawState.stateTasks.all (fun frame => frame.membersAt? .nsubj == some [stateNature.subject]) &&
  (ruleOfLawState.stateTasks[0]?).any (fun frame => frame.clauseAt? .xcomp == some ruleOfLawState.governing.source) &&
  (ruleOfLawState.stateTasks[1]?).any (fun frame => frame.membersAt? .obj == some [key "socialistRuleOfLawState"])

private def validUnity : Bool :=
  legalUnity.state == stateNature.subject && legalUnity.institutionalSystem == key "socialistLegalSystem" &&
  legalUnity.modality == .duty &&
  unity.expected.modality? == some .duty && unity.expected.head == some ``legalUnity.modality &&
  unity.expected.membersAt? .nsubj == some [stateNature.subject] &&
  (unity.expected.argumentAt? .obj).any (fun argument =>
    argument.nominalFrames.map (·.head) == [key "legalSystemUnity", key "legalSystemDignity"] &&
    argument.nominalFrames.all (fun member =>
      member.qualifications.any (fun q => q.role == .nmod && q.modifier.value == legalUnity.institutionalSystem))) &&
  (legalUnity.systemCharacter.queryAt .amended2018).any fun query =>
    (query.evaluate SourceNodeCase.selected).toOption.any fun selected =>
      selected.model.expected.head == legalUnity.institutionalSystem &&
      selected.model.expected.qualifiers == [stateNature.ideology]

private def validSupremacy : Bool :=
  let m := supremacy.expected
  let kinds := [key "nationalLaw", key "administrativeRegulation", key "localRegulation"]
  constitutionalSupremacy.quantified == .universal && constitutionalSupremacy.each == .universal && m.rule.effect == constitutionalSupremacy.modality &&
  [constitutionalSupremacy.nationalLaw, constitutionalSupremacy.administrativeRegulation, constitutionalSupremacy.localRegulation] == kinds &&
  (constitutionalSupremacy.syntax.nominalFramesFor? ``constitutionalSupremacy.instruments).any (fun frames =>
    frames.any (fun frame => frame.head == constitutionalSupremacy.administrativeRegulation &&
      (frame.modifierAt? .compound).any (·.value == key "administrativeScope")) &&
    frames.any (fun frame => frame.head == constitutionalSupremacy.localRegulation &&
      (frame.modifierAt? .amod).any (·.value == key "localScope"))) &&
  kinds.all fun kind =>
    let facts : SourceConditionEvidence := ⟨fun source =>
      match source.role, source.content with
      | .root, .predicate frame =>
        FactStatus.ofBool (frame.membersAt? .obl == some [key "constitution"] &&
          frame.predicate == some (key "constitutionalConflict") && frame.modality? == some .prohibition)
      | .nsubj, _ => FactStatus.ofBool (source.binding.value == kind)
      | _, _ => .undetermined⟩
    (constitutionalSupremacy.rule.queryAt .amended2018).any fun query =>
      (query.evaluate (RuleCase.mk .established facts)).toOption.any fun answer =>
        answer.status == .established && answer.candidate.expected == .prohibition

private def validCompliance : Bool :=
  let kinds := [key "stateOrgans", key "armedForces", key "politicalParties",
    key "socialAssociations", key "enterpriseAndInstitutionOrganizations"]
  complianceDuty.quantified == .universal && [complianceDuty.stateOrgans, complianceDuty.armedForces, complianceDuty.parties, complianceDuty.associations, complianceDuty.units] == kinds &&
  complianceDuty.stateOrganClassFor stateNature.subject == some complianceDuty.stateOrgans &&
  [key "enterpriseOrganization", key "institutionOrganization"].all
    (fun k => complianceDuty.unitConstituent k == some complianceDuty.units) &&
  kinds.all fun kind =>
    (complianceDuty.complianceForSubject .established ⟨"subject"⟩ fun candidate =>
      some (⟨"subject"⟩, if candidate == kind then .established else .negated)).any fun duties =>
        duties.map (fun r => (r.subject, r.property)) ==
          [key "constitution", key "complianceLaws"].map fun law => (law, key "complyWithLaw", complianceDuty.modality)

private def validPursuit : Bool :=
  let m := pursuit.expected
  accountability.quantified == .universal && accountability.modality == m.rule.effect &&
  [key "constitution", key "complianceLaws"].all fun law =>
    accountability.accountabilityOutcomeFor .established ⟨"act"⟩ (fun source relation =>
      if source == law && relation == key "violatesApplicableLaw" then some (⟨"act"⟩, .established)
      else none) == (.established, some (accountability.modality, key "pursueAccountability"))

private def validPrivilege : Bool :=
  let m := privilege.expected
  noPrivilege.subjects == .universal && noPrivilege.each == .universal && noPrivilege.modality == m.rule.effect &&
  [key "organizations", key "persons"].all fun who =>
    (noPrivilege.rule.query.evaluate (⟨.established, {
      classify := fun c => if c == who then .established else .negated
      observe := fun frame =>
        if frame.governing.predicate == some (key "holdsPrivilege") && frame.object == key "extraLegalPrivilege" &&
          frame.qualifiers.any (fun qualifier => qualifier.predicate == some (key "exceedsConstitutionAndLaws") &&
            qualifier.membersAt? .obj == some [key "constitution", key "complianceLaws"])
        then .established else .undetermined
    }⟩ : RuleCase QualifiedPredicateEvidence)).toOption.any (·.status == .established)

private def project (name : Lean.Name) (sentence : SentenceProjection) (kind : NKind) : Option Norm := do
  let [original] := article5.reviewProjection.get.sentences.filter (·.source == sentence.source) | none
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
  let (subject, predicate, stop) ← match sentence.tree.children with
    | [clause, stop] => do
      let [subject, predicate] := clause.children | none
      pure (subject, predicate, stop)
    | [subject, predicate, stop] => some (subject, predicate, stop)
    | _ => none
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
    select ``legalUnity.modality validUnity legalUnity.modality,
    select ``constitutionalSupremacy.modality validSupremacy constitutionalSupremacy.modality,
    select ``complianceDuty.modality validCompliance complianceDuty.modality,
    select ``accountability.modality validPursuit accountability.modality,
    select ``noPrivilege.modality validPrivilege noPrivilege.modality
  ].filterMap id
  let results := comparePayloads snapshot articles effects project
  let expected := article5.reviewProjection.get.sentences.filter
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
