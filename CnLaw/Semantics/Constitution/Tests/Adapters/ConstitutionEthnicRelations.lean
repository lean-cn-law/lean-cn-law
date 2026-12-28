-- @audit-support
import CnLawNormVerify.CheckedSentence
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»

/-! Check the equality principle, both state duties, territorial unity and freedoms.
The place in the autonomy clause is a topic. The protected group in the ban
is a target. Neither supplies the missing actor of a concrete exercise. -/
namespace CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionEthnicRelations
open CnLawNormVerify
open CnLaw CnLaw.Syntax CnLaw.Objects
open CnLaw.Semantics.Constitution.EthnicRelations
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLawNormVerify.ArticleAlignment

def equality := ethnicEqualityHistory.ruleAt ⟨.amended2018, by decide⟩
def protection := protectionAndRelations.modelInEdition ⟨.amended2018, by decide⟩
def assistance := minorityDevelopmentHistory.ruleAt ⟨.amended2018, by decide⟩
def areas := autonomousAreasInStateHistory.ruleAt ⟨.amended2018, by decide⟩
def freedoms := culturalFreedomsHistory.ruleAt ⟨.amended2018, by decide⟩

private def id4 (key : String) : ObjectId := ⟨"cn.constitution.art4." ++ key⟩

private def equalityEffect : Option NKind := do
  let group := id4 "testGroup"
  guard (ethnicEquality.state == stateNature.subject && ethnicEquality.community == id4 "ethnicCommunities" &&
    ethnicEquality.quantifier == .universal && ethnicEquality.relation == id4 "equalStanding")
  let standing ← ethnicEquality.equalStandingFor (fun h category =>
    if h == group && category == ethnicEquality.community then .established else .undetermined) group
  guard (standing.subject == group && standing.property == ethnicEquality.relation)
  guard ([Organization.FactStatus.negated, .undetermined].all fun status =>
    (ethnicEquality.equalStandingFor (fun _ _ => status) group).isNone)
  return ethnicEquality.principle

private def protectionEffect : Option NKind := do
  let [protect, maintain, develop] := protection.expected | none
  let frames := protection.expected
  guard (frames.all (fun frame => frame.membersAt? .nsubj == some [stateNature.subject]) &&
    frames.map (·.predicate) == [some (id4 "protectRightsInterests"), some (id4 "maintainRelations"), some (id4 "developRelations")])
  let arguments ← protect.argumentAt? .obj
  guard (arguments.nominalFrames.map (·.head) == [id4 "protectedRights", id4 "protectedInterests"] &&
    arguments.nominalFrames.all (fun nominal =>
      (nominal.modifierAt? .nmod).any (fun owner => owner.value == id4 "ethnicMinorities" &&
        nominal.quantifierAt? owner.source == some .universal) &&
      (nominal.modifierAt? .amod).map (·.value) == some (id4 "lawful")))
  for frame in [maintain, develop] do
    let argument ← frame.argumentAt? .obj
    let [relation] := argument.nominalFrames | none
    guard (relation.head == id4 "interethnicRelations" &&
      (relation.modifierAt? .nmod).any (fun owner => owner.value == id4 "ethnicCommunities" &&
        relation.quantifierAt? owner.source == some .universal) &&
      (relation.directQualifications.filter (·.role == .amod)).map (·.modifier.value) ==
        [id4 "equalStanding", id4 "ethnicUnity", id4 "mutualAssistance", id4 "harmony"])
  return protectionAndRelations.responsibility

private def assistanceEffect : Option NKind := do
  let tree := minorityDevelopment.syntax
  let frame ← tree.localPredicateFrame?
  let grounds ← frame.argumentAt? .advmod
  let beneficiary ← frame.argumentAt? .obj
  let [area] := beneficiary.nominalFrames | none
  let [kind] := frame.scopedModalities.map (·.value) | none
  let groups := id4 "ethnicMinorities"
  guard (frame.subjectBinding?.bind (·.value) == some stateNature.subject &&
    frame.predicate == some (id4 "assistDevelopment") &&
    area.head == id4 "ethnicMinorityAreas" && area.qualifiers == [groups] &&
    (area.quantifierAt? area.headBinding.source).any (· == .universal))
  guard (grounds.nominalFrames.map (·.head) == [id4 "minorityFeatures",id4 "minorityNeeds"] &&
    grounds.nominalFrames.all (fun nominal =>
      (nominal.modifierAt? .nmod).any (fun owner => owner.value == groups &&
        (nominal.quantifierAt? owner.source).any (· == .universal))))
  let address ← frame.clauseAt? .xcomp
  let goal ← tree.predicateFrameAt? address
  let development ← goal.qualifiedObject?
  guard (goal.predicate == some (id4 "accelerateDevelopment") &&
    goal.subjectBinding?.isNone && development.head == id4 "minorityAreaDevelopment" &&
    development.qualifiers == [id4 "economicDevelopment",id4 "culturalDevelopment"])
  return kind

private def areaEffect : Option NKind := do
  let link ← autonomousAreasInState.partOfState
  guard (autonomousAreasInState.classifiedAreas ==
      [⟨"cn.category.administrative-division.autonomous-region"⟩,
       ⟨"cn.category.administrative-division.autonomous-prefecture"⟩,
       ⟨"cn.category.administrative-division.autonomous-county"⟩] &&
    autonomousAreasInState.quantifier == .universal && autonomousAreasInState.state == stateNature.subject &&
    link.participants true == .inl autonomousAreasInState.classifiedAreas && link.participants false == .inr autonomousAreasInState.state &&
    link.property == (id4 "inseparablePartOfState", id4 "territorialSeparation", false) &&
    autonomousAreasInState.separability == id4 "possibilityOfSeparation")
  return autonomousAreasInState.classification

private def freedomEffect : Option NKind := do
  guard (culturalFreedoms.holders == id4 "ethnicCommunities" &&
    culturalFreedoms.languageModality == culturalFreedoms.customsModality &&
    culturalFreedoms.languageCoordination == .unorderedAddition &&
    culturalFreedoms.customsCoordination == .disjunction)
  -- The same holder must own the objects in both branches. The witness
  -- instantiates a model query only. It asserts no real-world membership.
  let holder := id4 "testHolder"
  let membership := fun person kind =>
    if person == holder && kind == culturalFreedoms.holders then CnLaw.Organization.FactStatus.established
    else .undetermined
  let some [language, customs] := culturalFreedoms.freedomsFor membership holder | none
  guard (language.participants true == .inl holder &&
    language.participants false == .inr (holder, id4 "languageScript") &&
    language.property == (id4 "languageScriptFreedom", [id4 "useLanguageScript", id4 "developLanguageScript"]) &&
    customs.participants true == .inl holder &&
    customs.participants false == .inr (holder, id4 "customaryPractice") &&
    customs.property == (id4 "customsFreedom", [id4 "retainCustoms", id4 "reformCustoms"]))
  return culturalFreedoms.languageModality

private def project (name : Lean.Name) (sentence : SentenceProjection) (kind : NKind) : Option Norm := do
  let [original] := article4.reviewProjection.sentences.filter (·.source == sentence.source) | none
  guard (sentence.tree.shape == original.tree.shape && sentence.key == original.key &&
    name == `CnLaw.Semantics.Constitution.EthnicRelations ++ original.legacyDeclarationKey)
  if sentence.source == assistance.reading.source then
    -- The basis modifies the act of assistance. Preserve it in the predicate
    -- with the two purposes, without adding a condition for eligibility.
    let [state, basis, comma, help, stop] := sentence.tree.children | none
    guard ((Tree.tokens comma) == ["，"] && (Tree.tokens stop) == ["。"])
    let who := String.join (Tree.tokens state)
    let what := String.join ((Tree.tokens basis) ++ (Tree.tokens comma) ++ (Tree.tokens help))
    guard (who ++ what ++ "。" == sentence.source.quotation)
    return { kind, who, what, quote := sentence.source.quotation }
  guard ([equality.reading.source, protection.reading.source, areas.reading.source,
    freedoms.reading.source].contains sentence.source)
  simplePredication sentence kind

/-- Keep the seven sentence positions, including unsupported roles. The
two coordinated freedoms supply one effect only if both branches resolve. -/
def compareArticle (snapshot : Snapshot) (articles : List CompiledArticle)
    (payloads : List CompiledModality) :=
  let select := fun (first : Lean.Name) (others : List Lean.Name) (effect : Option NKind) => do
    let kind ← effect
    let seen := payloads.filter (·.sentence == first.getPrefix)
    let required := first :: others
    guard (seen.length == required.length && required.all fun name =>
      (seen.filter (·.declaration == name)).length == 1)
    guard (seen.all (·.effect == kind))
    seen.head?
  let effects := [
    select ``ethnicEquality.principle [] equalityEffect,
    select ``protectionAndRelations.responsibility [] protectionEffect,
    select ``minorityDevelopment.responsibility [] assistanceEffect,
    select ``autonomousAreasInState.classification [] areaEffect,
    select ``culturalFreedoms.languageModality [``culturalFreedoms.customsModality] freedomEffect
  ].filterMap id
  let results := comparePayloads snapshot articles effects project
  let expected := article4.reviewProjection.sentences.filter
    (·.source.provision.edition == areas.provision.edition)
  expected.map fun sentence =>
    let result := match results.filter (·.1 == sentence.source) with
      | [(_, answer)] => answer
      | _ => .unavailable
    (sentence.source, result)

def evidence (source : LawSource.SourceText) (snapshot : Snapshot) : List RecordEvidence := Id.run do
  let results := compareArticle snapshot normverify_compiled_articles normverify_modalities
  return CheckedSentence.evidence source snapshot results

def checkedEvidence {α : Type} (model reviewed : LegalModel α) (snapshot : Snapshot)
    (_same : model = reviewed := by rfl) : List RecordEvidence :=
  evidence model.reading.source snapshot

/-- The generated driver must provide the exact compiled edition model.
Equal quotations on different models cannot establish this equality. -/
def regressions {α : Type} (model reviewed : LegalModel α) (snapshot : Snapshot)
    (_same : model = reviewed := by rfl) : List Bool :=
  CheckedSentence.regressions model snapshot evidence

end CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionEthnicRelations
