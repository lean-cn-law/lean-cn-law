-- @audit-support
import CnLaw.Kernel.Syntax.Query.SourceQueries.Cases
import CnLaw.Kernel.Syntax.Query.SourceQueries.GroupedNominalCases
import CnLawNormVerify.CheckedSentence
import CnLaw.Kernel.Syntax.Tree.SharedAdjunct
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«009-NaturalResources»

/-! Ownership with a statutory exception, two coordinated protective duties,
and a prohibition with independent alternatives for actors and actions. -/
namespace CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionResources
open CnLawNormVerify
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.Organization
open CnLaw.Semantics.Constitution.NaturalResources
open CnLaw.Semantics.Constitution.EconomicSystem (publicOwnershipFoundation)
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLawNormVerify.ArticleAlignment

def projection := article9.reviewProjection
def ownership := resourceOwnershipHistory.ruleAt ⟨.amended2018, by decide⟩
def duties := protectResourcesHistory.ruleAt ⟨.amended2018, by decide⟩
def ban := prohibitEncroachmentHistory.ruleAt ⟨.amended2018, by decide⟩

private def key (s : String) : ObjectId := ⟨"cn.constitution.art9." ++ s⟩

private def ownershipValid : Bool :=
  let groups := ["forest", "mountain", "grassland", "wasteland", "tidalFlat"].map key
  let decideFor := fun (kind : ObjectId) =>
    resourceOwnership.ownershipForLegalBasis
      (fun k => if k == resourceOwnership.resources || k == kind then .established else .negated)
  resourceOwnership.openExamples && resourceOwnership.quantified == .universal && resourceOwnership.state == stateNature.subject &&
    resourceOwnership.resources == key "naturalResources" && resourceOwnership.naturalCharacter == key "naturalCharacter" &&
    [resourceOwnership.mineralDeposit, resourceOwnership.waters] == [key "mineralDeposit", key "waters"] &&
    [resourceOwnership.forest, resourceOwnership.mountain, resourceOwnership.grassland, resourceOwnership.wasteland, resourceOwnership.tidalFlat] == groups &&
    [resourceOwnership.exceptionForest, resourceOwnership.exceptionMountain, resourceOwnership.exceptionGrassland, resourceOwnership.exceptionWasteland,
      resourceOwnership.exceptionTidalFlat] == groups &&
    resourceOwnership.defaultRelation == key "belongsByDefault" &&
    resourceOwnership.defaultOwnership.head == key "stateOwnership" &&
    (resourceOwnership.defaultOwnership.modifierAt? .nmod).map (·.value) == some resourceOwnership.state &&
    (resourceOwnership.defaultOwnership.query.evaluate AppositionCase.selected).toOption.any (fun results =>
      results.length == 1 && results.all fun result =>
        result.reading == some .specifies && result.apposition.governor.value == resourceOwnership.stateOwnerMode &&
        result.apposition.supplement.head == publicOwnershipFoundation.ownershipByAll &&
        (result.apposition.supplement.modifierAt? .nmod).map (·.value) == some publicOwnershipFoundation.allPeopleOwner) &&
    resourceOwnership.collectiveOwnerMode == key "legallyCollectiveOwnership" &&
    resourceOwnership.collectiveOwnershipCharacter.subject == resourceOwnership.collectiveOwnerMode &&
    resourceOwnership.collectiveOwnershipCharacter.property ==
      (key "belongsCollectively", publicOwnershipFoundation.collectiveOwner) &&
    [resourceOwnership.mineralDeposit, resourceOwnership.waters].all (fun kind =>
      decideFor kind (fun _ _ => .established) (fun _ => .established) == (.established, .negated)) &&
    groups.all fun kind =>
      decideFor kind (fun law rule =>
        if law == key "collectiveExceptionLaw" && rule == key "prescribesCollectiveException"
        then .established else .negated)
        (fun mode => if mode == resourceOwnership.collectiveOwnerMode then .established else .negated) ==
          (.negated, .established) &&
      decideFor kind (fun _ _ => .undetermined) (fun _ => .established) == (.undetermined, .undetermined) &&
      decideFor kind (fun _ _ => .established) (fun _ => .undetermined) == (.undetermined, .undetermined)

private def preserveFor9 (force : FactStatus) (classify qualifier : ObjectId → FactStatus) : FactStatus :=
  ((do
    let frame := protectResources.preservationFrame
    guard (frame.modality? == some .duty)
    let arg ← frame.argumentAt? .obj
    let status ← SourceNominalMember.evaluateChoice? arg.nominalStructure fun member => do
      let target ← member.frame?
      let [facet] := target.directQualifications | none
      guard (facet.role == .amod && facet.modifier.value == protectResources.precious)
      return (classify target.head).and (qualifier facet.modifier.value)
    return force.and status) : Option FactStatus).getD .undetermined

private def dutiesValid : Bool :=
  let m := duties.expected
  protectResources.state == stateNature.subject && protectResources.protectedResourceHead == resourceOwnership.resources &&
    protectResources.guarantee == m.reasonableUse.effect && protectResources.preservationFrame.modality? == some protectResources.protection &&
    m.reasonableUse.effect == .duty && protectResources.preservationFrame.modality? == some .duty &&
    (protectResources.reasonableUseTarget.queryAt .amended2018).any (fun query =>
      (query.evaluate SourceNodeCase.selected).toOption.any fun selected =>
        selected.model.expected.predicate == some (key "useNaturalResources") &&
        selected.model.expected.membersAt? .obj == some [protectResources.protectedResourceHead] &&
        (selected.model.expected.singleBindingAt? .advmod).any
          (fun binding => binding.value == some (key "reasonableUseQuality"))) &&
    protectResources.reasonableUseFor .established
      (fun resource => if resource == protectResources.protectedResourceHead then .established else .negated) == .established &&
    protectResources.precious == key "preciousSpeciesQualifier" && [protectResources.animal, protectResources.plant] == [key "animal", key "plant"] &&
    [protectResources.animal, protectResources.plant].all fun kind =>
      let query := preserveFor9 .established
        (fun k => if k == kind then .established else .negated)
      query (fun q => if q == protectResources.precious then .established else .negated) == .established &&
      query (fun _ => .undetermined) == .undetermined && query (fun _ => .negated) == .negated

private def banValid : Bool :=
  let m := ban.expected
  prohibitEncroachment.modality == m.rule.effect && m.rule.effect == .prohibition &&
    prohibitEncroachment.anyone == .universal && prohibitEncroachment.anyMeans == .universal && prohibitEncroachment.prohibitedResourceHead == resourceOwnership.resources &&
    [prohibitEncroachment.organization, prohibitEncroachment.person] == [key "organizations", key "persons"] &&
    prohibitEncroachment.prohibitedMeans.subject == key "anyMeansScope" &&
    [prohibitEncroachment.encroach, prohibitEncroachment.damage] == [key "encroachResources", key "damageResources"] &&
    prohibitEncroachment.prohibitedMeans.property == [prohibitEncroachment.encroach, prohibitEncroachment.damage] &&
    [prohibitEncroachment.organization, prohibitEncroachment.person].all fun actor => [prohibitEncroachment.encroach, prohibitEncroachment.damage].all fun act =>
      let query := prohibitEncroachment.prohibitionFor .established
        (fun k => if k == actor then .established else .negated)
        (fun k => if k == prohibitEncroachment.prohibitedResourceHead then .established else .negated)
      query (fun a target => if (a,target) == (act,prohibitEncroachment.prohibitedResourceHead) then .established else .negated)
        == .established && query (fun _ _ => .undetermined) == .undetermined

private def text (t : Tree) := String.join (Tree.tokens t)

private def qualified (t : Tree) : Bool := Id.run do
  let [modifier, head] := t.children | return false
  match modifier.value, head.value with
  | .phrase category attachment, .phrase _ .projection =>
    if category.linguistic == some .S then
      return category.dependency == some .acl && category.kind == some .modifier
    return attachment == .adjunction
  | _, _ => return false

private def project (name : Lean.Name) (s : SentenceProjection) (kind : NKind) : Option Norm := do
  let [original] := projection.sentences.filter (·.source == s.source) | none
  guard (original.key == s.key && original.tree.shape == s.tree.shape &&
    name == `CnLaw.Semantics.Constitution.NaturalResources ++ original.legacyDeclarationKey)
  let quote := s.source.quotation
  if s.source == ownership.reading.source then
    let [general, separator, exception, _] := s.tree.children | none
    let [subject, comma, predicate] := general.children | none
    let [restricted, except] := exception.children | none
    let [_, _, nominal] := predicate.children | none
    let [_, _, publicMode] := nominal.children | none
    guard (publicMode.value.cat.dependency == some .appos && qualified restricted &&
      text comma == "，" && text separator == "；" && text except == "除外")
    return {
      kind, who := text subject,
      what := text predicate ++ text separator ++ text exception,
      exc := [text restricted], quote }
  if s.source == duties.reading.source then
    let [_, predicate, _] := s.tree.children | none
    let [guarantee, _, preserve] := predicate.children | none
    let [_, use] := guarantee.children | none
    let [_, species] := preserve.children | none
    let [usePredicate] := use.children | none
    let [resource, quality, action] := usePredicate.children | none
    guard (preserve.value.cat.dependency == some .conj &&
      resource.value.cat.dependency == some .obj &&
      quality.value.cat.dependency == some .advmod &&
      action.value.cat.linguistic == some (.lex .VERB) && qualified species)
    return ← simplePredication s kind
  guard (s.source == ban.reading.source)
  let [predicate, _] := s.tree.children | none
  let [prohibition, clause] := predicate.children | none
  let [actor, conduct] := clause.children | none
  let edges := s.sharedAdjunctAttachments
  guard (edges.map (·.target) == [[0,1,1,1,0], [0,1,1,1,2]] &&
    edges.all fun e => e.source == [0,1,1,0] && e.distribution == .distributive)
  return { kind, who := text actor, what := text prohibition ++ text conduct, quote }

def compareArticle (snapshot : Snapshot) (articles : List CompiledArticle)
    (payloads : List CompiledModality) :=
  CheckedSentence.compareModalities snapshot articles payloads projection ownership.provision.edition project
    [([``resourceOwnership.classification], .definition, ownershipValid),
     ([``protectResources.guarantee, ``protectResources.protection], .duty, dutiesValid),
     ([``prohibitEncroachment.modality], .prohibition, banValid)]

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

end CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionResources
