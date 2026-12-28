-- @audit-support
import CnLaw.Kernel.Syntax.Query.SourceQueries.Cases
import CnLawNormVerify.CheckedSentence
import CnLaw.Kernel.Syntax.Tree.SharedAdjunct
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«008-CollectiveEconomy»

/-! 分类、受限权利和国家职责分别核对。「实行」给出了体制及其特征，
没有给出将该关系判作定义的模态。保留该句，不从独立抽取补入模态。 -/
namespace CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionCollective
open CnLawNormVerify
open CnLaw CnLaw.Syntax CnLaw.Objects
open CnLaw.Semantics.Constitution.CollectiveEconomy
open CnLaw.Semantics.Constitution.EconomicSystem (publicOwnershipFoundation)
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLawNormVerify.ArticleAlignment

def projection := article8.reviewProjection
def rural := ruralCooperatives.modelInEdition ⟨.amended2018, by decide⟩
def rights := boundedRuralRightsHistory.ruleAt ⟨.amended2018, by decide⟩
def urban := urbanCooperativesHistory.ruleAt ⟨.amended2018, by decide⟩
def protection := protectAndSupportHistory.ruleAt ⟨.amended2018, by decide⟩

private def key (s : String) : ObjectId := ⟨"cn.constitution.art8." ++ s⟩

-- Verify the actual nominal compound within the independently compared sentence.
private def nominalQualifiers (source : LawSource.SourceText) (region : String) : Bool :=
  projection.sentences.any fun sentence => sentence.source == source &&
    sentence.tree.subtrees.any fun node =>
      Tree.tokens node == [region, "集体", "经济", "组织"] &&
      node.children.map Tree.tokens == [[region], ["集体"], ["经济"], ["组织"]] &&
      (node.children.take 3).all (fun child => child.value.cat.dependency == some .compound)

private def ruralValid : Bool :=
  let (prior, examples, subject, category, isOpen, area) := rural.expected
  prior.isEmpty && area == some (key "ruralContext") &&
    subject == key "ruralCooperativeEconomy" && isOpen &&
    examples == ["productionCooperation", "supplyCooperation", "creditCooperation",
      "consumerCooperation"].map key &&
    category == publicOwnershipFoundation.collectiveOwnership &&
    ruralCooperatives.ways == key "cooperativeForms" &&
    ruralCooperatives.cooperationCharacter == key "cooperationCharacter"

private def urbanValid : Bool :=
  let category := publicOwnershipFoundation.collectiveOwnership
  let form := key "urbanCooperativeEconomy"
  let aspects := [key "industryDomain", key "cooperativeForms", key "cooperationCharacter"]
  let query := urbanCooperatives.ownershipForIndustryScope false
  urbanCooperatives.urban == key "urbanArea" && urbanCooperatives.form == form && urbanCooperatives.category == category &&
    urbanCooperatives.quantified == .universal && urbanCooperatives.openIndustries &&
    [urbanCooperatives.handicrafts, urbanCooperatives.industry, urbanCooperatives.construction, urbanCooperatives.transport, urbanCooperatives.commerce, urbanCooperatives.services] ==
      ["handicrafts", "industry", "construction", "transport", "commerce", "services"].map key &&
    urbanCooperatives.classifiedOwnershipCharacter.subject == category &&
    urbanCooperatives.classifiedOwnershipCharacter.property ==
      (stateNature.ideology, publicOwnershipFoundation.workersAsGroup,
       publicOwnershipFoundation.collectiveOwner, publicOwnershipFoundation.economicDomain) &&
    query (fun area => if area == urbanCooperatives.urban then .established else .negated)
      (fun aspect target => if target == form && aspects.contains aspect then .established else .negated)
      == (.established, some category) &&
    [Organization.FactStatus.negated, .undetermined].all (fun status =>
      query (fun _ => status) (fun _ _ => .established) == (status, none)) &&
    aspects.all fun missing =>
      query (fun _ => .established) (fun a _ => if a == missing then .undetermined else .established)
        == (.undetermined, none)

private def rightsValid : Bool :=
  let m := rights.expected
  let pairs := [(boundedRuralRights.operate, boundedRuralRights.land), (boundedRuralRights.operate, boundedRuralRights.hill), (boundedRuralRights.operate, boundedRuralRights.sidelineHead), (boundedRuralRights.raise, boundedRuralRights.livestock)]
  let basis := (boundedRuralRights.scopeLaw, boundedRuralRights.scopePrescription)
  let check := fun eligible sourced within action target =>
    (boundedRuralRights.rule.query.evaluate (⟨.established,
      ⟨eligible, some sourced, within, action, target⟩⟩ : RuleCase ActivityRangeEvidence)).toOption.map (·.status)
  let participant := fun (h r g : ObjectId) =>
    if (h,r,g) == (boundedRuralRights.holder, boundedRuralRights.participates, boundedRuralRights.participatingOrganization)
    then Organization.FactStatus.established else .negated
  let statute := fun (law rule : ObjectId) =>
    if (law,rule) == basis then Organization.FactStatus.established else .negated
  boundedRuralRights.holder == key "participatingRuralWorker" && boundedRuralRights.participates == key "participatesInRuralCollective" &&
    boundedRuralRights.participatingOrganization == key "ruralCollectiveEconomicOrganization" &&
    boundedRuralRights.participatingOrganization == ruralOperatingSystem.actor &&
    nominalQualifiers rights.reading.source "农村" &&
    boundedRuralRights.rightsRuralScope == key "ruralScope" &&
    boundedRuralRights.rightsCollectiveScope == publicOwnershipFoundation.collectiveOwnership &&
    boundedRuralRights.rightsEconomicScope == publicOwnershipFoundation.economicDomain &&
    boundedRuralRights.modality == m.rule.effect && boundedRuralRights.modality == .right &&
    boundedRuralRights.statutoryScope == key "statutoryActivityScope" &&
    basis == (key "applicableScopeLaw", key "prescribedScope") &&
    [boundedRuralRights.operate, boundedRuralRights.land, boundedRuralRights.hill, boundedRuralRights.sidelineHead, boundedRuralRights.raise, boundedRuralRights.livestock] ==
      ["householdOperation", "retainedPlot", "retainedHill", "householdSideline",
       "raiseRetainedLivestock", "retainedLivestock"].map key &&
    [boundedRuralRights.operate, boundedRuralRights.raise].all (fun act =>
      [boundedRuralRights.land, boundedRuralRights.hill, boundedRuralRights.sidelineHead, boundedRuralRights.livestock].all fun target =>
        check participant statute (fun _ _ _ => .established) act target ==
          some (if pairs.contains (act, target) then .established else .negated)) &&
    pairs.all fun (act, target) =>
      let withinScope := fun (s a b : ObjectId) =>
        if (s,a,b) == (boundedRuralRights.statutoryScope, act, target) then Organization.FactStatus.established else .undetermined
      check participant statute withinScope act target == some .established &&
      check (fun _ _ _ => .undetermined) statute withinScope act target == some .undetermined &&
      check participant (fun _ _ => .undetermined) withinScope act target == some .undetermined &&
      check participant statute (fun _ _ _ => .undetermined) act target == some .undetermined

private def protectionValid : Bool :=
  let action := protectAndSupport.protect
  let support := [protectAndSupport.encourage, protectAndSupport.guide, protectAndSupport.assist]
  let outputs := fun observe => protectAndSupport.protection.query.evaluate
    (⟨.established, observe⟩ : QualifiedMemberCase)
  (protectAndSupport.syntax.fieldOccurrence? ``protectAndSupport.protect).isSome &&
    protectAndSupport.state == stateNature.subject && action == key "protectCollectiveOrganizations" &&
    protectAndSupport.organizations == key "urbanAndRuralCollectiveOrganizations" &&
    nominalQualifiers protection.reading.source "城乡" &&
    protectAndSupport.territorialScope == key "urbanAndRuralScope" &&
    protectAndSupport.protectedCollective == publicOwnershipFoundation.collectiveOwnership &&
    protectAndSupport.protectedEconomicDomain == publicOwnershipFoundation.economicDomain &&
    protectAndSupport.lawful == key "lawfulRightsAndInterests" && protectAndSupport.rights == key "protectedRights" &&
    protectAndSupport.interests == key "protectedInterests" &&
    [Organization.FactStatus.negated, .undetermined].all (fun status =>
      (outputs (fun scope _ => if scope == protectAndSupport.organizations then status else .established)).toOption ==
        some ([protectAndSupport.rights, protectAndSupport.interests].map (fun item => (action, item, status)))) &&
    [protectAndSupport.rights, protectAndSupport.interests].all (fun confirmed =>
      (outputs (fun scope item => if scope == protectAndSupport.organizations then .established
        else if scope == protectAndSupport.lawful && item == confirmed then .established else .undetermined)).toOption ==
      some ([protectAndSupport.rights, protectAndSupport.interests].map (fun item =>
        (action, item, if item == confirmed then .established else .undetermined)))) &&
    protectAndSupport.development == key "collectiveEconomicDevelopment" &&
    protectAndSupport.developmentCharacter.head == protectAndSupport.development &&
    (protectAndSupport.developmentCharacter.modifierAt? .nmod).any (fun bound =>
      bound.value == publicOwnershipFoundation.economicDomain &&
      protectAndSupport.developmentCharacter.qualifications.any (fun edge =>
        edge.governed == bound && edge.role == .compound && edge.modifier.value == publicOwnershipFoundation.collectiveOwnership)) &&
    support ==
      ["encourageDevelopment", "guideDevelopment", "assistDevelopment"].map key &&
    (protectAndSupport.query.evaluate SourceStructureCase.predicateFrames).toOption ==
      some (support.map (fun member => ⟨protectAndSupport.state, member, protectAndSupport.development⟩))

-- The modifiers must share one head. A same-text change of attachment
-- cannot be detected by comparing the current tree with itself.
private def qualifiedHead (node : Tree) (count : Nat) : Option Tree := do
  let head :: modifiers := node.children.reverse | none
  guard (modifiers.length == count && modifiers.all fun child =>
    match child.value with | .phrase _ .adjunction => true | _ => false)
  match head.value with
  | .phrase _ .projection => return head
  | _ => none

private def project (name : Lean.Name) (s : SentenceProjection) (kind : NKind) : Option Norm := do
  let [original] := projection.sentences.filter (·.source == s.source) | none
  guard (original.key == s.key && original.tree.shape == s.tree.shape &&
    name == `CnLaw.Semantics.Constitution.CollectiveEconomy ++ original.legacyDeclarationKey)
  if s.source == protection.reading.source then
    let [_, predicate, _] := s.tree.children | none
    let [protect, comma, support] := predicate.children | none
    guard (Tree.tokens comma == ["，"] && support.value.cat.dependency == some .conj)
    let [_, objects] := protect.children | none
    let pair ← qualifiedHead objects 2
    let [_, conjunction, interest] := pair.children | none
    let [actions, goal] := support.children | none
    let [_, _, guide, _, help] := actions.children | none
    let [domain, _] := goal.children | none
    guard (Tree.tokens conjunction == ["和"] &&
      [interest, guide, help].all (·.value.cat.dependency == some .conj))
    match domain.value with
    | .phrase _ .adjunction => return ← simplePredication s kind
    | _ => none
  let subject :: comma :: rest := s.tree.children | none
  guard (Tree.tokens comma == ["，"])
  let who := String.join (Tree.tokens subject)
  let (what, cond) ← if s.source == rights.reading.source then do
      let [predicate, _] := rest | none
      let [_, activities] := predicate.children | none
      let [scope, _] := activities.children | none
      let edges := s.sharedAdjunctAttachments
      guard (edges.map (·.target) == [[2,1,1,0], [2,1,1,2]] &&
        edges.all (fun e => e.source == [2,1,0] && e.distribution == .distributive))
      pure (String.join (Tree.tokens predicate), [String.join (Tree.tokens scope)])
    else if s.source == rural.reading.source then do
      let [copula, category, _] := rest | none
      let _ ← qualifiedHead subject 1
      guard (Tree.tokens copula == ["是"])
      pure (String.join (Tree.tokens copula ++ Tree.tokens category), [])
    else do
      guard (s.source == urban.reading.source)
      let [predicate, _] := rest | none
      let _ ← qualifiedHead subject 2
      let [quantifier, copula, _] := predicate.children | none
      guard (Tree.tokens quantifier == ["都"] && Tree.tokens copula == ["是"])
      pure (String.join (Tree.tokens predicate), [])
  guard (!who.isEmpty && !what.isEmpty && who ++ "，" ++ what ++ "。" == s.source.quotation)
  return { kind, who, what, cond, quote := s.source.quotation }

def compareArticle (snapshot : Snapshot) (articles : List CompiledArticle)
    (payloads : List CompiledModality) :=
  CheckedSentence.compareModalities snapshot articles payloads projection rights.provision.edition project
    [([``ruralCooperatives.classification], .definition, ruralValid),
     ([``boundedRuralRights.modality], boundedRuralRights.modality, rightsValid),
     ([``urbanCooperatives.classification], .definition, urbanValid),
     ([``protectAndSupport.responsibility], .duty, protectionValid)]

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

end CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionCollective
