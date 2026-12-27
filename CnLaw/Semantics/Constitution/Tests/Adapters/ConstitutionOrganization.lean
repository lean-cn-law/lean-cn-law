-- @audit-support
import CnLawNormVerify.CheckedAspect
import CnLawNormVerify.ArticleAlignment
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»

/-! Article 3. Check the typed edges against their lexical roles before
rendering fields. This module has no dependency on the national Norm data. -/
namespace CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionOrganization

open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.Organization CnLaw.LegalModel
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLawNormVerify.ArticleAlignment

private def id3 (key : String) : ObjectId := ⟨"cn.constitution.art3." ++ key⟩

-- Independent expected identities. Reading the actual nodes here would let a changed ID pass.
private def npcOrgId : ObjectId := ⟨"cn-npc"⟩
private def stateAdministrativeType : ObjectRef := (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.state_administrative_organ"⟩)
private def supervisionType : ObjectRef := (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.supervision_organ"⟩)
private def peopleCourtType : ObjectRef := (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.people_court"⟩)
private def peopleProcuratorateType : ObjectRef := (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.people_procuratorate"⟩)


/-- A list of actors and a list of predicates checked separately would miss
a swapped endpoint or a missing edge for just one actor. -/
def covers [DecidableEq α] (edges : List (ObjectRelation Bool (α ⊕ ObjectId) ObjectId))
    (actors : List α) (roles : List (ObjectId × ObjectId)) : Bool :=
  !actors.isEmpty && !roles.isEmpty &&
  (edges.map fun edge => (edge.participants true, edge.participants false, edge.property)) ==
    actors.flatMap fun actor => roles.map fun (target, role) => (.inl actor, .inr target, role)

private def representatives (fields : representativeOrigin.model.Shape) : Bool :=
  representativeOrigin.quantifier == .universal &&
  fields.representativeOrgans == [representativeOrigin.npcOrgans, representativeOrigin.localCongress] &&
  fields.representativeOrgans == powerOrgans.organs &&
  representativeOrigin.representativeLocalLevels == powerOrgans.localLevels &&
  representativeOrigin.representativeLevelQuantifier == .universal &&
  covers representativeOrigin.representativeRelations fields.representativeOrgans
    [(id3 "democraticElection", id3 "formedByDemocraticElection"),
     (popularSovereignty.holder, id3 "accountableToPeople"),
     (popularSovereignty.holder, id3 "supervisedByPeople")]

-- Verify the independent actor list, typed quantifier, predicate and
-- endpoint together on every actual frame. No author-side expansion.
private def accountabilityFrames (frames : List SourcePredicateFrame) (actors : List ObjectRef) : Bool :=
  frames.map (·.predicate) ==
    [some (id3 "formedByCongress"), some (id3 "accountableToCongress"), some (id3 "supervisedByCongress")] &&
  frames.all (fun frame =>
    (frame.memberBindingsAt? .nsubj).any (fun members => members.map (·.referent) == actors.map some) &&
    frame.membersAt? .obl == some [id3 "peopleCongress"] &&
    frame.quantifierAt? .advmod == some .universal)

private def accountable (sentence : SentenceProjection) (subject : Tree) : Bool := Id.run do
  let [(edition, _)] := CnLaw.Semantics.Constitution.editionFamily.registered.filter
    (·.2.reference.key == sentence.source.provision.edition) | return false
  let some model := stateOrganAccountability.modelAt edition | return false
  let actors := if edition == .amended2018 then
      [stateAdministrativeType, supervisionType, peopleCourtType, peopleProcuratorateType]
    else [stateAdministrativeType, peopleCourtType, peopleProcuratorateType]
  return model.reading.source == sentence.source &&
    (subject.tokens.contains "监察机关" == (edition == .amended2018)) &&
    accountabilityFrames model.expected actors

/- Leadership constrains the exercise of local initiative and enthusiasm.
The division itself is governed by a principle, not an individual permission. -/
open centralLocalDivision in
private def divisionRoles (fields : centralLocalDivision.model.Shape) : Bool :=
  fields.allocationRule.predicate == some (id3 "governedByPrinciple") &&
  fields.allocationRule.membersAt? .nsubj == some [id3 "divisionOfFunctionsAndPowers"] &&
  fields.allocationRule.membersAt? .obj == some [id3 "centralLocalDivisionPrinciple"] &&
  centralLocalOrgans == id3 "centralAndLocalStateOrgans" &&
  competence == id3 "institutionalCompetence" && organsInDivision == democraticCentralism.organs &&
  fields.leadership.head == id3 "centralUnifiedLeadership" &&
  (fields.leadership.modifierAt? .nmod).any (fun binding => binding.value == centralTier) &&
  centralTier == id3 "centralTier" && localTier == powerOrgans.localLevel &&
  centralTier != localTier &&
  fields.leadershipScope.predicate == some (id3 "givePlayToLocalInitiative") &&
  (fields.leadershipScope.singleBindingAt? .obl).any (fun binding =>
    binding.value == some fields.leadership.head) &&
  (fields.leadershipScope.argumentAt? .obl).any (fun binding =>
    binding.adposition.isSome && binding.nominalFrames == [fields.leadership]) &&
  (fields.leadershipScope.singleBindingAt? .advmod).any
    (fun binding => binding.value == some (id3 "fullExercise")) &&
  fields.leadershipScope.membersAt? .obj == some [id3 "localInitiative", id3 "localEnthusiasm"] &&
  fields.localQualities.map (·.head) == [id3 "localInitiative", id3 "localEnthusiasm"] &&
  fields.localQualities.all (fun frame =>
    (frame.modifierAt? .nmod).any (fun binding => binding.value == localTier)) &&
  fields.allocationRule == allocationRule && fields.leadershipScope == leadershipScope &&
  fields.leadership == leadership && fields.localQualities == localQualities

inductive Fields where
  | syntax
  | extraction

/-- Keep the syntactic split available for diagnosis. The independent
extractor omits the distributive marker in §2 only. In §4 it puts the
competence division in the action and omits the topic comma. Neither
convention permits dropping the corresponding relation from the model. -/
def project (fields : Fields) (name : Lean.Name) (sentence : SentenceProjection)
    (effect : RelationalNormEffect) : Option Norm := do
  let source := sentence.source
  let [original] := article3.reviewProjection.sentences.filter (·.source == source) | none
  guard (name == (``article3.reviewProjection).getPrefix.getPrefix ++ original.legacyDeclarationKey)
  guard (sentence.key == original.key && sentence.tree.tokens == original.tree.tokens)
  let kind := effect.kind
  let quote := source.quotation
  if name == `CnLaw.Semantics.Constitution.GeneralPrinciple.centralLocalDivision then
    guard (effect.distribution.isNone && divisionRoles centralLocalDivision.model.expected)
    let [topic, comma, predicate, stop] := sentence.tree.children | none
    guard (Tree.tokens comma == ["，"] && Tree.tokens stop == ["。"])
    let [modifier, division] := topic.children | none
    let [power, particle] := modifier.children | none
    let [organs, competence] := power.children | none
    let what := String.join (Tree.tokens predicate)
    match fields with
    | .syntax => return { kind, quote, who := String.join (Tree.tokens topic), what }
    | .extraction =>
      return { kind, quote, who := String.join (Tree.tokens organs),
               what := String.join (Tree.tokens competence ++ Tree.tokens particle ++ Tree.tokens division) ++ what }
  guard (effect.distribution == some .universal)
  let [subject, predicate, stop] := sentence.tree.children | none
  let [allMarker, formation, comma, responsible, comma', supervised] := predicate.children | none
  guard (Tree.tokens stop == ["。"] && Tree.tokens allMarker == ["都"] &&
    Tree.tokens comma == ["，"] && Tree.tokens comma' == ["，"])
  let who := String.join (Tree.tokens subject)
  if name == `CnLaw.Semantics.Constitution.GeneralPrinciple.representativeOrigin then
    let [rule] := representativeOriginHistory.rules.filter (·.reading.source == source) | none
    guard (representatives rule.expected)
    if let .extraction := fields then
      return { kind, quote, who,
               what := String.join ([formation, comma, responsible, comma', supervised].flatMap Tree.tokens) }
  else
    guard (name == `CnLaw.Semantics.Constitution.GeneralPrinciple.stateOrganAccountability &&
      accountable sentence subject)
  return { kind, quote, who, what := String.join (Tree.tokens predicate) }

/-- The first paragraph's simple shape also has an actual typed relation.
Check both endpoints and its predicate before comparing the surface fields. -/
def projectPrinciple (name : Lean.Name) (row : SentenceProjection) (effect : SimpleNormEffect) : Option Norm := do
  let [original] := article3.reviewProjection.sentences.filter (·.source == row.source) | none
  guard (name == `CnLaw.Semantics.Constitution.GeneralPrinciple.democraticCentralism &&
    row.source.provision.paragraph == "1" && row.key == original.key &&
    row.tree.tokens == original.tree.tokens && democraticCentralism.subject == stateNature.subject &&
    democraticCentralism.principleHead == democraticCentralism.principle)
  let link := democraticCentralism.principleRelation
  guard (link.participants true == .inl (id3 "stateOrgans") &&
    link.participants false == .inr (⟨"cn.constitution.democraticCentralism"⟩ : ObjectId) &&
    link.property == id3 "implementDemocraticCentralism")
  simplePredication row effect.kind

/-- The independent S001 extraction is for the 2018 edition only. Historical
model projections are available via project, without a historical verdict.
Resolve both effect types together so conflicting declarations cannot pass. -/
def compareArticle (snapshot : NormSemanticsPilot.Snapshot) (articles : List CompiledArticle)
    (simple : List CompiledEffect) (relations : List CompiledRelation)
    (fields : Fields := .extraction) : List (LawSource.SourceText × Result) :=
  let bindings : List (CompiledPayload (SimpleNormEffect ⊕ RelationalNormEffect)) :=
    (simple.map fun r => ⟨r.declaration, .inl r.effect⟩) ++
    (relations.map fun r => ⟨r.declaration, .inr r.effect⟩)
  let rows := comparePayloads snapshot articles bindings fun name row effect => do
    guard (snapshot.edition == "2018-03-11" && snapshot.law == "cn_01_001")
    match effect with
    | .inl e => projectPrinciple name row e
    | .inr e => project fields name row e
  rows.filter fun (source, _) => source.provision.article == .ordinary 3

open CnLawNormVerify CnLawNormVerify.CheckedAspect
export CnLawNormVerify.CheckedAspect (describe)

/-- The enumeration checks preserve their separate coverage contributions.
A field match alone cannot supply evidence for a missing or conflicting relation. -/
private def agrees (source : LawSource.SourceText) (snapshot : NormSemanticsPilot.Snapshot) : Bool :=
  let rows := compareArticle snapshot normverify_compiled_articles normverify_simple_effects
    normverify_relational_effects
  (rows.filter (·.1 == source)).map Prod.snd == [.agrees]

def checkedEvidence {α β : Type} [DecidableEq β] (model : LegalModel α)
    (aspect : Aspect model β) (snapshot : NormSemanticsPilot.Snapshot) : List CnLawNormVerify.RecordEvidence :=
  if agrees model.reading.source snapshot then CnLawNormVerify.CheckedAspect.checkedEvidence model aspect snapshot else []

def regressions {α β : Type} [DecidableEq β] (model : LegalModel α)
    (aspect : Aspect model β) (snapshot : NormSemanticsPilot.Snapshot) : List Bool :=
  agrees model.reading.source snapshot :: CnLawNormVerify.CheckedAspect.regressions model aspect snapshot

private def first := democraticCentralismHistory.ruleAt ⟨.amended2018, by decide⟩
private def second := representativeOriginHistory.ruleAt ⟨.amended2018, by decide⟩
private def fourth := centralLocalDivisionHistory.ruleAt ⟨.amended2018, by decide⟩

/-- Specialize the retained reader without rebuilding its source or its edges. -/
@[legal_model] def accountability := stateOrganAccountability.modelInEdition ⟨.amended2018, by decide⟩

def centralism : Aspect first ObjectId where
  select fields :=
    let link := democraticCentralism.principleRelation
    if democraticCentralism.normEffect.kind == .purpose &&
        fields.subject == stateNature.subject && democraticCentralism.principleHead == fields.principle &&
        link.participants true == .inl fields.organs &&
        link.participants false == .inr fields.principle &&
        link.property == fields.implementation && fields.implementation == id3 "implementDemocraticCentralism" &&
        fields.organs == id3 "stateOrgans" then [fields.principle] else []
  mapping :=
    { entries := [(String.join (democraticCentralism.components.dropLast.map (·.text)),
        [⟨"cn.constitution.democraticCentralism"⟩])]
      termsPresent := by simp; decide }
  compare mapping :=
    { relation := .purpose,actor := "中华人民共和国的国家机构",prerequisites := []
      decode := fun text => mapping.decode ("中华人民共和国的国家机构" ++ text) }

def actors : Aspect second ObjectRef where
  select fields :=
    if representatives fields &&
        representativeOrigin.normEffect.kind == .procedure then
      fields.representativeOrgans
    else []
  mapping :=
    { entries := [("全国人民代表大会", [.object npcOrgId]),
        ("地方各级人民代表大会", [.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_congress"⟩])] }
  compare mapping :=
    { relation := .procedure,focus := .subject "由民主选举产生，对人民负责，受人民监督",prerequisites := []
      decode := decodeCoveredClauses "和" mapping.decode }

def representativeModes (fields : representativeOrigin.model.Shape)
    (edges : List (ObjectRelation Bool (ObjectRef ⊕ ObjectId) ObjectId)) : List ObjectId :=
  let roles := [(id3 "democraticElection", id3 "formedByDemocraticElection"),
    (popularSovereignty.holder, id3 "accountableToPeople"),
    (popularSovereignty.holder, id3 "supervisedByPeople")]
  if representatives fields && representativeOrigin.normEffect.kind == .procedure &&
      covers edges fields.representativeOrgans roles then
    roles.map Prod.snd
  else []

def modes : Aspect second ObjectId where
  select fields := representativeModes fields representativeOrigin.representativeRelations
  mapping :=
    { entries := [(String.join (representativeOrigin.components.dropLast.map (·.text)),
        [id3 "formedByDemocraticElection", id3 "accountableToPeople", id3 "supervisedByPeople"])] }
  compare mapping :=
    { relation := .procedure,actor := "全国人民代表大会和地方各级人民代表大会",prerequisites := [],auditModelOmissions := true
      decode := fun text => mapping.decode ("全国人民代表大会和地方各级人民代表大会都" ++ text) }

private def currentFrames (frames : List SourcePredicateFrame) : Bool :=
  accountabilityFrames frames [stateAdministrativeType, supervisionType, peopleCourtType, peopleProcuratorateType]

set_option maxRecDepth 2048 in
def classes : Aspect accountability ObjectRef where
  select frames := if currentFrames frames then
    ((frames.head?.bind (·.memberBindingsAt? .nsubj)).getD []).filterMap (·.referent) else []
  mapping :=
    { entries := [("国家行政机关", [stateAdministrativeType]), ("监察机关", [supervisionType]),
        ("审判机关", [peopleCourtType]), ("检察机关", [peopleProcuratorateType])] }
  compare mapping :=
    { relation := .procedure,focus := .subject "都由人民代表大会产生，对它负责，受它监督"
      prerequisites := [],decode := decodeCoveredClauses "、" mapping.decode,auditModelOmissions := true }

set_option maxRecDepth 2048 in
def duties : Aspect accountability ObjectId where
  select frames := if currentFrames frames then frames.filterMap (·.predicate) else []
  mapping :=
    { entries := [("都由人民代表大会产生，对它负责，受它监督",
        [id3 "formedByCongress", id3 "accountableToCongress", id3 "supervisedByCongress"])]
      complete := List.Perm.refl _ }
  compare mapping :=
    { relation := .procedure,actor := "国家行政机关、监察机关、审判机关、检察机关",prerequisites := []
      decode := mapping.decode,auditModelOmissions := true }

def division : Aspect fourth ObjectId where
  select fields :=
    if divisionRoles fields && centralLocalDivision.normEffect.kind == .purpose then
      fields.leadership.head :: fields.localQualities.map (·.head)
    else []
  mapping :=
    { entries := [(String.join (centralLocalDivision.components.dropLast.map (·.text)),
        [id3 "centralUnifiedLeadership", id3 "localInitiative", id3 "localEnthusiasm"])]
      termsPresent := by simp; decide }
  compare mapping :=
    { relation := .purpose,actor := "中央和地方的国家机构",prerequisites := []
      decode := fun text => do
        let clause ← text.dropPrefix? "职权的划分"
        mapping.decode ("中央和地方的国家机构职权的划分，" ++ clause.toString) }

end CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionOrganization
