import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.StateInstitution
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article118
  retained_from .enacted1982
  source 118
  where
  | S economicAutonomy source "1"
    | NOUN .nsubj
      | NOUN .adjunction .nmod
        | NOUN "民族自治地方" => model agencyArea := autonomousAreas.place
        | PART "的" .case
      | NOUN "自治机关" => model agency := autonomousComposition.autonomyOrganRole
    | ADP .adjunction .obl
      | ADP "在"
      | NOUN .obl
        | NOUN "国家计划" .nmod => model plan : ObjectId := ⟨"cn.constitution.art118.statePlan"⟩
        | PART "的" .case
        | NOUN "指导下" => model guidance : ObjectId := ⟨"cn.constitution.art17.nationalPlanGuidance"⟩
    | PUNCT "，"
    | VERB model mode : NKind := .power
      | ADV "自主地" .advmod => model autonomousDetermination : LexicalPredicateModifier := .autonomousDetermination
      | VERB
        | VERB "安排" => model arrange : ObjectId := ⟨"cn.constitution.art118.arrangeEconomy"⟩
        | CCONJ "和"
        | VERB "管理" .conj => model manage : ObjectId := ⟨"cn.constitution.art118.manageEconomy"⟩
      | NOUN .obj
        | ADJ "地方性" .amod => model localCharacter : LexicalModifier := .localCharacter
        | PART "的" .case
        | NOUN "经济建设事业" => model economicWork : ObjectId := ⟨"cn.constitution.art118.economicWork"⟩
    | PUNCT "。"
  | S localInterests source "2"
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state
    | S .adjunction .advcl condition
      | ADP .adjunction .obl
        | ADP "在"
        | NOUN "民族自治地方" .obl => model areaTarget := autonomousAreas.place
      | VERB
        | VERB
          | VERB "开发" => model develop : ObjectId := ⟨"cn.constitution.art118.developResources"⟩
          | NOUN "资源" .obj => model resources : ObjectId := ⟨"cn.subject.resources"⟩
        | PUNCT "、"
        | VERB .conj
          | VERB "建设" => model build : ObjectId := ⟨"cn.constitution.art118.buildEnterprise"⟩
          | NOUN "企业" .obj => model enterprise := CnLaw.Semantics.Constitution.RuleOfLaw.complianceDuty.enterpriseKind
      | PART "的时候" .mark => model localEventTime : Tense.Connective.Relation := .when_
    | PUNCT "，"
    | VERB
      | AUX "应当" .aux => model mode : NKind := .duty
      | VERB "照顾" => model consider : ObjectId := ⟨"cn.constitution.art118.considerInterests"⟩
      | NOUN .obj
        | NOUN .adjunction .nmod
          | NOUN "民族自治地方" => model agencyArea := autonomousAreas.place
          | PART "的" .case
        | NOUN "利益" => model interests : ObjectId := ⟨"cn.constitution.art118.localInterests"⟩
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StateInstitution

/- CNLAW-EMBEDDED-TESTS
-- @audit-tag autonomous-local-article-sources
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«118-AutonomousEconomy»
import CnLaw.Kernel.Syntax.Tree.Predication
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
open CnLaw CnLaw.Syntax.Static CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.StateInstitution
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
#guard (checkedSites [article118] article118).any fun rows => rows.length == 12 &&
  (rows.map (·.source.provision.edition)).eraseDups.length == 6

private def planGeometry118 (e : Edition) : Option Bool := do
  let db ← (registryFor [article118]).toOption
  let selected ← (db.atEdition (article118.key `economicAutonomy) e).toOption
  let hit ← (query selected `economicAutonomy.plan).toOption
  let owner ← hit.cursor.parent?
  let guidance ← (query selected `economicAutonomy.guidance).toOption
  let [modifier,marker,head] ← owner.children | none
  return modifier.id == hit.id && modifier.node.row.grammar.dependency == some .nmod &&
    marker.node.row.grammar.dependency == some .case && marker.spelling == "的" &&
    head.spelling == "指导下" && head.node.row.grammar.dependency.isNone &&
    head.id == guidance.id && head.objectId.toOption == some ⟨"cn.constitution.art17.nationalPlanGuidance"⟩ &&
    head.modality.isNone && head.id != hit.id
#guard supportedEditions.all fun e => planGeometry118 e == some true

private def discretionary118 (e : Edition) : Option Bool := do
  let db ← (registryFor [article118]).toOption
  let selected ← (db.atEdition (article118.key `economicAutonomy) e).toOption
  let expected ← (query selected `economicAutonomy.autonomousDetermination).toOption
  let host ← expected.cursor.parent?
  for name in [`economicAutonomy.arrange, `economicAutonomy.manage] do
    let action ← (query selected name).toOption
    let frame ← (action.cursor.predicateContentFor none).toOption
    let [marker] ← frame.lexicalModifiers.toOption | none
    guard (marker.marker.id == expected.id && marker.host.id == host.id &&
      marker.meaning == .lexicalModifier .autonomousDetermination &&
      marker.marker.modality.isNone && frame.predicate.id == action.id)
  return true
#guard supportedEditions.all fun e => discretionary118 e == some true
private def developmentTime118 (e : Edition) : Option Bool := do
  let db ← (registryFor [article118]).toOption
  let selected ← (db.atEdition (article118.key `localInterests) e).toOption
  let marker ← (query selected `localInterests.localEventTime).toOption
  let develop ← (query selected `localInterests.develop).toOption
  let resources ← (query selected `localInterests.resources).toOption
  let build ← (query selected `localInterests.build).toOption
  let act ← (query selected `localInterests.consider).toOption
  let frame ← (act.cursor.predicateContentFor none).toOption
  let [relative] ← frame.relativeEventTimes.toOption | none
  let [first,second] := relative.referencePredicates | none
  let scope ← marker.cursor.parent?
  guard (relative.relation == .when_ && relative.marker.id == marker.id &&
    relative.reference.id == scope.id && marker.cursor.spelling == "的时候" &&
    first.predicate.id == develop.id && second.predicate.id == build.id &&
    first.object.any (·.spelling == "资源") && second.object.any (·.spelling == "企业") &&
    first.object.map Cursor.id == some resources.id && second.object.all (·.id != resources.id) &&
    resources.cursor.objectId.toOption == some ⟨"cn.subject.resources"⟩ &&
    resources.cursor.objectId.toOption != some ⟨"cn.constitution.art9.naturalResources"⟩ &&
    resources.cursor.modality.isNone &&
    first.subject.isNone && second.subject.isNone && frame.subject.isSome &&
    marker.cursor.modality.isNone)
  let other ← (db.atEdition (article118.key `economicAutonomy) e).toOption
  let unrelated ← (query other `economicAutonomy.arrange).toOption
  let unrelatedFrame ← (unrelated.cursor.predicateContentFor none).toOption
  return unrelatedFrame.relativeEventTimes.toOption.any List.isEmpty
#guard supportedEditions.all fun e => developmentTime118 e == some true
private def enterpriseDomain118 (e : Edition) : Option Bool := do
  let db ← (registryFor [article118,RuleOfLaw.article5]).toOption
  let selected ← (db.atEdition (article118.key `localInterests) e).toOption
  let source ← (db.atEdition (RuleOfLaw.article5.key `complianceDuty) e).toOption
  let canonical ← (query source `complianceDuty.enterpriseKind).toOption
  let actual ← (query selected `localInterests.enterprise).toOption
  let [trace] ← actual.cursor.semanticPayloadsWithOrigin.toOption | none
  let expectedBuild ← (query selected `localInterests.build).toOption
  let expectedDevelop ← (query selected `localInterests.develop).toOption
  let marker ← (query selected `localInterests.localEventTime).toOption
  let scope ← marker.cursor.parent?
  let [first,second] ← scope.adverbialPredications.toOption | none
  guard (actual.cursor.spelling == "企业" && trace.value.identity == some ⟨"cn.category.enterpriseOrganization"⟩ &&
    trace.value.meaning.isNone && trace.steps.any (fun step =>
      step.owner == RuleOfLaw.article5.key `complianceDuty && step.evidence == some (evidence canonical)) &&
    second.predicate.id == expectedBuild.id && second.object.any (·.id == actual.id) &&
    first.predicate.id == expectedDevelop.id && first.object.all (·.id != actual.id))
  let missing ← (registryFor [article118]).toOption
  let without ← (missing.atEdition (article118.key `localInterests) e).toOption
  let absent ← (query without `localInterests.enterprise).toOption
  return absent.cursor.semanticPayloads.toOption.isNone
#guard supportedEditions.all fun e => enterpriseDomain118 e == some true
-- The shared local character is a description of the economic work,
-- distinct from the governing actors' autonomous determination.
private def localCharacter118 (e : Edition) : Option Bool := do
  let db ← (registryFor [article118]).toOption
  let selected ← (db.atEdition (article118.key `economicAutonomy) e).toOption
  let work ← (query selected `economicAutonomy.economicWork).toOption
  let quality ← (query selected `economicAutonomy.localCharacter).toOption
  let host ← quality.cursor.parent?
  let [member] ← host.nominalSelections.toOption | none
  let [marker] ← member.lexicalModifiers.toOption | none
  let arrange ← (query selected `economicAutonomy.arrange).toOption
  let frame ← (arrange.cursor.predicateContentFor none).toOption
  return member.head.id == work.id && marker.marker.id == quality.id &&
    marker.host.id == host.id && marker.meaning == .lexicalModifier .localCharacter &&
    frame.object.map Cursor.id == some host.id &&
    frame.lexicalModifiers.toOption.any (fun rows =>
      !rows.any (·.meaning == .lexicalModifier .localCharacter)) &&
    (host.children.getD []).any (fun child => child.spelling == "的" &&
      child.node.row.grammar.dependency == some .case) &&
    quality.cursor.modality.isNone && quality.cursor.objectReference.toOption.isNone
#guard supportedEditions.all fun e => localCharacter118 e == some true
CNLAW-END-TESTS -/
