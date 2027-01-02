import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.StateInstitution
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article110
  retained_from .enacted1982
  source 110
  where
  | S congressAccountability source "1"
    | NOUN "地方各级人民政府" .nsubj => use_term localOrganization.localGovernmentTerm as government => { explanation := "地方政府。" }
    | VERB model dutyKind : NKind := .duty
      | ADP .adjunction .obl
        | ADP "对" => model accountabilityTarget : ArgumentStructure.ThetaRole := .goal
        | NOUN .obl
          | NOUN "本级" .nmod => model same : ObjectId := ⟨"cn.relation.sameLevel"⟩ => { explanation := "与政府同级。" }
          | NOUN "人民代表大会" => use_term powerOrgans.localCongressTerm as congress => { explanation := "责任与报告的共同对象。" }
        , { adjunctDistribution := .distributive }
      | VERB
        | VERB "负责" => model accountable : ObjectId := ⟨"cn.constitution.art3.accountableToCongress"⟩ => { explanation := "负责。" }
        | CCONJ "并"
        | VERB .conj
          | VERB "报告" => model report : ObjectId := ⟨"cn.action.reportWork"⟩ => { explanation := "报告工作是独立职责。" }
          | NOUN "工作" .obj => model work : ObjectId := ⟨"cn.subject.agencyWork"⟩ => { explanation := "报告事项。" }
    | PUNCT "。"
  | S recessAccountability source "1"
    | NOUN .nsubj
      | NOUN .adjunction .nmod
        | NOUN "县级" => use_term localStanding.countyRankTerm as countyRank => { explanation := "县级。" }
        | ADP "以上" .nmod => model threshold := localAuditEstablishment.threshold
        | PART "的" .case
      | NOUN "地方各级人民政府" => use_term localOrganization.localGovernmentTerm as government => { explanation := "仅相关层级。" }
    | S .adjunction .advcl condition
      | ADP "在"
      | NOUN .nsubj
        | NOUN "本级" .nmod => model recessCongressLevel := congressAccountability.same
        | NOUN "人民代表大会" => use_term powerOrgans.localCongressTerm as congress => { explanation := "本级人大的闭会状态。" }
      | VERB "闭会" => model recess : ObjectId := ⟨"cn.constitution.art110.congressRecess"⟩ => { explanation := "须核实实际闭会期间。" }
      | PART "期间" .mark => model recessTime : Tense.Connective.Relation := .while_
    | PUNCT "，"
    | VERB model dutyKind : NKind := .duty
      | ADP .adjunction .obl
        | ADP "对" => model accountabilityTarget : ArgumentStructure.ThetaRole := .goal
        | NOUN .obl
          | NOUN "本级" .nmod => model responsibilityLevel := congressAccountability.same
          | NOUN "人民代表大会" .nmod =>
              use_term powerOrgans.localCongressTerm as committeeCongress
          | NOUN "常务委员会" => use_term localStanding.localCommitteeTerm as committee => { explanation := "本级常委会。" }
        , { adjunctDistribution := .distributive }
      | VERB
        | VERB "负责" => model accountable := congressAccountability.accountable => { explanation := "负责。" }
        | CCONJ "并"
        | VERB .conj
          | VERB "报告" => model report := congressAccountability.report => { explanation := "另核报告。" }
          | NOUN "工作" .obj => model work := congressAccountability.work => { explanation := "报告事项。" }
    | PUNCT "。"
  | S superiorAccountability source "2"
    | NOUN "地方各级人民政府" .nsubj => use_term localOrganization.localGovernmentTerm as government => { explanation := "地方政府。" }
    | VERB model dutyKind : NKind := .duty
      | ADP .adjunction .obl
        | ADP "对" => model accountabilityTarget : ArgumentStructure.ThetaRole := .goal
        | NOUN .obl
          | NOUN "上一级" .nmod => model upper : ObjectId := ⟨"cn.relation.immediatelySuperiorLevel"⟩ => { explanation := "直接上一级。" }
          | NOUN "国家行政机关" => use_term stateOrganAccountability.administrativeOrganTerm as recipient => { explanation := "上一级国家行政机关。" }
        , { adjunctDistribution := .distributive }
      | VERB
        | VERB "负责" => model accountable := congressAccountability.accountable => { explanation := "负责。" }
        | CCONJ "并"
        | VERB .conj
          | VERB "报告" => model report := congressAccountability.report => { explanation := "报告。" }
          | NOUN "工作" .obj => model work := congressAccountability.work => { explanation := "报告事项。" }
    | PUNCT "。"
  | S councilDirection source "2"
    | NOUN .nsubj
      | NOUN "全国" .nmod => use_term preamble.paragraph5.sentence1.prcTerm as nationwide
      | NOUN "地方各级人民政府" => use_term localOrganization.localGovernmentTerm as government => { explanation := "全国各地政府。" }
    | VERB model mode : NKind := .definition
      | ADV "都" .advmod => model all : ScopeQuantifier := .universal => { explanation := "覆盖全部相关政府。" }
      | AUX "是" .cop
      | NOUN
        | S .adjunction .acl
          | PROPN "国务院" .nsubj => use_term identity.cabinetTerm as council => { explanation := "统一领导机关。" }
          | ADV "统一" .advmod => model unifiedDirection : LexicalModifier := .unifiedDirection
          | VERB "领导" => model lead : ObjectId := ⟨"cn.constitution.art110.unifiedLeadership"⟩ => { explanation := "国务院统一领导关系。" }
          | ADP "下的"
        | NOUN "国家行政机关" => use_term stateOrganAccountability.administrativeOrganTerm as category => { explanation := "国家行政机关类别。" }
    | PUNCT "，"
    | VERB .conj model dutyKind : NKind := .duty
      | ADV "都" .advmod => model universalConcord := councilDirection.all
      | VERB "服从" => model comply : ObjectId := ⟨"cn.constitution.art110.complyWithCouncil"⟩ => { explanation := "服从国务院。" }
      | PROPN "国务院" .obj => use_term identity.cabinetTerm as superior => { explanation := "国务院。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StateInstitution

/- CNLAW-EMBEDDED-TESTS
-- @audit-tag autonomous-local-article-sources
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«110-LocalGovernmentAccountability»
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»
import CnLaw.Kernel.Syntax.Tree.Predication
open CnLaw CnLaw.Syntax.Static CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.StateInstitution
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
#guard (checkedSites [article110] article110).any fun rows => rows.length == 24 &&
  (rows.map (·.source.provision.edition)).eraseDups.length == 6

private def nationwide110 (e : Edition) : Option Bool := do
  let first := CnLaw.Semantics.Constitution.Preamble.Paragraph05.preamble
  let db ← (registryFor [first,article110]).toOption
  let selected ← (db.atEdition (article110.key `councilDirection) e).toOption
  let source ← (db.atEdition (first.key `paragraph5.sentence1) e).toOption
  let hit ← (query selected `councilDirection.nationwide).toOption
  let target ← (query source `paragraph5.sentence1.state).toOption
  let reference ← (hit.cursor.resolve `preamble.paragraph5.sentence1.prcTerm).toOption
  guard (hit.cursor.spelling == "全国" && reference.targetKey == first.key `paragraph5.sentence1 &&
    reference.target.record.site == source.record.site &&
    reference.origin.id == target.id && (← hit.cursor.bound.toOption).identity == some ⟨"cn-prc"⟩)
  let missing ← (registryFor [article110]).toOption
  let absent ← (missing.atEdition (article110.key `councilDirection) e).toOption
  let unbound ← (query absent `councilDirection.nationwide).toOption
  guard (unbound.cursor.resolve `preamble.paragraph5.sentence1.prcTerm).toOption.isNone
  return true
#guard supportedEditions.all fun e => nationwide110 e == some true

private def administration110 (e : Edition) : Option Bool := do
  let first := GeneralPrinciple.article3
  let db ← (registryFor [first,article110]).toOption
  let missing ← (registryFor [article110]).toOption
  let origin ← (db.atEdition (first.key `stateOrganAccountability) e).toOption
  let term ← (origin.term `stateOrganAccountability.administrativeOrganTerm).toOption
  let expected : CnLaw.Objects.ObjectRef :=
    .category ⟨"cn.classification.state-organ"⟩ ⟨"prc.state_administrative_organ"⟩
  guard (term.origin.objectReference.toOption == some expected)
  for (owner,field) in [(`superiorAccountability,`recipient),(`councilDirection,`category)] do
    let chosen ← (db.atEdition (article110.key owner) e).toOption
    let absent ← (missing.atEdition (article110.key owner) e).toOption
    let actual ← (query chosen (owner ++ field)).toOption
    let lost ← (query absent (owner ++ field)).toOption
    let citation ← (actual.cursor.resolve `stateOrganAccountability.administrativeOrganTerm).toOption
    let .error .missingEvidence := lost.cursor.resolve `stateOrganAccountability.administrativeOrganTerm | none
    guard (citation.target.record.site == origin.record.site && citation.target.edition == e &&
      citation.origin.id == term.origin.id && term.spelling == actual.cursor.spelling &&
      actual.cursor.objectReference.toOption == some expected && actual.cursor.objectId.toOption.isNone &&
      lost.cursor.objectReference.toOption.isNone && chosen.record.site == absent.record.site)
  return true
#guard supportedEditions.all fun e => administration110 e == some true

private def concord110 (e : Edition) : Option Bool := do
  let db ← (registryFor [article110]).toOption
  let selected ← (db.atEdition (article110.key `councilDirection) e).toOption
  let original ← (query selected `councilDirection.all).toOption
  let marker ← (query selected `councilDirection.universalConcord).toOption
  let owner ← marker.cursor.parent?
  let [actual] ← (Cursor.roleMeaningsIn (owner.children.getD []) .advmod
    (fun meaning => meaning == .quantifier .universal)).toOption | none
  let first ← original.cursor.bound.toOption
  return marker.id != original.id && actual.1.id == marker.id &&
    actual.2.meaning == first.meaning && first.meaning == some (.quantifier .universal) &&
    marker.cursor.modality.isNone
#guard supportedEditions.all fun e => concord110 e == some true
private def recessTime110 (e : Edition) : Option Bool := do
  let db ← (registryFor [article110]).toOption
  let selected ← (db.atEdition (article110.key `recessAccountability) e).toOption
  let marker ← (query selected `recessAccountability.recessTime).toOption
  let recess ← (query selected `recessAccountability.recess).toOption
  let congress ← (query selected `recessAccountability.congress).toOption
  let scope ← marker.cursor.parent?
  for name in [`recessAccountability.accountable, `recessAccountability.report] do
    let act ← (query selected name).toOption
    let frame ← (act.cursor.predicateContentFor none).toOption
    let [relative] ← frame.relativeEventTimes.toOption | none
    let [event] := relative.referencePredicates | none
    guard (relative.relation == .while_ && relative.marker.id == marker.id &&
      relative.reference.id == scope.id && relative.marker.spelling == "期间" &&
      event.predicate.id == recess.id && event.subject.any (fun actual =>
        actual.node.start ≤ congress.id && congress.id ≤ actual.id) &&
      frame.subject.any (fun actual => event.subject.all (·.id != actual.id)) &&
      marker.cursor.modality.isNone)
  return true
#guard supportedEditions.all fun e => recessTime110 e == some true
private def sourceFocus110 (e : Edition) : Option Bool := do
  let db ← (registryFor [article110]).toOption
  let selected ← (db.atEdition (article110.key `councilDirection) e).toOption
  let expected ← (query selected `councilDirection.unifiedDirection).toOption
  let act ← (query selected `councilDirection.lead).toOption
  let host ← expected.cursor.parent?
  let frame ← (act.cursor.predicateContentFor none).toOption
  let [marker] ← frame.lexicalModifiers.toOption | none
  guard (marker.marker.id == expected.id && marker.host.id == host.id &&
    marker.meaning == .lexicalModifier .unifiedDirection && expected.cursor.spelling == "统一" &&
    expected.cursor.modality.isNone && expected.cursor.objectReference.toOption.isNone)
  return true
#guard supportedEditions.all fun e => sourceFocus110 e == some true
CNLAW-END-TESTS -/
