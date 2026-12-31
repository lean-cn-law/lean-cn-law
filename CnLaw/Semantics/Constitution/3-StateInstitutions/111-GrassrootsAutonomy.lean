import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.StateInstitution
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article111
  retained_from .enacted1982
  source 111
  where
  | S grassrootsStatus source "1"
    | NOUN .nsubj
      | S .adjunction .acl
        | NOUN .obl
          | NOUN "城市" => model urban := CnLaw.Semantics.Constitution.Land.urbanLand.city
          | CCONJ "和"
          | NOUN "农村" .conj => model rural := CnLaw.Semantics.Constitution.Land.collectiveLand.ruralArea
        | ADP .adjunction .obl
          | ADP "按"
          | NOUN "居民居住地区" .obl => model residentialArea : ObjectId := ⟨"cn.constitution.art111.residentialArea"⟩ => { explanation := "按实际居民居住地区设置。" }
        | VERB "设立" => model establish : ObjectId := ⟨"cn.action.establishLocalOrgan"⟩ => { explanation := "依据居住地区设立。" }
        | PART "的" .case
        , { adjunctDistribution := .distributive }
      | NOUN .any
        | NOUN "居民委员会" export_term residentCommitteeTerm => model residents : ObjectRef := (.category grassrootsStatus.organizationKind ⟨"prc.residents_committee"⟩) => { explanation := "居民委员会。" }
        | CCONJ "或者"
        | NOUN "村民委员会" .conj export_term villageCommitteeTerm => model villagers : ObjectRef := (.category grassrootsStatus.organizationKind ⟨"prc.villagers_committee"⟩) => { explanation := "村民委员会。" }
    | AUX "是" .cop => model status : NKind := .definition => { explanation := "确认组织地位，不认定任何具体组织。" }
    | NOUN export_term grassrootsTerm model grassroots : ObjectRef :=
        (.category grassrootsStatus.organizationKind ⟨"prc.grassroots_mass_autonomy"⟩)
      | NOUN "基层" .nmod => model grassrootsCharacter : LexicalModifier := .grassrootsCharacter
      | ADJ "群众性" .amod => model massCharacter : LexicalModifier := .massCharacter
      | NOUN export_term autonomyOrganizationTerm
          model autonomyOrganization : ObjectRef :=
            (.category grassrootsStatus.organizationKind ⟨"cn.category.organization-kind.autonomous-organization"⟩)
        | NOUN "自治" .nmod => model selfGovernanceCharacter : LexicalModifier := .selfGovernanceCharacter
        | NOUN "组织" export_term organizationKindTerm =>
            model organizationKind : ObjectId := ⟨"cn.classification.organization-kind"⟩
      , { description := "基层群众性自治组织，不因此成为基层政权。" }
    | PUNCT "。"
  | S committeeElection source "1"
    | NOUN .nsubj
      | NOUN .adjunction .nmod
        | NOUN
          | NOUN "居民委员会" => use_term grassrootsStatus.residentCommitteeTerm as resident
          | PUNCT "、"
          | NOUN "村民委员会" .conj => use_term grassrootsStatus.villageCommitteeTerm as village
        | PART "的" .case
        , { description := "共同限定三类人员。", adjunctDistribution := .distributive }
      | NOUN
        | NOUN "主任" => model director : ObjectId := ⟨"cn.constitution.art111.director"⟩ => { explanation := "主任。" }
        | PUNCT "、"
        | NOUN "副主任" .conj => model deputy : ObjectId := ⟨"cn.constitution.art111.deputyDirector"⟩ => { explanation := "副主任。" }
        | CCONJ "和"
        | NOUN "委员" .conj => model member : ObjectId := ⟨"cn.constitution.art111.member"⟩ => { explanation := "委员。" }
    | VERB model electionKind : NKind := .procedure
      | ADP .adjunction .obl
        | ADP "由" => model role : ArgumentStructure.ThetaRole := .agent => { explanation := "选举主体。" }
        | NOUN "居民" .obl => model residents : ObjectId := ⟨"cn.constitution.art111.residents"⟩ => { explanation := "居民实际选举须独立核证。" }
      | VERB "选举" => model elect : ObjectId := ⟨"cn.constitution.art111.elect"⟩ => { explanation := "由居民选举。" }
    | PUNCT "。"
  | S committeeRelation source "1"
    | NOUN .nsubj
      | NOUN .adjunction .nmod
        | NOUN "居民委员会" => use_term grassrootsStatus.residentCommitteeTerm as resident
        | PUNCT "、"
        | NOUN "村民委员会" .conj => use_term grassrootsStatus.villageCommitteeTerm as village
        | ADP "同"
        | NOUN "基层政权" => model power : ObjectId := ⟨"prc.grassroots_state_power"⟩ => { explanation := "与基层自治组织有区别。" }
        | PART "的"
      | NOUN "相互关系" => model relation : ObjectId := ⟨"cn.constitution.art111.mutualRelation"⟩ => { explanation := "该关系由法律规定，非当然隶属。" }
    | VERB model mode : NKind := .procedure
      | ADP .adjunction .obl
        | ADP "由"
        | NOUN "法律" .obl => use_term constitutionalSupremacy.nationalLawTerm as law
      | VERB "规定" => model prescribe : ObjectId := ⟨"cn.action.prescribe"⟩ => { explanation := "具体关系依法核实。" }
    | PUNCT "。"
  | S committeeWork source "2"
    | NOUN .nsubj
      | NOUN "居民委员会" => use_term grassrootsStatus.residentCommitteeTerm as resident
      | PUNCT "、"
      | NOUN "村民委员会" .conj => use_term grassrootsStatus.villageCommitteeTerm as village
    | VERB model mode : NKind := .procedure
      | VERB "设" => model establish : ObjectId := ⟨"cn.constitution.art111.establishSubcommittee"⟩ => { explanation := "设工作委员会。" }
      | NOUN .obj
        | NOUN .adjunction .compound
          | NOUN "人民调解" => model mediation : ObjectId := ⟨"prc.people_mediation_committee"⟩ => { explanation := "人民调解。" }
          | PUNCT "、"
          | NOUN "治安保卫" .conj => model security : ObjectId := ⟨"prc.grassroots_security_committee"⟩ => { explanation := "治安保卫。" }
          | PUNCT "、"
          | NOUN "公共卫生" .conj => model health : ObjectId := ⟨"prc.grassroots_health_committee"⟩ => { explanation := "公共卫生。" }
          | PART "等" => model extent : CnLaw.Interpretation.EnumerationExtent := .nonExhaustive
        | NOUN "委员会" => model committee : ObjectId := ⟨"cn.constitution.art111.subcommittee"⟩ => { explanation := "列举不是封闭名录。" }
    | PUNCT "，"
    | VERB .conj model affairsKind : NKind := .procedure
      | VERB "办理" => model handle : ObjectId := ⟨"cn.constitution.art111.handleAffairs"⟩ => { explanation := "办理本地事务。" }
      | NOUN .obj
        | NOUN .adjunction .nmod
          | DET "本"
          | NOUN "居住地区" => model area := grassrootsStatus.residentialArea
          | PART "的" .case
          , { description := "同一居住地区限定两类事项。", adjunctDistribution := .distributive }
        | NOUN
          | NOUN "公共事务" => model affairs : ObjectId := ⟨"cn.constitution.art111.publicAffairs"⟩ => { explanation := "独立事项。" }
          | CCONJ "和"
          | NOUN "公益事业" .conj => model welfare : ObjectId := ⟨"cn.constitution.art111.publicWelfare"⟩ => { explanation := "独立事项。" }
    | PUNCT "，"
    | VERB .conj model mediationKind : NKind := .procedure
      | VERB "调解" => model mediate : ObjectId := ⟨"cn.constitution.art111.mediate"⟩ => { explanation := "调解不是司法裁判。" }
      | NOUN "民间纠纷" .obj => model dispute : ObjectId := ⟨"cn.constitution.art111.civilDispute"⟩ => { explanation := "民间纠纷。" }
    | PUNCT "，"
    | VERB .conj model securityKind : NKind := .procedure
      | VERB "协助" => model assist : ObjectId := ⟨"cn.constitution.art111.assist"⟩ => { explanation := "协助并非取得公安职权。" }
      | VERB .xcomp
        | VERB "维护" => model maintainSecurity : ObjectId := ⟨"cn.constitution.art120.maintainOrder"⟩
        | NOUN "社会治安" .obj => model publicSecurity := CnLaw.Semantics.Constitution.PublicOrder.maintainPublicOrder.publicSecurity
    | PUNCT "，"
    | VERB .conj model communicationKind : NKind := .procedure
      | CCONJ "并且" => model additionLink : Clause.Linking := .unorderedAddition
      | ADP .adjunction .obl
        | ADP "向"
        | NOUN "人民政府" .obl => use_term ordinaryLocal.governmentTerm as government
      | VERB
        | VERB
          | VERB "反映" => model convey : ObjectId := ⟨"cn.constitution.art111.convey"⟩ => { explanation := "反映意见要求。" }
          | NOUN .obj
            | NOUN .adjunction .nmod
              | NOUN "群众" => model communityPublic : ObjectId := ⟨"cn.subject.communityPublic"⟩
              | PART "的" .case
              , { adjunctDistribution := .distributive }
            | NOUN
              | NOUN "意见" => model opinions := CnLaw.Semantics.Constitution.PublicService.serveAndAnswer.opinions
              | PUNCT "、"
              | NOUN "要求" .conj => model requests := CnLaw.Semantics.Constitution.DeputyDuties.publicContact.requests
        | CCONJ "和"
        | VERB .conj
          | VERB "提出" => model propose : ObjectId := ⟨"cn.constitution.art111.propose"⟩ => { explanation := "提出建议。" }
          | NOUN "建议" .obj => model suggestions := CnLaw.Semantics.Constitution.PublicService.serveAndAnswer.suggestions
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StateInstitution

/- CNLAW-EMBEDDED-TESTS
-- @audit-tag autonomous-local-article-sources
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«111-GrassrootsAutonomy»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«010-Land»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«027-PublicService»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«076-DeputyDuties»
import CnLaw.Kernel.Syntax.Tree.Predication
open CnLaw CnLaw.Syntax.Static CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.StateInstitution
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
#guard (checkedSites [article111] article111).any fun rows => rows.length == 24 &&
  (rows.map (·.source.provision.edition)).eraseDups.length == 6

-- A neutral shared definition does not import the originating legal rule.
private def sharedDomains111 (e : Edition) : Option Bool := do
  let db ← (registryFor [article111,Land.article10,PublicService.article27,DeputyDuties.article76]).toOption
  let missing ← (registryFor [article111]).toOption
  let rows : List (Lean.Name × Lean.Name × String × Article Edition Label Bindings × Lean.Name × Lean.Name × String × String) := [
    (`grassrootsStatus, `grassrootsStatus.urban, "城市", Land.article10, `urbanLand, `urbanLand.city, "城市", "cn.constitution.art10.urbanArea"),
    (`grassrootsStatus, `grassrootsStatus.rural, "农村", Land.article10, `collectiveLand, `collectiveLand.ruralArea, "农村", "cn.constitution.art10.ruralArea"),
    (`committeeWork, `committeeWork.opinions, "意见", PublicService.article27, `serveAndAnswer, `serveAndAnswer.opinions, "意见", "cn.constitution.art27.opinions"),
    (`committeeWork, `committeeWork.requests, "要求", DeputyDuties.article76, `publicContact, `publicContact.requests, "要求", "cn.constitution.art76.requests"),
    (`committeeWork, `committeeWork.suggestions, "建议", PublicService.article27, `serveAndAnswer, `serveAndAnswer.suggestions, "建议", "cn.constitution.art27.suggestions")]
  for (owner,field,word,origin,originOwner,originField,originWord,expected) in rows do
    let selected ← (db.atEdition (article111.key owner) e).toOption
    let source ← (db.atEdition (origin.key originOwner) e).toOption
    let hit ← (query selected field).toOption
    let original ← (query source originField).toOption
    let [trace] ← hit.cursor.semanticPayloadsWithOrigin.toOption | none
    let [value] ← hit.cursor.semanticPayloads.toOption | none
    guard (hit.cursor.spelling == word && original.cursor.spelling == originWord &&
      trace.value == value && value.identity == some ⟨expected⟩ && value.meaning.isNone &&
      trace.steps.any (fun step => step.owner == origin.key originOwner &&
        step.evidence == some (evidence original)) &&
      selected.record.site.identity != source.record.site.identity)
    let without ← (missing.atEdition (article111.key owner) e).toOption
    let unbound ← (query without field).toOption
    guard unbound.cursor.semanticPayloads.toOption.isNone
  return true
#guard supportedEditions.all fun e => sharedDomains111 e == some true

private def additive111 (e : Edition) : Option Bool := do
  let db ← (registryFor [article111]).toOption
  let selected ← (db.atEdition (article111.key `committeeWork) e).toOption
  let marker ← (query selected `committeeWork.additionLink).toOption
  let link ← marker.cursor.clauseLinkSource.toOption
  let branch ← marker.cursor.parent?
  let scope ← branch.parent?
  let [actual] := link.right | none
  return link.marker.id == marker.id && marker.cursor.spelling == "并且" &&
    link.linking == .unorderedAddition && link.scope.id == scope.id && actual.id == branch.id &&
    !link.left.isEmpty && link.left.all (fun c => c.node.stop ≤ branch.node.first) &&
    branch.node.row.grammar.dependency == some .conj && marker.cursor.modality.isNone
#guard supportedEditions.all fun e => additive111 e == some true
-- The controlled action has its own source and is not the controlling duty.
private def maintainedAction111 (e : Edition) : Option Bool := do
  let db ← (registryFor [article111]).toOption
  let s ← (db.atEdition (article111.key `committeeWork) e).toOption
  let assist ← (query s `committeeWork.assist).toOption
  let maintain ← (query s `committeeWork.maintainSecurity).toOption
  let target ← (query s `committeeWork.publicSecurity).toOption
  let [localEvent] ← (assist.cursor.embeddedComplement .xcomp).toOption | none
  return localEvent.predicate.id == maintain.id && localEvent.object.map Cursor.id == some target.id &&
    maintain.cursor.actionIdentity.toOption == some ⟨"cn.constitution.art120.maintainOrder"⟩ &&
    maintain.cursor.actionIdentity.toOption != assist.cursor.actionIdentity.toOption &&
    maintain.cursor.modality.isNone
#guard supportedEditions.all fun e => maintainedAction111 e == some true
-- The two whole nominal categories retain their different actual scopes.
-- These three descriptions neither identify rank nor establish membership.
private def nominalCharacter111 (e : Edition) : Option Bool := do
  let db ← (registryFor [article111]).toOption
  let selected ← (db.atEdition (article111.key `grassrootsStatus) e).toOption
  let outer ← (query selected `grassrootsStatus.grassroots).toOption
  let inner ← (query selected `grassrootsStatus.autonomyOrganization).toOption
  let level ← (query selected `grassrootsStatus.grassrootsCharacter).toOption
  let mass ← (query selected `grassrootsStatus.massCharacter).toOption
  let selfGovernance ← (query selected `grassrootsStatus.selfGovernanceCharacter).toOption
  let [whole] ← outer.cursor.nominalSelections.toOption | none
  let [narrow] ← inner.cursor.nominalSelections.toOption | none
  let [a,b,c] ← whole.lexicalModifiers.toOption | none
  let [d] ← narrow.lexicalModifiers.toOption | none
  return outer.cursor.objectReference.toOption ==
      some (.category ⟨"cn.classification.organization-kind"⟩ ⟨"prc.grassroots_mass_autonomy"⟩) &&
    inner.cursor.objectReference.toOption ==
      some (.category ⟨"cn.classification.organization-kind"⟩ ⟨"cn.category.organization-kind.autonomous-organization"⟩) &&
    a.marker.id == level.id && a.host.id == outer.id && a.meaning == .lexicalModifier .grassrootsCharacter &&
    b.marker.id == mass.id && b.host.id == outer.id && b.meaning == .lexicalModifier .massCharacter &&
    c.marker.id == selfGovernance.id && c.host.id == inner.id &&
    c.meaning == .lexicalModifier .selfGovernanceCharacter && d.marker.id == c.marker.id &&
    [a,b,c].all (fun x => x.marker.objectReference.toOption.isNone && x.marker.modality.isNone)
#guard supportedEditions.all fun e => nominalCharacter111 e == some true
-- The common possessive qualifies opinions and requests, not proposals.
private def communityScope111 (e : Edition) : Option Bool := do
  let db ← (registryFor [article111]).toOption
  let s ← (db.atEdition (article111.key `committeeWork) e).toOption
  let publicSource ← (query s `committeeWork.communityPublic).toOption
  let opinions ← (query s `committeeWork.opinions).toOption
  let requests ← (query s `committeeWork.requests).toOption
  let convey ← (query s `committeeWork.convey).toOption
  let propose ← (query s `committeeWork.propose).toOption
  let frame ← (convey.cursor.predicateContentFor none).toOption
  let other ← (propose.cursor.predicateContentFor none).toOption
  let object ← frame.object
  let otherObject ← other.object
  let [a,b] ← object.nominalSelections.toOption | none
  let [unrelated] ← otherObject.nominalSelections.toOption | none
  let attachment ← publicSource.cursor.parent?
  let [noun,suffix] ← attachment.children | none
  return a.head.id == opinions.id && b.head.id == requests.id &&
    !a.collective && !b.collective &&
    a.shared.map Cursor.id == [attachment.id] && b.shared.map Cursor.id == [attachment.id] &&
    !unrelated.shared.any (·.id == attachment.id) &&
    !unrelated.dependents.any (·.id == attachment.id) &&
    noun.id == publicSource.id && noun.spelling == "群众" &&
    suffix.spelling == "的" && suffix.node.row.grammar.dependency == some .case &&
    publicSource.cursor.objectId.toOption == some ⟨"cn.subject.communityPublic"⟩ &&
    publicSource.cursor.modality.isNone && suffix.objectReference.toOption.isNone
#guard supportedEditions.all fun e => communityScope111 e == some true
CNLAW-END-TESTS -/
