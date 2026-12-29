import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-! # 地方人大选举、罢免及检察长报批程序 -/
namespace CnLaw.Semantics.Constitution.LocalPersonnel
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article101
  retained_from .enacted1982
  source 101
  where

  | S executiveHeads source "1"
    -- AI 层级原文：句子｜地方各级人民代表大会分别选举并且有权罢免本级人民政府的省长和副省长、市长和副市长、县长和副县长、区长和副区长、乡长和副乡长、镇长和副镇长。
    | NOUN "地方各级人民代表大会" .nsubj =>
        use_term powerOrgans.localCongressTerm as congress =>
          { explanation := "依各自层级行使。" }
    | VERB
      -- AI 层级原文：动词短语｜分别选举并且有权罢免本级人民政府的省长和副省长、市长和副市长、县长和副县长、区长和副区长、乡长和副乡长、镇长和副镇长
      | ADV "分别" .advmod =>
          model respectively : ObjectId := ⟨"relation.correspondingLevel"⟩ =>
            { explanation := "各级人大只对应本级职位。" }
      | VERB  -- AI 层级原文：动词短语｜选举并且有权罢免
        | VERB "选举" =>
            model elect := powers.electPresident =>
              { explanation := "复用选举动作，不沿用全国人大或国家主席职位。" }
        | CCONJ "并且"
        | VERB .conj
          | AUX "有权" .aux => model removalPower : NKind := .power => { explanation := "罢免职权与实际行使分开。" }
          | VERB "罢免" => model remove := removals.removeAction => { explanation := "实际行为。" }
      | NOUN .obj
        -- AI 层级原文：名词短语｜本级人民政府的省长和副省长、市长和副市长、县长和副县长、区长和副区长、乡长和副乡长、镇长和副镇长
        | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜本级人民政府的
          , { description := "本级政府共同限定所列正副职位。", adjunctDistribution := .distributive }
          | NOUN "本级" .nmod => model same : ObjectId := ⟨"cn.relation.sameLevel"⟩ => { explanation := "不适用于下级政府。" }
          | NOUN "人民政府" =>
              use_term ordinaryLocal.governmentTerm as government =>
                { explanation := "职位所属的机关。" }
          | PART "的", { explanation := "限定六组正副职。", value := .term executiveHeads.same }
        | NOUN
          -- AI 层级原文：名词短语｜省长和副省长、市长和副市长、县长和副县长、区长和副区长、乡长和副乡长、镇长和副镇长
          | NOUN  -- AI 层级原文：名词短语｜省长和副省长
            | NOUN "省长" =>
                model provinceHead : ObjectId := ⟨"cn.office.province.head"⟩ =>
                  { explanation := "省政府正职。" }
            | CCONJ "和"
            | NOUN "副省长" .conj =>
                model provinceDeputy : ObjectId := ⟨"cn.office.province.deputy"⟩ =>
                  { explanation := "省政府副职。" }
          | PUNCT "、"
          | NOUN .conj  -- AI 层级原文：名词短语｜市长和副市长
            | NOUN "市长" => model cityHead : ObjectId := ⟨"cn.office.city.head"⟩ => { explanation := "市政府正职。" }
            | CCONJ "和"
            | NOUN "副市长" .conj =>
                model cityDeputy : ObjectId := ⟨"cn.office.city.deputy"⟩ =>
                  { explanation := "市政府副职。" }
          | PUNCT "、"
          | NOUN .conj  -- AI 层级原文：名词短语｜县长和副县长
            | NOUN "县长" =>
                model countyHead : ObjectId := ⟨"cn.office.county.head"⟩ =>
                  { explanation := "县政府正职。" }
            | CCONJ "和"
            | NOUN "副县长" .conj =>
                model countyDeputy : ObjectId := ⟨"cn.office.county.deputy"⟩ =>
                  { explanation := "县政府副职。" }
          | PUNCT "、"
          | NOUN .conj  -- AI 层级原文：名词短语｜区长和副区长
            | NOUN "区长" =>
                model districtHead : ObjectId := ⟨"cn.office.district.head"⟩ =>
                  { explanation := "区政府正职。" }
            | CCONJ "和"
            | NOUN "副区长" .conj =>
                model districtDeputy : ObjectId := ⟨"cn.office.district.deputy"⟩ =>
                  { explanation := "区政府副职。" }
          | PUNCT "、"
          | NOUN .conj  -- AI 层级原文：名词短语｜乡长和副乡长
            | NOUN "乡长" =>
                model townshipHead : ObjectId := ⟨"cn.office.township.head"⟩ =>
                  { explanation := "乡政府正职。" }
            | CCONJ "和"
            | NOUN "副乡长" .conj =>
                model townshipDeputy : ObjectId := ⟨"cn.office.township.deputy"⟩ =>
                  { explanation := "乡政府副职。" }
          | PUNCT "、"
          | NOUN .conj  -- AI 层级原文：名词短语｜镇长和副镇长
            | NOUN "镇长" => model townHead : ObjectId := ⟨"cn.office.town.head"⟩ => { explanation := "镇政府正职。" }
            | CCONJ "和"
            | NOUN "副镇长" .conj =>
                model townDeputy : ObjectId := ⟨"cn.office.town.deputy"⟩ =>
                  { explanation := "镇政府副职。" }
    | PUNCT "。"

  | S localOfficers source "2"
    -- AI 层级原文：句子｜县级以上的地方各级人民代表大会选举并且有权罢免本级人民法院院长和本级人民检察院检察长。
      ({ conclusion := "县级以上地方人大选举并有权罢免本级所列职务。",
         scopeNote := "职务与本级机关配对，检察长报批程序另见下一句。" })
    | NOUN .nsubj  -- AI 层级原文：名词短语｜县级以上的地方各级人民代表大会
      | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜县级以上的
        | NOUN "县级" => use_term localStanding.countyRankTerm as threshold => { explanation := "此款起适用县级门槛。" }
        | ADP "以上" .nmod => model inclusive := localStanding.inclusive => { explanation := "包括县级。" }
        | PART "的", { explanation := "限制人大层级。", value := .term localOfficers.threshold }
      | NOUN "地方各级人民代表大会" =>
          use_term powerOrgans.localCongressTerm as actor =>
            { explanation := "不以同级政府替代。" }
    | VERB as officeFrames  -- AI 层级原文：动词短语｜选举并且有权罢免本级人民法院院长和本级人民检察院检察长
      | VERB  -- AI 层级原文：动词短语｜选举并且有权罢免
        | VERB "选举" => model elect := executiveHeads.elect => { explanation := "选举动作。" }
        | CCONJ "并且"
        | VERB .conj
          | AUX "有权" .aux => model removalPower : NKind := .power => { explanation := "罢免职权。" }
          | VERB "罢免" => model remove := executiveHeads.remove => { explanation := "罢免行为。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜本级人民法院院长和本级人民检察院检察长
        | NOUN retained_from .amended2018
          -- AI 层级原文：名词短语｜本级监察委员会主任
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜本级监察委员会
            | NOUN "本级" .nmod =>
                model supervisionCommissionLevel := executiveHeads.same =>
                  { explanation := "限本级机关。" }
            | NOUN "监察委员会" =>
                model supervisionCommission := stateOrganAccountability.supervisionCommission =>
                  { explanation := "地方监察委员会，不引用中央机关身份。" }
          | NOUN "主任" =>
              model supervisionDirectorOffice := powers.supervisionDirectorOffice =>
                { explanation := "职位由本级监察委员会限定。" }
        | PUNCT "、" retained_from .amended2018
        | NOUN category NOUN .conj retained_from .amended2018  -- AI 层级原文：名词短语｜本级人民法院院长
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜本级人民法院
            | NOUN "本级" .nmod => model courtLevel := executiveHeads.same => { explanation := "限本级机关。" }
            | NOUN "人民法院" =>
                model court := stateOrganAccountability.court =>
                  { explanation := "地方人民法院，不引用中央机关身份。" }
          | NOUN "院长" =>
              model courtPresidentOffice := powers.courtPresidentOffice =>
                { explanation := "职位由本级人民法院限定。" }
        | CCONJ "和", { explanation := "法院院长与检察长均受选举和罢免支配。" }
        | NOUN .conj
          -- AI 层级原文：名词短语｜本级人民检察院检察长
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜本级人民检察院
            | NOUN "本级" .nmod => model procuratorateLevel := executiveHeads.same => { explanation := "限本级机关。" }
            | NOUN "人民检察院" =>
                model procuratorate := stateOrganAccountability.procuratorate =>
                  { explanation := "地方人民检察院，不引用中央机关身份。" }
          | NOUN "检察长" =>
              model procuratorGeneralOffice := powers.procuratorGeneralOffice =>
                { explanation := "职位由本级人民检察院限定。" }
    | PUNCT "。"

  | S procuratorApproval source "2"
    -- AI 层级原文：句子｜选出或者罢免人民检察院检察长，须报上级人民检察院检察长提请该级人民代表大会常务委员会批准。
    | VERB .adjunction  -- AI 层级原文：动词短语·修饰｜选出或者罢免人民检察院检察长
      | VERB as triggers  -- AI 层级原文：动词短语｜选出或者罢免
        | VERB "选出" => model choose := executiveHeads.elect => { explanation := "选出该职人员。" }
        | CCONJ "或者"
        | VERB "罢免" .conj => model remove := executiveHeads.remove => { explanation := "两种情形任一触发。" }
      | NOUN  -- AI 层级原文：名词短语｜人民检察院检察长
        | NOUN "人民检察院" =>
            model institution := stateOrganAccountability.procuratorate =>
              { explanation := "不及法院或监察委员会。" }
        | NOUN "检察长" =>
            model position := powers.procuratorGeneralOffice =>
              { explanation := "本级报批对象的职位。" }
    | PUNCT "，"
    | VERB  -- AI 层级原文：动词短语｜须报上级人民检察院检察长提请该级人民代表大会常务委员会批准
      | AUX "须" => model required := (.procedure : NKind) => { explanation := "报批要求，不证明已经批准。" }
      | VERB "报" => model submit : ObjectId := ⟨"cn.action.submitPersonnel"⟩ => { explanation := "报给上级检察长。" }
      | NOUN  -- AI 层级原文：名词短语｜上级人民检察院检察长
        | NOUN "上级" =>
            model higher : ObjectId := ⟨"cn.relation.superiorLevel"⟩ =>
              { explanation := "上级检察院所属层级。" }
        | NOUN "人民检察院" => model superior := procuratorApproval.institution => { explanation := "承接上级限定。" }
        | NOUN "检察长" =>
            model requester := procuratorApproval.position =>
              { explanation := "提请人，不是最终批准机关。" }
      | VERB  -- AI 层级原文：动词短语｜提请该级人民代表大会常务委员会批准
        | VERB "提请" =>
            model request : ObjectId := ⟨"cn.action.requestApproval"⟩ =>
              { explanation := "由上级检察长提请。" }
        | NOUN  -- AI 层级原文：名词短语｜该级人民代表大会常务委员会
          | PRON "该级" => model level := procuratorApproval.higher => { explanation := "回指上级而非原选举层级。" }
          | NOUN "人民代表大会" => model owner := ordinaryLocal.congress => { explanation := "批准机关所属人大。" }
          | NOUN "常务委员会" =>
              use_term localStanding.localCommitteeTerm as committee =>
                { explanation := "由该级常委会批准。" }
        | VERB "批准" => model approve := powers.approvePlan => { explanation := "批准须有独立证据。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.LocalPersonnel

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«031-SpecialAdministrativeRegions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«058-LegislativePower»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«063-CongressRemoval»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«067-StandingCommitteePowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«078-CongressLegislativeReservation»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«079-PresidentialElection»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«095-LocalInstitutions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«096-LocalCongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«101-LocalPersonnel»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«112-AutonomousOrganComposition»
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLawNational.N.Constitution.S001.Part002
import CnLaw.Kernel.Syntax.Tree.Predication

namespace AssemblyTest101
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.Tests
open InstitutionEvidence LocalPersonnel
private def inputs := [
  GeneralPrinciple.article1,
  GeneralPrinciple.article2,
  GeneralPrinciple.article3,
  EthnicRelations.article4,
  RuleOfLaw.article5,
  GeneralPrinciple.article30,
  GeneralPrinciple.article31,
  CongressStatus.article57,
  LegislativePower.article58,
  StateInstitution.article62,
  StateInstitution.article63,
  StandingCommitteePowers.article67,
  CongressLegislativeReservation.article78,
  PresidentialElection.article79,
  LocalInstitutions.article95,
  LocalCongressStatus.article96,
  LocalPersonnel.article101,
  StateInstitution.article112]
private def registry := (History.registryFor inputs).toOption
open CnLawNational.N.Constitution.S001

#guard Id.run do
  let some rows := CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article101] article101 | return false
  return rows.length == 18 && (rows.map (·.source.provision.edition)).eraseDups.length == 6 &&
    i_218.rules.map (·.kind) == [.power] && i_219.rules.map (·.kind) == [.power,.procedure] &&
    (rows.filter (fun r => r.source.provision.paragraph == "1")).all
      (fun r => r.source.quotation == String.join (i_218.rules.map (·.quote))) &&
    (i_219.rules.map (·.quote)).all (fun quote => rows.any (fun r => r.source.quotation == quote))

private def officers {db : Registry Edition} {key : ProvisionId} (s : Selected db key)
    (first second : Lean.Name) (body : ObjectRef) : Option (Cursor s) := do
  let elect ← (← loc s first).predication.toOption
  let remove ← (← loc s second).predication.toOption
  guard (idAt elect.predicate == some ⟨"cn.action.elect"⟩ &&
    idAt remove.predicate == some ⟨"cn.action.remove"⟩ &&
    elect.modality.isNone && remove.modality == some .power &&
    elect.subject.id == remove.subject.id && refAt elect.subject == some body &&
    elect.object.id == remove.object.id)
  return elect.object

#guard History.supportedEditions.all fun e => (show Option Bool from do
    let db ← registry
    let s ← (db.atEdition (article101.key `executiveHeads) e).toOption
    let wrong ← (db.atEdition (article101.key `localOfficers) e).toOption
    let expected := ["province","city","county","district","township","town"].flatMap fun place =>
      ["head","deputy"].map fun kind => ObjectId.ofString ("cn.office." ++ place ++ "." ++ kind)
    let government : ObjectRef := .category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_government"⟩
    let congress : ObjectRef := .category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_congress"⟩
    let same : ObjectId := ⟨"cn.relation.sameLevel"⟩
    let target ← officers s `executiveHeads.elect `executiveHeads.remove congress
    let organization ← target.role .nmod
    let group ← target.projectedGroup
    let pairs ← group.members.mapM fun pair => do
      let [head,deputy] := (← pair.coordination).members | none
      return [← idAt head,← idAt deputy]
    return pairs.flatten == expected && pairs.length == 6 &&
      refAt organization == some government && idAt (← organization.role .nmod) == some same &&
      !(pairs.flatten.contains ⟨"cn.office.courtPresident"⟩) &&
      !validate s wrong.record.site s.record.tree.rows) == some true

#guard
  let dates := [CnLaw.Semantics.Constitution.Edition.enacted1982, .amended1988, .amended1993,
    .amended1999, .amended2004, .amended2018]
  let system : ObjectId := ⟨"cn.classification.state-organ"⟩
  let same : ObjectId := ⟨"cn.relation.sameLevel"⟩
  let congress : ObjectRef := .category system ⟨"prc.local_people_congress"⟩
  let fixed : List (ObjectRef × ObjectId) := [
    (.category system ⟨"prc.people_court"⟩,⟨"cn.office.courtPresident"⟩),
    (.category system ⟨"prc.people_procuratorate"⟩,⟨"cn.office.procuratorGeneral"⟩)]
  dates.all fun e => (show Option Bool from do
    let s ← ((← registry).atEdition (article101.key `localOfficers) e).toOption
    let expected := if e == .amended2018 then
      (.category system ⟨"prc.supervision_organ"⟩,⟨"cn.office.supervisionDirector"⟩) :: fixed else fixed
    let target ← officers s `localOfficers.elect `localOfficers.remove congress
    let range ← (← (← loc s `localOfficers).role .nsubj).role .nmod
    let seats ← (pieces target).mapM fun member => do
      let organ ← member.role .nmod
      guard (idAt (← organ.role .nmod) == some same)
      return (← refAt organ, ← idAt member)
    return seats == expected && idAt range == some ⟨"cn.rank.local.county"⟩ &&
      idAt (← range.role .nmod) == some ⟨"relation.rank.atLeast"⟩) == some true

#guard History.supportedEditions.all fun e => (show Option Bool from do
  let s ← ((← registry).atEdition (article101.key `procuratorApproval) e).toOption
  let reading := stated s
  let event : ObjectId := ⟨"test.vote"⟩
  let person : ObjectId := ⟨"test.prosecutor"⟩
  let chief : ObjectId := ⟨"test.superiorChief"⟩
  let committee : ObjectId := ⟨"test.committee"⟩
  let elect : ObjectId := ⟨"cn.action.elect"⟩
  let approve : ObjectId := ⟨"cn.action.approve"⟩
  let position : ObjectId := ⟨"cn.office.procuratorGeneral"⟩
  let roles : List (ObjectId × ObjectId) := [(⟨"role.event"⟩, event), (⟨"role.action"⟩, elect),
    (⟨"role.candidate"⟩, person), (⟨"role.actor"⟩, committee),
    (⟨"role.organKind"⟩, ⟨"cn.organ.localCongress.standingCommittee"⟩),
    (⟨"role.ownerSystem"⟩, ⟨"cn.classification.state-organ"⟩), (⟨"cn.relation.superiorLevel"⟩, ⟨"prc.local_people_congress"⟩)]
  let row : RelationClaims.DatedClaim Nat CnLaw.LawSource.SourceText :=
    ⟨fun role => roles.lookup role,
      ⟨event, [], [⟨event, approve, true, ⟨fun d => d == 20201201⟩, .recorded reading.source⟩]⟩⟩
  let facts : RelationClaims.EvidenceAt Nat := ⟨20201201,[⟨approve,[reading],[]⟩],[row],fun _ _ => true⟩
  let triggers ← (pieces (← loc s `procuratorApproval.triggers)).mapM idAt
  let .category sys cat ← refAt (← loc s `procuratorApproval.owner) | none
  let .category supSys supKind ← refAt (← loc s `procuratorApproval.superior) | none
  let institution ← refAt (← loc s `procuratorApproval.institution)
  let office ← idAt (← loc s `procuratorApproval.position)
  let requester ← idAt (← loc s `procuratorApproval.requester)
  let recipient ← idAt (← loc s `procuratorApproval.committee)
  let higher ← idAt (← loc s `procuratorApproval.higher)
  let level ← idAt (← loc s `procuratorApproval.level)
  let report ← idAt (← loc s `procuratorApproval.submit)
  let request ← idAt (← loc s `procuratorApproval.request)
  let approval ← idAt (← loc s `procuratorApproval.approve)
  let some (.modality kind) := (← (← loc s `procuratorApproval.required).binding).meaning | none
  guard (requester == office && institution == .category supSys supKind && level == higher)
  let check (act : ObjectId) (organ : ObjectRef) (seat body : ObjectId) : Option (NKind × Option Bool × Option Bool × Option Bool) := do
    guard (triggers.contains act && organ == institution && seat == office)
    let participants : List (ObjectId × ObjectId) :=
      [(⟨"role.event"⟩,event),(⟨"role.action"⟩,act),(⟨"role.candidate"⟩,person)]
    return (kind,
      facts.answer report (participants ++ [(⟨"role.recipient"⟩,chief)]),
      facts.answer request (participants ++ [(⟨"role.actor"⟩,chief),(⟨"role.position"⟩,requester),
        (⟨"role.superiorSystem"⟩,supSys),(higher,supKind),(⟨"role.recipient"⟩,body)]),
      facts.answer approval (participants ++ [(⟨"role.actor"⟩,body),(⟨"role.organKind"⟩,recipient),
        (⟨"role.ownerSystem"⟩,sys),(level,cat)]))
  let query := fun act => check act (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.people_procuratorate"⟩)
  return check elect (.category ⟨"other.system"⟩ ⟨"prc.people_procuratorate"⟩) position committee == none &&
  query elect position committee == some (.procedure, none, none, some true) &&
    query elect position chief == some (.procedure, none, none, none) &&
    query ⟨"cn.action.remove"⟩ position committee == some (.procedure, none, none, none) &&
    query elect ⟨"cn.office.courtPresident"⟩ committee == none) == some true

end AssemblyTest101
CNLAW-END-TESTS -/
