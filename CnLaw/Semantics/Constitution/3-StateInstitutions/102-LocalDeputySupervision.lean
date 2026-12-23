import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«095-LocalInstitutions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«096-LocalCongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«076-DeputyDuties»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«077-DeputySupervisionAndRecall»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«097-LocalDeputyElections»

/-! # 地方代表的监督主体及罢免对象 -/
namespace CnLaw.Semantics.Constitution.LocalDeputySupervision
open CnLaw CnLaw.Syntax CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.EthnicRelations
open CnLaw.Semantics.Constitution.StateInstitution
open CnLaw.Semantics.Constitution.LocalInstitutions
open CnLaw.Semantics.Constitution.LocalCongressStatus

open CnLaw.Semantics.Constitution.DeputyDuties
open CnLaw.Semantics.Constitution.DeputySupervisionAndRecall
open CnLaw.Semantics.Constitution.LocalDeputyElections

formalized_article article102
  retained_from .enacted1982
  source 102
  where

  | S localSupervision source "1"
    -- AI 层级原文：句子｜省、直辖市、设区的市的人民代表大会代表受原选举单位的监督；县、不设区的市、市辖区、乡、民族乡、镇的人民代表大会代表受选民的监督。
    | S
      -- AI 层级原文：从句｜省、直辖市、设区的市的人民代表大会代表受原选举单位的监督；县、不设区的市、市辖区、乡、民族乡、镇的人民代表大会代表受选民的监督
      | S  -- AI 层级原文：从句｜省、直辖市、设区的市的人民代表大会代表受原选举单位的监督
        | NOUN  -- AI 层级原文：名词短语｜省、直辖市、设区的市的人民代表大会代表
          | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜省、直辖市、设区的市的
            | NOUN collect unitAreas  -- AI 层级原文：名词短语｜省、直辖市、设区的市
              | NOUN "省" => model province := localElection.province => { explanation := "沿用第九十七条的省范围。" }
              | PUNCT "、"
              | NOUN "直辖市" .conj =>
                  use_term divisionOutline.municipalityTerm =>
                    model municipality := localElection.municipality =>
                      { explanation := "沿用第九十七条的直辖市范围。" }
              | PUNCT "、"
              | NOUN "设区的市" .conj =>
                  model city := localElection.city =>
                    { explanation := "沿用第九十七条的设区的市范围。" }
            | PART "的", { explanation := "区域限定本组代表所属的人大。", value := .term localSupervision.unitAreas }
          | NOUN "人民代表大会" => model unitBody := ordinaryLocal.congress => { explanation := "地方人大。" }
          | NOUN "代表" => use_term localElection.localDeputyTerm as unitDeputy => { explanation := "受监督的代表。" }
        | VERB  -- AI 层级原文：动词短语｜受原选举单位的监督
          | VERB "受" => model unitPassive : ObjectId := ⟨"relation.passive"⟩ => { explanation := "代表为受监督者。" }
          | NOUN  -- AI 层级原文：名词短语｜原选举单位的监督
            | NOUN "原选举单位" =>
                use_term publicContact.electingUnitTerm as unitActor =>
                  { explanation := "须是选出本代表的单位。" }
            | PART "的", { explanation := "标明监督主体。", value := .term localSupervision.unitActor }
            | NOUN "监督" => model unitInspect := supervision.inspect => { explanation := "不等同已经罢免。" }
      | PUNCT "；"
      | S .conj  -- AI 层级原文：从句｜县、不设区的市、市辖区、乡、民族乡、镇的人民代表大会代表受选民的监督
        | NOUN  -- AI 层级原文：名词短语｜县、不设区的市、市辖区、乡、民族乡、镇的人民代表大会代表
          | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜县、不设区的市、市辖区、乡、民族乡、镇的
            | NOUN collect voterAreas  -- AI 层级原文：名词短语｜县、不设区的市、市辖区、乡、民族乡、镇
              | NOUN "县" => model county := localElection.county => { explanation := "沿用第九十七条的县范围。" }
              | PUNCT "、"
              | NOUN "不设区的市" .conj =>
                  model unpartitionedCity := localElection.unpartitionedCity =>
                    { explanation := "沿用第九十七条的不设区的市范围。" }
              | PUNCT "、"
              | NOUN "市辖区" .conj =>
                  model district := localElection.district =>
                    { explanation := "沿用第九十七条的市辖区范围。" }
              | PUNCT "、"
              | NOUN "乡" .conj =>
                  model township := localElection.township =>
                    { explanation := "沿用第九十七条的乡范围。" }
              | PUNCT "、"
              | NOUN "民族乡" .conj =>
                  use_term divisionOutline.ethnicTownshipTerm =>
                    model ethnicTownship := localElection.ethnicTownship =>
                      { explanation := "沿用第九十七条的民族乡范围。" }
              | PUNCT "、"
              | NOUN "镇" .conj => model town := localElection.town => { explanation := "沿用第九十七条的镇范围。" }
            | PART "的", { explanation := "区域限定本组代表所属的人大。", value := .term localSupervision.voterAreas }
          | NOUN "人民代表大会" => model voterBody := ordinaryLocal.congress => { explanation := "地方人大。" }
          | NOUN "代表" => use_term localElection.localDeputyTerm as voterDeputy => { explanation := "受监督的代表。" }
        | VERB  -- AI 层级原文：动词短语｜受选民的监督
          | VERB "受" => model voterPassive : ObjectId := ⟨"relation.passive"⟩ => { explanation := "代表为受监督者。" }
          | NOUN  -- AI 层级原文：名词短语｜选民的监督
            | NOUN "选民" => use_term localElection.votersTerm as voterActor => { explanation := "本组由选民监督。" }
            | PART "的", { explanation := "标明监督主体。", value := .term localSupervision.voterActor }
            | NOUN "监督" => model voterInspect := supervision.inspect => { explanation := "不等同已经罢免。" }
      , { formalization := fun node =>
          model supervisor :=
            (fun (area : ObjectId) (districts : Option Bool) =>
              let accepts := fun (item : ObjectId × Option Bool) =>
                item.1 == area && (item.2.isNone || item.2 == districts)
              match localSupervision.unitAreas.any accepts, localSupervision.voterAreas.any accepts with
              | true, false => some (localSupervision.unitActor, localSupervision.unitInspect,
                  localSupervision.unitBody, localSupervision.unitDeputy)
              | false, true => some (localSupervision.voterActor, localSupervision.voterInspect,
                  localSupervision.voterBody, localSupervision.voterDeputy)
              | _, _ => none) => node }
    | PUNCT "。"

  | S localRecall source "2"
    -- AI 层级原文：句子｜地方各级人民代表大会代表的选举单位和选民有权依照法律规定的程序罢免由他们选出的代表。
    | NOUN  -- AI 层级原文：名词短语｜地方各级人民代表大会代表的选举单位和选民
      | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜地方各级人民代表大会代表的
        | NOUN "地方各级人民代表大会" =>
            use_term powerOrgans.localCongressTerm as body =>
              { explanation := "限定代表所属机关。" }
        | NOUN "代表" => use_term localElection.localDeputyTerm as seat => { explanation := "与后文代表同一身份。" }
        | PART "的", { explanation := "限定两类选举主体。", value := .term localRecall.seat }
      | NOUN collect electors  -- AI 层级原文：名词短语｜选举单位和选民
        | NOUN "选举单位" => model unit := localSupervision.unitActor => { explanation := "须另核选举关联。" }
        | CCONJ "和"
        | NOUN "选民" .conj =>
            use_term localElection.votersTerm as voters =>
              { explanation := "不因具有选民资格即可罢免任意代表。" }
    | VERB  -- AI 层级原文：动词短语｜有权依照法律规定的程序罢免由他们选出的代表
      | AUX "有权" => model powerKind := (.power : NKind) => { explanation := "职权不等于已行使。" }
      | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜依照法律规定的程序
        | ADP "依照", { explanation := "修饰罢免。", value := .term localRecall.procedure }
        | NOUN  -- AI 层级原文：名词短语｜法律规定的程序
          | NOUN "法律" =>
              use_term constitutionalSupremacy.nationalLawTerm as statute =>
                { explanation := "程序依据。" }
          | VERB "规定的" .acl => model prescribe := recallPower.prescribe => { explanation := "限定程序。" }
          | NOUN "程序" => model procedure := recallPower.procedure => { explanation := "须核本次罢免的程序。" }
      | VERB "罢免" => model remove := recallPower.remove => { explanation := "与监督分开。" }
      | NOUN  -- AI 层级原文：名词短语｜由他们选出的代表
        | VERB .adjunction  -- AI 层级原文：动词短语·修饰｜由他们选出的
          | ADP "由", { explanation := "引出选举主体。", value := .term localRecall.elect }
          | PRON "他们" => model who := localRecall.electors => { explanation := "回指选举单位和选民。" }
          | VERB "选出" => model elect := localElection.elect => { explanation := "核对第九十七条选举事实。" }
          | PART "的", { explanation := "限定罢免对象。", value := .term localRecall.elect }
        | NOUN "代表" => use_term localElection.localDeputyTerm as target => { explanation := "不能跨人替代。" }
      , { formalization := fun node =>
          model recallAt :=
            (fun (facts : RelationClaims.EvidenceAt CnLaw.TemporalValidity.Day) area districts actorKind actor
                body deputy election recallEvent => do
              let (expected, _, organ, position) ← localSupervision.supervisor area districts
              if expected != actorKind || !localRecall.who.contains actorKind || position != localRecall.target ||
                  organ != localRecall.body then none
              else some (localRecall.powerKind, localElection.electionAt facts area districts election actor body deputy,
                facts.answer localRecall.procedure [(⟨"role.event"⟩, recallEvent), (⟨"role.action"⟩, localRecall.remove),
                  (⟨"role.actor"⟩, actor), (⟨"role.body"⟩, body), (⟨"role.target"⟩, deputy),
                  (⟨"role.statute"⟩, localRecall.statute)])) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.LocalDeputySupervision

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«102-LocalDeputySupervision»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Syntax CnLaw.Objects
open CnLaw.Semantics.Constitution.LocalDeputySupervision
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLawNational.N.Constitution.S001

open CnLaw.Semantics.Constitution.LocalDeputyElections
#guard
  let rows := article102.reviewProjection.sentences
  rows.length == 12 && (rows.map (·.source.provision.edition)).eraseDups.length == 6 &&
    i_220.rules.map (·.kind) == [.duty,.duty] && i_221.rules.map (·.kind) == [.power] &&
    rows.all fun r =>
      let rules := if r.source.provision.paragraph == "1" then i_220.rules else i_221.rules
      String.join (rules.map (·.quote)) == String.join r.tree.tokens
#guard
  let query := fun area flag => (localSupervision.supervisor area flag).map (·.1)
  let unit := some (⟨"cn.constitution.art76.electingUnit"⟩ : ObjectId)
  let voters := some (⟨"cn.role.elector"⟩ : ObjectId)
  query divisionOutline.kindProvince none == unit && query divisionOutline.kindMunicipality none == unit &&
    query divisionOutline.kindCity (some true) == unit && query divisionOutline.kindCity (some false) == voters &&
    query divisionOutline.kindCity none == none &&
    [divisionOutline.kindCounty, cityDivision.district, divisionOutline.kindTownship,
      divisionOutline.kindEthnicTownship, divisionOutline.kindTown].all (fun k => query k none == voters)
#guard
  let event : ObjectId := ⟨"test.election"⟩
  let actor : ObjectId := ⟨"test.elector"⟩
  let body : ObjectId := ⟨"test.body"⟩
  let person : ObjectId := ⟨"test.candidate"⟩
  let roles : List (ObjectId × ObjectId) := [(⟨"role.event"⟩, event), (⟨"role.actor"⟩, actor),
    (⟨"role.actorKind"⟩, ⟨"cn.role.elector"⟩), (⟨"role.mode"⟩, ⟨"cn.election.direct"⟩),
    (⟨"role.body"⟩, body), (⟨"role.bodySystem"⟩, ⟨"cn.classification.state-organ"⟩), (⟨"role.bodyKind"⟩, ⟨"prc.local_people_congress"⟩),
    (⟨"role.areaKind"⟩, divisionOutline.kindCity), (⟨"role.candidate"⟩, person),
    (⟨"role.position"⟩, ⟨"cn.role.localCongress.deputy"⟩)]
  let reading := localElection.model.reading
  let act : ObjectId := ⟨"cn.action.electLocalDeputy"⟩
  let row : CnLaw.Objects.RelationClaims.DatedClaim Nat CnLaw.LawSource.SourceText :=
    ⟨fun role => roles.lookup role,
      ⟨event, [], [⟨event, act, true, ⟨fun d => d == 20201201⟩, .recorded reading.source⟩]⟩⟩
  let removal : ObjectId := ⟨"test.removal"⟩
  let proc : ObjectId := ⟨"cn.constitution.art77.procedure"⟩
  let removalRoles : List (ObjectId × ObjectId) := [(⟨"role.event"⟩, removal),
    (⟨"role.action"⟩, ⟨"cn.constitution.art77.remove"⟩), (⟨"role.actor"⟩, actor),
    (⟨"role.body"⟩, body), (⟨"role.target"⟩, person),
    (⟨"role.statute"⟩, ⟨"cn.constitution.art5.nationalLaw"⟩)]
  let basis := localRecall.model.reading
  let record : RelationClaims.DatedClaim Nat CnLaw.LawSource.SourceText :=
    ⟨fun role => removalRoles.lookup role,
      ⟨removal, [], [⟨removal, proc, true, ⟨fun d => d == 20201201⟩, .recorded basis.source⟩]⟩⟩
  let query := fun flag a p => localRecall.recallAt
    ⟨20201201, [⟨act, [reading], []⟩, ⟨proc, [basis], []⟩], [row, record], fun _ _ => true⟩
    divisionOutline.kindCity flag ⟨"cn.role.elector"⟩ a body p
  query (some false) actor person event removal == some (.power, some true, some true) &&
    query (some false) actor person event event == some (.power, some true, none) &&
    query (some false) actor person removal removal == some (.power, none, some true) &&
    query (some false) actor actor event removal == some (.power, none, none) &&
    query (some false) person person event removal == some (.power, none, none) &&
    query (some true) actor person event removal == none

-- Read the supervising party from the cited clause in each edition.
#guard
  let ref := localSupervision.supervisorRef
  article102.retainedEditions.all fun edition =>
    (localRecall.modelAt edition).any fun citingModel =>
      (ref.resolve? citingModel.reading.source).any fun link =>
        link.target.provision.paragraph == "1" &&
        link.target.provision.edition == citingModel.reading.source.provision.edition &&
        (link.value divisionOutline.kindCity (some false)).map (·.1) == some ⟨"cn.role.elector"⟩ &&
        (link.value divisionOutline.kindCity (some true)).map (·.1) ==
          some ⟨"cn.constitution.art76.electingUnit"⟩ &&
        (link.value divisionOutline.kindCity none).isNone

-- A function-valued projection must also follow the supplied edition record.
#guard
  [CnLaw.Semantics.Constitution.Edition.enacted1982, .amended2018].all fun edition =>
    (localSupervision.modelAt edition).any fun model =>
      let select := localSupervision.supervisorRef.field.select
      let missing := { model.expected with supervisor := fun _ _ => none }
      (select model.expected divisionOutline.kindProvince none).isSome &&
        (select missing divisionOutline.kindProvince none).isNone

example : (localSupervision.modelAt .enacted1982).map (·.expected.supervisor) =
    some localSupervision.supervisor := rfl

-- The selected sentence must expose the same operations as its named nodes.
example : (localRecall.modelAt .amended2018).map (·.expected.recallAt) = some localRecall.recallAt := rfl
CNLAW-END-TESTS -/
