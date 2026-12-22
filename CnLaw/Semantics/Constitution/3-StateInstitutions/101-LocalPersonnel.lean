import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«095-LocalInstitutions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«096-LocalCongressStatus»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«063-CongressRemoval»

/-! # 地方人大选举、罢免及检察长报批程序 -/
namespace CnLaw.Semantics.Constitution.LocalPersonnel
open CnLaw CnLaw.Syntax CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.EthnicRelations
open CnLaw.Semantics.Constitution.StateInstitution
open CnLaw.Semantics.Constitution.LocalInstitutions
open CnLaw.Semantics.Constitution.LocalCongressStatus

formalized_article article101
  retained_from .enacted1982
  source 101
  where

  -- AI 层级原文：句子｜地方各级人民代表大会分别选举并且有权罢免本级人民政府的省长和副省长、市长和副市长、县长和副县长、区长和副区长、乡长和副乡长、镇长和副镇长。
  | S executiveHeads source "1"
    | NOUN "地方各级人民代表大会" =>
        use_term powerOrgans.localCongressTerm =>
          model congress := ordinaryLocal.congress =>
            { explanation := "依各自层级行使。" }
    -- AI 层级原文：动词短语｜分别选举并且有权罢免本级人民政府的省长和副省长、市长和副市长、县长和副县长、区长和副区长、乡长和副乡长、镇长和副镇长
    | VERB
      | ADV "分别" =>
          model respectively : ObjectId := ⟨"relation.correspondingLevel"⟩ =>
            { explanation := "各级人大只对应本级职位。" }
      -- AI 层级原文：动词短语｜选举并且有权罢免
      | VERB collect actions
        | VERB "选举" =>
            model elect := powers.electPresident.id =>
              { explanation := "复用选举动作，不沿用全国人大或国家主席职位。" }
        | CCONJ "并且"
        | VERB "有权罢免" .conj =>
            model remove := removals.removeAction.id =>
              { explanation := "罢免职权与实际行使分开。" }
      -- AI 层级原文：名词短语｜本级人民政府的省长和副省长、市长和副市长、县长和副县长、区长和副区长、乡长和副乡长、镇长和副镇长
      | NOUN
        -- AI 层级原文：名词短语·修饰｜本级人民政府的
        | NOUN .adjunction
          | NOUN "本级" =>
              model same : ObjectId := ⟨"cn.relation.sameLevel"⟩ =>
                { explanation := "不适用于下级政府。" }
          | NOUN "人民政府" =>
              use_term ordinaryLocal.governmentTerm =>
                model government := ordinaryLocal.government =>
                  { explanation := "职位所属的机关。" }
          | PART "的", { explanation := "限定六组正副职。", value := .term executiveHeads.same }
        -- AI 层级原文：名词短语｜省长和副省长、市长和副市长、县长和副县长、区长和副区长、乡长和副乡长、镇长和副镇长
        | NOUN collect positions
          -- AI 层级原文：名词短语｜省长和副省长
          | NOUN
            | NOUN "省长" =>
                model provinceHead : ObjectId := ⟨"cn.office.province.head"⟩ =>
                  { explanation := "省政府正职。" }
            | CCONJ "和"
            | NOUN "副省长" .conj =>
                model provinceDeputy : ObjectId := ⟨"cn.office.province.deputy"⟩ =>
                  { explanation := "省政府副职。" }
          | PUNCT "、"
          -- AI 层级原文：名词短语｜市长和副市长
          | NOUN .conj
            | NOUN "市长" =>
                model cityHead : ObjectId := ⟨"cn.office.city.head"⟩ =>
                  { explanation := "市政府正职。" }
            | CCONJ "和"
            | NOUN "副市长" .conj =>
                model cityDeputy : ObjectId := ⟨"cn.office.city.deputy"⟩ =>
                  { explanation := "市政府副职。" }
          | PUNCT "、"
          -- AI 层级原文：名词短语｜县长和副县长
          | NOUN .conj
            | NOUN "县长" =>
                model countyHead : ObjectId := ⟨"cn.office.county.head"⟩ =>
                  { explanation := "县政府正职。" }
            | CCONJ "和"
            | NOUN "副县长" .conj =>
                model countyDeputy : ObjectId := ⟨"cn.office.county.deputy"⟩ =>
                  { explanation := "县政府副职。" }
          | PUNCT "、"
          -- AI 层级原文：名词短语｜区长和副区长
          | NOUN .conj
            | NOUN "区长" =>
                model districtHead : ObjectId := ⟨"cn.office.district.head"⟩ =>
                  { explanation := "区政府正职。" }
            | CCONJ "和"
            | NOUN "副区长" .conj =>
                model districtDeputy : ObjectId := ⟨"cn.office.district.deputy"⟩ =>
                  { explanation := "区政府副职。" }
          | PUNCT "、"
          -- AI 层级原文：名词短语｜乡长和副乡长
          | NOUN .conj
            | NOUN "乡长" =>
                model townshipHead : ObjectId := ⟨"cn.office.township.head"⟩ =>
                  { explanation := "乡政府正职。" }
            | CCONJ "和"
            | NOUN "副乡长" .conj =>
                model townshipDeputy : ObjectId := ⟨"cn.office.township.deputy"⟩ =>
                  { explanation := "乡政府副职。" }
          | PUNCT "、"
          -- AI 层级原文：名词短语｜镇长和副镇长
          | NOUN .conj
            | NOUN "镇长" =>
                model townHead : ObjectId := ⟨"cn.office.town.head"⟩ =>
                  { explanation := "镇政府正职。" }
            | CCONJ "和"
            | NOUN "副镇长" .conj =>
                model townDeputy : ObjectId := ⟨"cn.office.town.deputy"⟩ =>
                  { explanation := "镇政府副职。" }
      , { formalization := fun node =>
          model root_field authority :=
            (fun (action office : ObjectId) =>
              if executiveHeads.actions.contains action &&
                executiveHeads.positions.any (fun pair => pair.1 == office || pair.2 == office) then
                some (executiveHeads.congress, executiveHeads.respectively, executiveHeads.same, executiveHeads.government)
              else none) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜县级以上的地方各级人民代表大会选举并且有权罢免本级监察委员会主任、本级人民法院院长和本级人民检察院检察长。
  | S localOfficers source "2"
      ({ conclusion := "县级以上地方人大选举并有权罢免本级所列职务。",
         scopeNote := "职务与本级机关配对，检察长报批程序另见下一句。",
         value := some (actor, inclusive, threshold, actions, supervision.toList ++ [justice, prosecution]) })
    -- AI 层级原文：名词短语｜县级以上的地方各级人民代表大会
    | NOUN
      -- AI 层级原文：名词短语·修饰｜县级以上的
      | NOUN .adjunction
        | NOUN "县级" =>
            use_term localStanding.countyRankTerm as threshold =>
              { explanation := "此款起适用县级门槛。" }
        | ADP "以上" =>
            model inclusive := localStanding.inclusive =>
              { explanation := "包括县级。" }
        | PART "的", { explanation := "限制人大层级。", value := .term localOfficers.threshold }
      | NOUN "地方各级人民代表大会" =>
          use_term powerOrgans.localCongressTerm =>
            model actor := ordinaryLocal.congress =>
              { explanation := "不以同级政府替代。" }
    -- AI 层级原文：动词短语｜选举并且有权罢免本级监察委员会主任、本级人民法院院长和本级人民检察院检察长
    | VERB
      -- AI 层级原文：动词短语｜选举并且有权罢免
      | VERB collect actions
        | VERB "选举" =>
            model elect := executiveHeads.elect =>
              { explanation := "选举动作。" }
        | CCONJ "并且"
        | VERB "有权罢免" .conj =>
            model remove := executiveHeads.remove =>
              { explanation := "罢免职权。" }
      -- AI 层级原文：名词短语｜本级监察委员会主任、本级人民法院院长和本级人民检察院检察长
      | NOUN
        -- AI 层级原文：名词短语｜本级监察委员会主任
        | NOUN retained_from .amended2018 model supervision := (supervisionCommissionLevel, supervisionCommission, supervisionDirectorOffice)
          -- AI 层级原文：名词短语·修饰｜本级监察委员会
          | NOUN .adjunction
            | NOUN "本级" =>
                model supervisionCommissionLevel := executiveHeads.same =>
                  { explanation := "限本级机关。" }
            | NOUN "监察委员会" =>
                model supervisionCommission := (ObjectId.ofString stateOrganAccountability.supervisionCommission.key) =>
                  { explanation := "地方监察委员会，不引用中央机关身份。" }
          | NOUN "主任" =>
              model supervisionDirectorOffice := powers.supervisionDirectorOffice.id =>
                { explanation := "职位由本级监察委员会限定。" }
        | PUNCT "、" retained_from .amended2018
        -- AI 层级原文：名词短语｜本级人民法院院长
        | NOUN model justice := (courtLevel, court, courtPresidentOffice)
          -- AI 层级原文：名词短语·修饰｜本级人民法院
          | NOUN .adjunction
            | NOUN "本级" =>
                model courtLevel := executiveHeads.same =>
                  { explanation := "限本级机关。" }
            | NOUN "人民法院" =>
                model court := (ObjectId.ofString stateOrganAccountability.court.key) =>
                  { explanation := "地方人民法院，不引用中央机关身份。" }
          | NOUN "院长" =>
              model courtPresidentOffice := powers.courtPresidentOffice.id =>
                { explanation := "职位由本级人民法院限定。" }
        | CCONJ "和", { explanation := "法院院长与检察长均受选举和罢免支配。", value := .term executiveHeads.actions }
        -- AI 层级原文：名词短语｜本级人民检察院检察长
        | NOUN .conj model prosecution := (procuratorateLevel, procuratorate, procuratorGeneralOffice)
          -- AI 层级原文：名词短语·修饰｜本级人民检察院
          | NOUN .adjunction
            | NOUN "本级" =>
                model procuratorateLevel := executiveHeads.same =>
                  { explanation := "限本级机关。" }
            | NOUN "人民检察院" =>
                model procuratorate := (ObjectId.ofString stateOrganAccountability.procuratorate.key) =>
                  { explanation := "地方人民检察院，不引用中央机关身份。" }
          | NOUN "检察长" =>
              model procuratorGeneralOffice := powers.procuratorGeneralOffice.id =>
                { explanation := "职位由本级人民检察院限定。" }
    | PUNCT "。"

  -- AI 层级原文：句子｜选出或者罢免人民检察院检察长，须报上级人民检察院检察长提请该级人民代表大会常务委员会批准。
  | S procuratorApproval source "2"
    -- AI 层级原文：动词短语·修饰｜选出或者罢免人民检察院检察长
    | VERB .adjunction
      -- AI 层级原文：动词短语｜选出或者罢免
      | VERB collect triggers
        | VERB "选出" =>
            model choose := executiveHeads.elect =>
              { explanation := "选出该职人员。" }
        | CCONJ "或者"
        | VERB "罢免" .conj =>
            model remove := executiveHeads.remove =>
              { explanation := "两种情形任一触发。" }
      -- AI 层级原文：名词短语｜人民检察院检察长
      | NOUN
        | NOUN "人民检察院" =>
            model institution := (ObjectId.ofString stateOrganAccountability.procuratorate.key) =>
              { explanation := "不及法院或监察委员会。" }
        | NOUN "检察长" =>
            model position := powers.procuratorGeneralOffice.id =>
              { explanation := "本级报批对象的职位。" }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜须报上级人民检察院检察长提请该级人民代表大会常务委员会批准
    | VERB
      | AUX "须" =>
          model required := (.procedure : NKind) =>
            { explanation := "报批要求，不证明已经批准。" }
      | VERB "报" =>
          model submit : ObjectId := ⟨"cn.action.submitPersonnel"⟩ =>
            { explanation := "报给上级检察长。" }
      -- AI 层级原文：名词短语｜上级人民检察院检察长
      | NOUN
        | NOUN "上级" =>
            model higher : ObjectId := ⟨"cn.relation.superiorLevel"⟩ =>
              { explanation := "上级检察院所属层级。" }
        | NOUN "人民检察院" =>
            model superior := procuratorApproval.institution =>
              { explanation := "承接上级限定。" }
        | NOUN "检察长" =>
            model requester := procuratorApproval.position =>
              { explanation := "提请人，不是最终批准机关。" }
      -- AI 层级原文：动词短语｜提请该级人民代表大会常务委员会批准
      | VERB
        | VERB "提请" =>
            model request : ObjectId := ⟨"cn.action.requestApproval"⟩ =>
              { explanation := "由上级检察长提请。" }
        -- AI 层级原文：名词短语｜该级人民代表大会常务委员会
        | NOUN
          | PRON "该级" =>
              model level := procuratorApproval.higher =>
                { explanation := "回指上级而非原选举层级。" }
          | NOUN "人民代表大会" =>
              model owner := ordinaryLocal.congress =>
                { explanation := "批准机关所属人大。" }
          | NOUN "常务委员会" =>
              use_term localStanding.localCommitteeTerm as committee =>
                { explanation := "由该级常委会批准。" }
        | VERB "批准" =>
            model approve := powers.approvePlan.id =>
              { explanation := "批准须有独立证据。" }
      , { formalization := fun node =>
          model root_field procedureAt :=
            (fun (facts : RelationClaims.EvidenceAt CnLaw.TemporalValidity.Day) event act institution position
                candidate superiorChief committee =>
              if procuratorApproval.triggers.contains act && institution == procuratorApproval.institution &&
                position == procuratorApproval.position then
                some (procuratorApproval.required,
                  facts.answer procuratorApproval.submit [(⟨"role.event"⟩, event), (⟨"role.action"⟩, act),
                    (⟨"role.candidate"⟩, candidate), (⟨"role.recipient"⟩, superiorChief)],
                  facts.answer procuratorApproval.request [(⟨"role.event"⟩, event), (⟨"role.action"⟩, act),
                    (⟨"role.candidate"⟩, candidate), (⟨"role.actor"⟩, superiorChief),
                    (⟨"role.position"⟩, procuratorApproval.requester),
                    (procuratorApproval.higher, procuratorApproval.superior), (⟨"role.recipient"⟩, committee)],
                  facts.answer procuratorApproval.approve [(⟨"role.event"⟩, event), (⟨"role.action"⟩, act),
                    (⟨"role.candidate"⟩, candidate), (⟨"role.actor"⟩, committee),
                    (⟨"role.organKind"⟩, procuratorApproval.committee),
                    (procuratorApproval.level, ObjectId.ofString procuratorApproval.owner.key)])
              else none) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.LocalPersonnel

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«101-LocalPersonnel»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Syntax CnLaw.Objects
open CnLaw.Semantics.Constitution.LocalPersonnel
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLawNational.N.Constitution.S001

#guard
  let rows := article101.reviewProjection.sentences
  rows.length == 18 && (rows.map (·.source.provision.edition)).eraseDups.length == 6 &&
    i_218.rules.map (·.kind) == [.power] && i_219.rules.map (·.kind) == [.power,.procedure] &&
    (rows.filter (fun r => r.source.provision.paragraph == "1")).all
      (fun r => String.join r.tree.tokens == String.join (i_218.rules.map (·.quote))) &&
    (i_219.rules.map (·.quote)).all (fun quote => rows.any (fun r => String.join r.tree.tokens == quote))
#guard
  let dates := [CnLaw.Semantics.Constitution.Edition.enacted1982, .amended1988, .amended1993,
    .amended1999, .amended2004, .amended2018]
  let entry := fun (organ office : ObjectId) => ((⟨"cn.relation.sameLevel"⟩ : ObjectId), organ, office)
  let fixed := [entry ⟨"prc.people_court"⟩ ⟨"cn.office.courtPresident"⟩,
    entry ⟨"prc.people_procuratorate"⟩ ⟨"cn.office.procuratorGeneral"⟩]
  dates.all fun e => (localOfficers.modelAt e).any fun m =>
    let (actor, inclusive, rank, actions, positions) := m.expected
    actor.key == "prc.local_people_congress" && inclusive == ⟨"relation.rank.atLeast"⟩ &&
      rank == ⟨"cn.rank.local.county"⟩ && actions == [⟨"cn.action.elect"⟩, ⟨"cn.action.remove"⟩] &&
      positions == (if e == .amended2018 then
        entry ⟨"prc.supervision_organ"⟩ ⟨"cn.office.supervisionDirector"⟩ :: fixed else fixed)
#guard executiveHeads.positions.length == 6 &&
  (executiveHeads.authority ⟨"cn.action.elect"⟩ ⟨"cn.office.town.deputy"⟩).isSome &&
  (executiveHeads.authority ⟨"cn.action.remove"⟩ ⟨"cn.office.city.head"⟩).isSome &&
  (executiveHeads.authority ⟨"cn.action.elect"⟩ ⟨"cn.office.courtPresident"⟩).isNone
#guard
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
    (⟨"cn.relation.superiorLevel"⟩, ⟨"prc.local_people_congress"⟩)]
  let reading := procuratorApproval.model.reading
  let row : RelationClaims.DatedClaim Nat CnLaw.LawSource.SourceText :=
    ⟨fun role => roles.lookup role,
      ⟨event, [], [⟨event, approve, true, ⟨fun d => d == 20201201⟩, .recorded reading.source⟩]⟩⟩
  let query := fun act office body =>
    procuratorApproval.procedureAt ⟨20201201, [⟨approve, [reading], []⟩], [row], fun _ _ => true⟩
      event act ⟨"prc.people_procuratorate"⟩ office person chief body
  query elect position committee == some (.procedure, none, none, some true) &&
    query elect position chief == some (.procedure, none, none, none) &&
    query ⟨"cn.action.remove"⟩ position committee == some (.procedure, none, none, none) &&
    query elect ⟨"cn.office.courtPresident"⟩ committee == none
CNLAW-END-TESTS -/
