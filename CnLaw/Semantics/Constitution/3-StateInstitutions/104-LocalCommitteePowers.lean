import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«095-LocalInstitutions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«096-LocalCongressStatus»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«027-PublicService»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«097-LocalDeputyElections»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«099-LocalCongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«101-LocalPersonnel»

/-! # 地方人大常委会六组职权 -/
namespace CnLaw.Semantics.Constitution.LocalCommitteePowers
open CnLaw CnLaw.Syntax CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.EthnicRelations
open CnLaw.Semantics.Constitution.StateInstitution
open CnLaw.Semantics.Constitution.LocalInstitutions
open CnLaw.Semantics.Constitution.LocalCongressStatus

open CnLaw.Semantics.Constitution.PublicService
open CnLaw.Semantics.Constitution.LocalDeputyElections
open CnLaw.Semantics.Constitution.LocalCongressPowers
open CnLaw.Semantics.Constitution.LocalPersonnel

formalized_article article104
  retained_from .enacted1982
  source 104
  where

  -- AI 层级原文：句子｜县级以上的地方各级人民代表大会常务委员会讨论、决定本行政区域内各方面工作的重大事项；监督本级人民政府、监察委员会、人民法院和人民检察院的工作；撤销本级人民政府的不适当的决定和命令；撤销下一级人民代表大会的不适当的决议；依照法律规定的权限决定国家机关工作人员的任免；在本级人民代表大会闭会期间，罢免和补选上一级人民代表大会的个别代表。
  | S standingPowers source "1"
      ({ conclusion := "县级以上地方人大常委会依各分句的对象和条件行使职权。",
         scopeNote := "机关层级、事项及行为均须匹配，最后一组另限本级人大闭会期间。",
         value := some (inclusive, threshold, congress, committee, majorMatters, supervisionScope,
           cancellation, staffing, deputyAction) })
    -- AI 层级原文：名词短语｜县级以上的地方各级人民代表大会常务委员会
    | NOUN
      -- AI 层级原文：名词短语·修饰｜县级以上的
      | NOUN .adjunction
        | NOUN "县级" =>
            use_term localStanding.countyRankTerm as threshold =>
              { explanation := "限县级以上。" }
        | ADP "以上" =>
            model inclusive := localStanding.inclusive =>
              { explanation := "包含本级。" }
        | PART "的", { explanation := "限定行权机关。", value := .term localStanding.threshold }
      | NOUN "地方各级人民代表大会" =>
          use_term powerOrgans.localCongressTerm =>
            model congress := ordinaryLocal.congress =>
              { explanation := "常委会所属人大。" }
      | NOUN "常务委员会" =>
          use_term localStanding.localCommitteeTerm as committee =>
            { explanation := "本句六组职权的主体。" }
    -- AI 层级原文：动词短语｜讨论、决定本行政区域内各方面工作的重大事项
    | VERB model majorMatters := (deliberations, territory, fields, significant, issues)
      -- AI 层级原文：动词短语｜讨论、决定
      | VERB collect deliberations
        | VERB "讨论" =>
            model discuss : ObjectId := ⟨"cn.action.discuss"⟩ =>
              { explanation := "讨论与决定分列。" }
        | PUNCT "、"
        | VERB "决定" .conj =>
            model decide := localGuarantee.decide =>
              { explanation := "针对重大事项。" }
      -- AI 层级原文：名词短语｜本行政区域内各方面工作的重大事项
      | NOUN
        | NOUN "本行政区域内" .nmod =>
            model territory := localGuarantee.area =>
              { explanation := "限本区域。" }
        | NOUN "各方面工作的" .nmod =>
            model fields : ObjectId := ⟨"cn.scope.allWorkAreas"⟩ =>
              { explanation := "各方面不排除重大性限制。" }
        | ADJ "重大" .amod =>
            model significant : ObjectId := ⟨"cn.qualifier.major"⟩ =>
              { explanation := "不扩大到所有琐细事项。" }
        | NOUN "事项" =>
            model issues : ObjectId := ⟨"cn.subject.workMatters"⟩ =>
              { explanation := "讨论与决定的共同对象。" }
    | PUNCT "；"
    -- AI 层级原文：动词短语｜监督本级人民政府、监察委员会、人民法院和人民检察院的工作
    | VERB .conj model supervisionScope := (inspect, same, agencies, work)
      | VERB "监督" =>
          model inspect : ObjectId := ⟨"cn.action.superviseAgencyWork"⟩ =>
            { explanation := "监督工作不等于有权撤销该机关任意文件。" }
      -- AI 层级原文：名词短语｜本级人民政府、监察委员会、人民法院和人民检察院的工作
      | NOUN
        -- AI 层级原文：名词短语·修饰｜本级人民政府、监察委员会、人民法院和人民检察院的
        | NOUN .adjunction
          | NOUN "本级" =>
              model same := executiveHeads.same =>
                { explanation := "修饰整组机关。" }
          -- AI 层级原文：名词短语｜人民政府、监察委员会、人民法院和人民检察院
          | NOUN collect agencies
            | NOUN "人民政府" =>
                use_term ordinaryLocal.governmentTerm =>
                  model government := ordinaryLocal.government =>
                    { explanation := "本级政府。" }
            | PUNCT "、"
            | NOUN "监察委员会" .conj retained_from .amended2018 =>
                model commission := stateOrganAccountability.supervisionCommission =>
                  { explanation := "本款自二〇一八年明列。" }
            | PUNCT "、" retained_from .amended2018
            | NOUN "人民法院" .conj =>
                model court := stateOrganAccountability.court =>
                  { explanation := "监督其工作。" }
            | CCONJ "和", { explanation := "检察院与前列机关同受监督。", value := .term standingPowers.inspect }
            | NOUN "人民检察院" .conj =>
                model prosecution := stateOrganAccountability.procuratorate =>
                  { explanation := "不等同法院。" }
          | PART "的", { explanation := "各机关工作。", value := .term standingPowers.inspect }
        | NOUN "工作" =>
            model work : ObjectId := ⟨"cn.subject.agencyWork"⟩ =>
              { explanation := "监督的对象。" }
    | PUNCT "；"
    -- AI 层级原文：动词短语｜撤销本级人民政府的不适当的决定和命令；撤销下一级人民代表大会的不适当的决议
    | VERB .conj model cancellation :=
        (fun (organ : ObjectId) level instrument =>
          if organ == ObjectId.ofString governmentIssuer.key && level == sameLevel && instruments.contains instrument then
            some (revoke, unsuitable)
          else if organ == ObjectId.ofString congressIssuer.key && level == lower && instrument == resolution then
            some (rescind, inappropriate)
          else none)
      -- AI 层级原文：动词短语｜撤销本级人民政府的不适当的决定和命令
      | VERB
        | VERB "撤销" =>
            model revoke := powers.revokeBinding.id =>
              { explanation := "撤销本级政府的决定和命令。" }
        -- AI 层级原文：名词短语｜本级人民政府的不适当的决定和命令
        | NOUN
          -- AI 层级原文：名词短语·修饰｜本级人民政府的
          | NOUN .adjunction
            | NOUN "本级" =>
                model sameLevel := executiveHeads.same =>
                  { explanation := "限定政府。" }
            | NOUN "人民政府" =>
                use_term ordinaryLocal.governmentTerm =>
                  model governmentIssuer := ordinaryLocal.government =>
                    { explanation := "决定或命令的发布方。" }
            | PART "的", { explanation := "政府的两类文件。", value := .term standingPowers.governmentIssuer }
          | ADJ "不适当的" .amod =>
              model unsuitable := countyOversight.defect =>
                { explanation := "两个文种均要求不适当。" }
          -- AI 层级原文：名词短语｜决定和命令
          | NOUN collect instruments
            | NOUN "决定" =>
                model decision : ObjectId := ⟨"cn.qualifier.decision"⟩ =>
                  { explanation := "此处为文件。" }
            | CCONJ "和"
            | NOUN "命令" .conj =>
                model order : ObjectId := ⟨"cn.qualifier.order"⟩ =>
                  { explanation := "不能换成下一级人大决议。" }
      | PUNCT "；"
      -- AI 层级原文：动词短语｜撤销下一级人民代表大会的不适当的决议
      | VERB .conj
        | VERB "撤销" =>
            model rescind := powers.revokeBinding.id =>
              { explanation := "限下一级人大决议。" }
        -- AI 层级原文：名词短语｜下一级人民代表大会的不适当的决议
        | NOUN
          -- AI 层级原文：名词短语·修饰｜下一级人民代表大会的
          | NOUN .adjunction
            | NOUN "下一级" =>
                model lower := localElection.immediatelyBelow =>
                  { explanation := "不及所有下级。" }
            | NOUN "人民代表大会" =>
                model congressIssuer := ordinaryLocal.congress =>
                  { explanation := "不延及下一级政府。" }
            | PART "的", { explanation := "限定决议。", value := .term standingPowers.congressIssuer }
          | ADJ "不适当的" .amod =>
              model inappropriate := countyOversight.defect =>
                { explanation := "仍须核定不适当。" }
          | NOUN "决议" =>
              model resolution := localGuarantee.resolution =>
                { explanation := "仅此文种。" }
    | PUNCT "；"
    -- AI 层级原文：动词短语｜依照法律规定的权限决定国家机关工作人员的任免
    | VERB .conj model staffing := (competence, determine, stateBody, staff, appointRemove)
      | ADP "依照法律规定的权限" .obl =>
          model competence := (localGuarantee.statutory, localGuarantee.authority) =>
            { explanation := "只支配决定任免。" }
      | VERB "决定" =>
          model determine := localGuarantee.decide =>
            { explanation := "决定任免。" }
      -- AI 层级原文：名词短语｜国家机关工作人员的任免
      | NOUN
        | NOUN "国家机关" .nmod =>
            use_term complianceDuty.stateAuthorityTerm =>
              model stateBody := complianceDuty.stateOrgans =>
                { explanation := "工作人员须任职于国家机关。" }
        | NOUN "工作人员" =>
            model staff := accountableAdministration.staff =>
              { explanation := "限定任免对象。" }
        | PART "的", { explanation := "对应人员。", value := .term standingPowers.staff }
        | NOUN "任免" =>
            model appointRemove : ObjectId := ⟨"cn.action.appointRemove"⟩ =>
              { explanation := "权限范围由法律确定。" }
    | PUNCT "；"
    -- AI 层级原文：动词短语｜在本级人民代表大会闭会期间，罢免和补选上一级人民代表大会的个别代表
    | VERB .conj model deputyAction :=
        (fun (facts : RelationClaims.EvidenceAt CnLaw.TemporalValidity.Day) session body act =>
          if deputyActs.contains act then
            some (higher, targetBody, individual, seat,
              facts.answer recess [(⟨"role.session"⟩, session), (⟨"role.body"⟩, body),
                (own, ObjectId.ofString recessBody.key)])
          else none)
      -- AI 层级原文：介词短语·修饰｜在本级人民代表大会闭会期间
      | ADP .adjunction
        | ADP "在", { explanation := "仅最后一组的期间。", value := .term standingPowers.recess }
        | NOUN "本级" =>
            model own := executiveHeads.same =>
              { explanation := "不是上一级人大。" }
        | NOUN "人民代表大会" =>
            model recessBody := ordinaryLocal.congress =>
              { explanation := "须核本级人大的会议状态。" }
        | NOUN "闭会期间" =>
            model recess : ObjectId := ⟨"cn.condition.localCongressRecess"⟩ =>
              { explanation := "无闭会证据不代作成立。" }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜罢免和补选
      | VERB collect deputyActs
        | VERB "罢免" =>
            model remove := executiveHeads.remove =>
              { explanation := "罢免个别代表。" }
        | CCONJ "和"
        | VERB "补选" .conj =>
            model byElection : ObjectId := ⟨"cn.action.byElection"⟩ =>
              { explanation := "补选另核。" }
      -- AI 层级原文：名词短语｜上一级人民代表大会的个别代表
      | NOUN
        -- AI 层级原文：名词短语·修饰｜上一级人民代表大会的
        | NOUN .adjunction
          | NOUN "上一级" =>
              model higher : ObjectId := ⟨"relation.administration.immediateHigher"⟩ =>
                { explanation := "仅直接上一级。" }
          | NOUN "人民代表大会" =>
              model targetBody : ObjectId := ⟨"cn.organ.peopleCongress"⟩ =>
                { explanation := "相对层级，不能把上一级一律限定为地方人大。" }
          | PART "的", { explanation := "限定代表。", value := .term standingPowers.targetBody }
        | ADJ "个别" .amod =>
            model individual : ObjectId := ⟨"cn.qualifier.individual"⟩ =>
              { explanation := "不构成整届改选权限。" }
        | NOUN "代表" =>
            model seat : ObjectId := ⟨"cn.role.peopleCongress.deputy"⟩ =>
              { explanation := "需另核上一级人大的具体身份和代表资格，不预设属于地方或全国人大。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.LocalCommitteePowers

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«104-LocalCommitteePowers»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Syntax CnLaw.Objects
open CnLaw.Semantics.Constitution.LocalCommitteePowers
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLawNational.N.Constitution.S001

#guard
  let rows := article104.reviewProjection.sentences
  rows.length == 6 && (rows.map (·.source.provision.edition)).eraseDups.length == 6 &&
    i_225.rules.length == 6 && i_225.rules.all (fun r => r.kind == .power) &&
    rows.any fun r => String.join r.tree.tokens == String.join (i_225.rules.map (·.quote))
#guard
  let dates := [CnLaw.Semantics.Constitution.Edition.enacted1982, .amended1988, .amended1993,
    .amended1999, .amended2004, .amended2018]
  dates.all fun e => (standingPowers.modelAt e).any fun m =>
    let (_, rank, _, actor, major, oversight, revoke, staffing, _) := m.expected
    let government : ObjectId := ⟨"prc.local_people_government"⟩
    let congress : ObjectId := ⟨"prc.local_people_congress"⟩
    let same : ObjectId := ⟨"cn.relation.sameLevel"⟩
    let lower : ObjectId := ⟨"relation.administration.immediateLower"⟩
    let resolution : ObjectId := ⟨"cn.subject.localResolution"⟩
    let order : ObjectId := ⟨"cn.qualifier.order"⟩
    let correct := some ((⟨"cn.action.revoke"⟩ : ObjectId), (⟨"cn.qualifier.inappropriate"⟩ : ObjectId))
    let agencies := ["prc.local_people_government"] ++
      (if e == .amended2018 then ["prc.supervision_organ"] else []) ++
      ["prc.people_court","prc.people_procuratorate"]
    (oversight.2.2.1.map (·.key)) == agencies && oversight.2.1 == same &&
      actor == ⟨"cn.organ.localCongress.standingCommittee"⟩ && rank == ⟨"cn.rank.local.county"⟩ &&
      major.1 == [⟨"cn.action.discuss"⟩, ⟨"cn.action.decide"⟩] &&
      major.2.2.2.1 == ⟨"cn.qualifier.major"⟩ && staffing.1.2 == ⟨"cn.scope.competence"⟩ &&
      staffing.2.2.2.2 == ⟨"cn.action.appointRemove"⟩ &&
      revoke government same order == correct && revoke government same ⟨"cn.qualifier.decision"⟩ == correct &&
      revoke congress lower resolution == correct && revoke government lower order == none &&
      revoke congress same resolution == none && revoke congress lower order == none &&
      revoke government same resolution == none
#guard
  (standingPowers.modelAt .amended2018).any fun m =>
    let (_, _, _, _, _, _, _, _, deputy) := m.expected
    let event : ObjectId := ⟨"test.session"⟩
    let body : ObjectId := ⟨"test.congress"⟩
    let recess : ObjectId := ⟨"cn.condition.localCongressRecess"⟩
    let roles : List (ObjectId × ObjectId) := [(⟨"role.session"⟩, event), (⟨"role.body"⟩, body),
      (⟨"cn.relation.sameLevel"⟩, ⟨"prc.local_people_congress"⟩)]
    let row : RelationClaims.DatedClaim Nat CnLaw.LawSource.SourceText :=
      ⟨fun role => roles.lookup role,
        ⟨event, [], [⟨event, recess, true, ⟨fun d => d == 20201201⟩, .recorded m.reading.source⟩]⟩⟩
    let query := fun d b action =>
      (deputy ⟨d, [⟨recess, [m.reading], []⟩], [row], fun _ _ => true⟩ event b action).map fun r =>
        (r.1, r.2.2.1, r.2.2.2.2)
    let expected := fun x => some ((⟨"relation.administration.immediateHigher"⟩ : ObjectId),
      (⟨"cn.qualifier.individual"⟩ : ObjectId), x)
    query 20201201 body ⟨"cn.action.byElection"⟩ == expected (some true) &&
      query 20201201 body ⟨"cn.action.remove"⟩ == expected (some true) &&
      query 20201201 ⟨"other.body"⟩ ⟨"cn.action.remove"⟩ == expected none &&
      query 20201202 body ⟨"cn.action.byElection"⟩ == expected none &&
      query 20201201 body ⟨"cn.action.revoke"⟩ == none
CNLAW-END-TESTS -/
