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

  | S standingPowers source "1"
    -- AI 层级原文：句子｜县级以上的地方各级人民代表大会常务委员会讨论、决定本行政区域内各方面工作的重大事项；监督本级人民政府、人民法院和人民检察院的工作；撤销本级人民政府的不适当的决定和命令；撤销下一级人民代表大会的不适当的决议；依照法律规定的权限决定国家机关工作人员的任免；在本级人民代表大会闭会期间，罢免和补选上一级人民代表大会的个别代表。
      ({ conclusion := "县级以上地方人大常委会依各分句的对象和条件行使职权。",
         scopeNote := "机关层级、事项及行为均须匹配，最后一组另限本级人大闭会期间。",
         value := some powerFrames })
    | NOUN .nsubj  -- AI 层级原文：名词短语｜县级以上的地方各级人民代表大会常务委员会
      | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜县级以上的
        | NOUN "县级" => use_term localStanding.countyRankTerm as threshold => { explanation := "限县级以上。" }
        | ADP "以上" .nmod => model inclusive := localStanding.inclusive => { explanation := "包含本级。" }
        | PART "的", { explanation := "限定行权机关。", value := .term localStanding.threshold }
      | NOUN "地方各级人民代表大会" .nmod =>
          use_term powerOrgans.localCongressTerm as congress =>
            { explanation := "常委会所属人大。" }
      | NOUN "常务委员会" =>
          use_term localStanding.localCommitteeTerm as committee =>
            { explanation := "本句六组职权的主体。" }
    | VERB as powerFrames model powerKind : NKind := .power
      | VERB
        -- AI 层级原文：动词短语｜讨论、决定本行政区域内各方面工作的重大事项
        | VERB  -- AI 层级原文：动词短语｜讨论、决定
          | VERB "讨论" => model discuss : ObjectId := ⟨"cn.action.discuss"⟩ => { explanation := "讨论与决定分列。" }
          | PUNCT "、"
          | VERB "决定" .conj => model decide := localGuarantee.decide => { explanation := "针对重大事项。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜本行政区域内各方面工作的重大事项
          | NOUN "本行政区域内" .nmod => model territory := localGuarantee.area => { explanation := "限本区域。" }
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
      | VERB .conj
        -- AI 层级原文：动词短语｜监督本级人民政府、人民法院和人民检察院的工作
        | VERB "监督" =>
            model inspect : ObjectId := ⟨"cn.action.superviseAgencyWork"⟩ =>
              { explanation := "监督工作不等于有权撤销该机关任意文件。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜本级人民政府、人民法院和人民检察院的工作
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜本级人民政府、人民法院和人民检察院的
            | NOUN .adjunction .nmod
              | NOUN "本级" => model same := executiveHeads.same => { explanation := "修饰整组机关。" }
              , { description := "本级共同限定列举机关。", adjunctDistribution := .distributive }
            | NOUN  -- AI 层级原文：名词短语｜人民政府、人民法院和人民检察院
              | NOUN "人民政府" =>
                  use_term ordinaryLocal.governmentTerm as government =>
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
          | NOUN "工作" => model work : ObjectId := ⟨"cn.subject.agencyWork"⟩ => { explanation := "监督的对象。" }
      | PUNCT "；"
      | VERB .conj as governmentCancellation  -- AI 层级原文：动词短语｜撤销本级人民政府的不适当的决定和命令
        | VERB "撤销" => model revoke := powers.revokeBinding => { explanation := "撤销本级政府的决定和命令。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜本级人民政府的不适当的决定和命令
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜本级人民政府的
            , { description := "本级政府限定两类文件。", adjunctDistribution := .distributive }
            | NOUN "本级" .nmod => model sameLevel := executiveHeads.same => { explanation := "限定政府。" }
            | NOUN "人民政府" =>
                use_term ordinaryLocal.governmentTerm as governmentIssuer =>
                  { explanation := "决定或命令的发布方。" }
            | PART "的", { explanation := "政府的两类文件。", value := .term standingPowers.governmentIssuer }
          | ADJ .adjunction .amod
            | ADJ "不适当的" => model unsuitable := countyOversight.defect => { explanation := "两个文种均要求不适当。" }
            , { description := "不适当分别限定两类文件。", adjunctDistribution := .distributive }
          | NOUN  -- AI 层级原文：名词短语｜决定和命令
            | NOUN "决定" => model decision : ObjectId := ⟨"cn.qualifier.decision"⟩ => { explanation := "此处为文件。" }
            | CCONJ "和"
            | NOUN "命令" .conj =>
                model order : ObjectId := ⟨"cn.qualifier.order"⟩ =>
                  { explanation := "不能换成下一级人大决议。" }
      | PUNCT "；"
      | VERB .conj as congressCancellation  -- AI 层级原文：动词短语｜撤销下一级人民代表大会的不适当的决议
        | VERB "撤销" => model rescind := powers.revokeBinding => { explanation := "限下一级人大决议。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜下一级人民代表大会的不适当的决议
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜下一级人民代表大会的
            | NOUN "下一级" .nmod => model lower := localElection.immediatelyBelow => { explanation := "不及所有下级。" }
            | NOUN "人民代表大会" =>
                model congressIssuer := ordinaryLocal.congress =>
                  { explanation := "不延及下一级政府。" }
            | PART "的", { explanation := "限定决议。", value := .term standingPowers.congressIssuer }
          | ADJ "不适当的" .amod =>
              model inappropriate := countyOversight.defect =>
                { explanation := "仍须核定不适当。" }
          | NOUN "决议" => model resolution := localGuarantee.resolution => { explanation := "仅此文种。" }
      | PUNCT "；"
      | VERB .conj
        -- AI 层级原文：动词短语｜依照法律规定的权限决定国家机关工作人员的任免
        | ADP .adjunction .obl
          | ADP "依照", { explanation := "只支配决定任免。" }
          | NOUN .obl
            | ADJ "法律规定的" .amod => model statutory := localGuarantee.statutory => { explanation := "须有法律依据。" }
            | NOUN "权限" => model competence := localGuarantee.authority => { explanation := "只在法定权限内。" }
        | VERB "决定" => model determine := localGuarantee.decide => { explanation := "决定任免。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜国家机关工作人员的任免
          | NOUN .adjunction .nmod
            | NOUN "国家机关" .nmod =>
                use_term complianceDuty.stateAuthorityTerm =>
                  model stateBody := complianceDuty.stateOrgans =>
                    { explanation := "工作人员须任职于国家机关。" }
            | NOUN "工作人员" => model staff := accountableAdministration.staff => { explanation := "限定任免对象。" }
            | PART "的" .case, { explanation := "对应人员。" }
          | NOUN "任免" =>
              model appointRemove : ObjectId := ⟨"cn.action.appointRemove"⟩ =>
                { explanation := "权限范围由法律确定。" }
      | PUNCT "；"
      | VERB .conj as deputyAction
        | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜在本级人民代表大会闭会期间
          | ADP "在", { explanation := "仅最后一组的期间。" }
          | NOUN .obl
            | NOUN .adjunction .nmod
              | NOUN "本级" .nmod => model own := executiveHeads.same => { explanation := "不是上一级人大。" }
              | NOUN "人民代表大会" =>
                  model recessBody := ordinaryLocal.congress =>
                    { explanation := "须核本级人大的会议状态。" }
            | NOUN "闭会期间" =>
                model recess : ObjectId := ⟨"cn.condition.localCongressRecess"⟩ =>
                  { explanation := "无闭会证据不代作成立。" }
        | PUNCT "，"
        | VERB  -- AI 层级原文：动词短语｜罢免和补选
          | VERB "罢免" => model remove := executiveHeads.remove => { explanation := "罢免个别代表。" }
          | CCONJ "和"
          | VERB "补选" .conj =>
              model byElection : ObjectId := ⟨"cn.action.byElection"⟩ =>
                { explanation := "补选另核。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜上一级人民代表大会的个别代表
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜上一级人民代表大会的
            | NOUN "上一级" .nmod =>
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
import CnLaw.Kernel.Syntax.Query.SourceQueries.BranchEvents
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«104-LocalCommitteePowers»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Syntax CnLaw.Objects
open CnLaw.Semantics.Constitution.LocalCommitteePowers
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLawNational.N.Constitution.S001

#guard
  let rows := article104.reviewProjection.get.sentences
  rows.length == 6 && (rows.map (·.source.provision.edition)).eraseDups.length == 6 &&
    i_225.rules.length == 6 && i_225.rules.all (fun r => r.kind == .power) &&
    rows.any fun r => String.join r.tree.tokens == String.join (i_225.rules.map (·.quote))
private def boundAt (member : SourceNominalMember) (source : GornAddress)
    (role : UD.DepRel) : List (SourceBinding (Option ObjectId)) :=
  member.attachments.filterMap fun edge =>
    if edge.governedSource == source && edge.role == role then
      match edge.facet with | some (.bound binding) => some binding | _ => none
    else none

private def boundValues (member : SourceNominalMember) : List ObjectId :=
  member.attachments.filterMap fun edge => match edge.facet with
    | some (.bound binding) => binding.value
    | _ => none

private def refOf (binding : SourceBinding (Option ObjectId)) : Option ObjectRef :=
  binding.referent.orElse (fun _ => binding.value.map ObjectRef.object)

private def matchesCancellation (frame : SourcePredicateFrame) (organ : ObjectRef)
    (level instrument : ObjectId) : Bool :=
  frame.predicate == some ⟨"cn.action.revoke"⟩ &&
    (frame.argumentAt? .obj).any (fun argument => argument.nominalStructure.any fun member =>
      member.headBinding.bind (·.value) == some instrument &&
        (boundAt member member.headSource .amod).any (·.value == some ⟨"cn.qualifier.inappropriate"⟩) &&
        (boundAt member member.headSource .nmod).any (fun owner =>
          refOf owner == some organ && (boundAt member owner.source .nmod).any (·.value == some level)))

#guard
  let dates := [CnLaw.Semantics.Constitution.Edition.enacted1982, .amended1988, .amended1993,
    .amended1999, .amended2004, .amended2018]
  dates.all fun e => Id.run do
    let some model := standingPowers.modelAt e | return false
    let [discuss, decide, oversight, revokeGovernment, revokeCongress, staffing, removal, election] := model.expected | return false
    let frames := model.expected
    let government : ObjectRef := .category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_government"⟩
    let congress : ObjectRef := .category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_congress"⟩
    let same : ObjectId := ⟨"cn.relation.sameLevel"⟩
    let lower : ObjectId := ⟨"relation.administration.immediateLower"⟩
    let resolution : ObjectId := ⟨"cn.subject.localResolution"⟩
    let order : ObjectId := ⟨"cn.qualifier.order"⟩
    let decision : ObjectId := ⟨"cn.qualifier.decision"⟩
    let agencies := [government] ++
      (if e == .amended2018 then [.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.supervision_organ"⟩] else []) ++
      [.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.people_court"⟩,
       .category ⟨"cn.classification.state-organ"⟩ ⟨"prc.people_procuratorate"⟩]
    let actualAgencies := (oversight.argumentAt? .obj).any (fun a =>
      match a.nominalStructure with
      | [member] =>
        let owners := boundAt member member.headSource .nmod
        owners.map refOf == agencies.map some &&
          owners.all (fun owner => (boundAt member owner.source .nmod).any (·.value == some same))
      | _ => false)
    let validMajor := [discuss, decide].all fun f =>
      (f.argumentAt? .obj).any (fun a => a.nominalStructure.any fun member =>
        (boundValues member).contains ⟨"cn.qualifier.major"⟩ &&
        (boundValues member).contains ⟨"cn.scope.ownAdministrativeArea"⟩)
    let validSubject := frames.all fun f =>
      f.membersAt? .nsubj == some [⟨"cn.organ.localCongress.standingCommittee"⟩] &&
        (f.argumentAt? .nsubj).any (fun a => a.nominalStructure.any fun member =>
          (boundValues member).contains ⟨"cn.rank.local.county"⟩)
    let validDeputies := [removal,election].all fun f =>
      f.membersAt? .obl == some [⟨"cn.condition.localCongressRecess"⟩] &&
      (f.argumentAt? .obj).any (fun a => a.nominalStructure.any fun member =>
        (boundValues member).contains ⟨"relation.administration.immediateHigher"⟩ &&
        (boundValues member).contains ⟨"cn.qualifier.individual"⟩)
    let revoke := fun organ level instrument =>
      [revokeGovernment,revokeCongress].any (fun f => matchesCancellation f organ level instrument)
    return validSubject && actualAgencies && validMajor && validDeputies &&
      [discuss,decide].map (·.predicate) == [some ⟨"cn.action.discuss"⟩,some ⟨"cn.action.decide"⟩] &&
      staffing.membersAt? .obl == some [⟨"cn.scope.competence"⟩] &&
      staffing.membersAt? .obj == some [⟨"cn.action.appointRemove"⟩] &&
      revoke government same order && revoke government same decision &&
      revoke congress lower resolution && !revoke government lower order &&
      !revoke congress same resolution && !revoke congress lower order &&
      !revoke government same resolution
#guard
  (standingPowers.modelAt .amended2018).any fun model =>
    let event : ObjectId := ⟨"test.session"⟩
    let body : ObjectId := ⟨"test.congress"⟩
    let recess : ObjectId := ⟨"cn.condition.localCongressRecess"⟩
    let roles : List (ObjectId × ObjectId) := [(⟨"role.session"⟩, event), (⟨"role.body"⟩, body),
      (⟨"role.ownerSystem"⟩, ⟨"cn.classification.state-organ"⟩), (⟨"cn.relation.sameLevel"⟩, ⟨"prc.local_people_congress"⟩)]
    let row : RelationClaims.DatedClaim Nat CnLaw.LawSource.SourceText :=
      ⟨fun role => roles.lookup role,
        ⟨event, [], [⟨event, recess, true, ⟨fun d => d == 20201201⟩, .recorded model.reading.source⟩]⟩⟩
    let query (d : Nat) (b action : ObjectId) : Option Bool :=
      match standingPowers.deputyAction.queryAt .amended2018 with
      | none => none
      | some q => q.evaluate ({
        evidence := ⟨d, [⟨recess, [model.reading], []⟩], [row], fun _ _ => true⟩
        sourceRoles := [⟨⟨"role.ownerSystem"⟩,[.argument .obl [.nmod]],.system⟩,
          ⟨⟨"cn.relation.sameLevel"⟩,[.argument .obl [.nmod]],.kind⟩]
        observedRoles := [(⟨"role.session"⟩,event),(⟨"role.body"⟩,b)]
        predicate := some action
        premise := some (.argument .obl) } : PredicateEventCase Nat)
    query 20201201 body ⟨"cn.action.byElection"⟩ == some true &&
      query 20201201 body ⟨"cn.action.remove"⟩ == some true &&
      query 20201201 ⟨"other.body"⟩ ⟨"cn.action.remove"⟩ == none &&
      query 20201202 body ⟨"cn.action.byElection"⟩ == none &&
      query 20201201 body ⟨"cn.action.revoke"⟩ == none
CNLAW-END-TESTS -/
