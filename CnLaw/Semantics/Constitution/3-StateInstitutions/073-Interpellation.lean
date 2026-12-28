import CnLaw.Semantics.Constitution.«3-StateInstitutions».«086-StateCouncilOrganization»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«059-CongressComposition»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«061-CongressSessions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«072-ProposalRights»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»

/-!
# 质询权与受质询机关的答复义务

代表和常委会组成人员各有对应会期。核验提出权、实际质询的相对机关和该机关的答复义务，分别使用对应证据。
-/

namespace CnLaw.Semantics.Constitution.Interpellation
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution.CongressComposition
open CnLaw.Semantics.Constitution.CongressSessions (annual)
open CnLaw.Semantics.Constitution.ProposalRights (proposal)

formalized_article article73
  retained_from .enacted1982
  where
  | S interpellation source 73 "1"
    -- AI 层级原文：句子｜全国人民代表大会代表在全国人民代表大会开会期间，全国人民代表大会常务委员会组成人员在常务委员会开会期间，有权依照法律规定的程序提出对国务院或者国务院各部、各委员会的质询案。
    | NOUN as routes
      -- AI 层级原文：名词短语｜全国人民代表大会代表在全国人民代表大会开会期间，全国人民代表大会常务委员会组成人员在常务委员会开会期间
      | NOUN  -- AI 层级原文：名词短语｜全国人民代表大会代表在全国人民代表大会开会期间
        | NOUN  -- AI 层级原文：名词短语｜全国人民代表大会代表
          | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm as deputyBody =>
              { explanation := "沿用第二条的全国人民代表大会。" }
          | NOUN "代表" =>
              use_term composition.deputyTerm as deputy =>
                { explanation := "沿用第五十九条的全国人大代表。" }
        | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜在全国人民代表大会开会期间
          | ADP "在", { explanation := "引出全国人大代表所对应的会期。", value := .term interpellation.deputySession }
          | NOUN  -- AI 层级原文：名词短语｜全国人民代表大会开会期间
            | VERB .adjunction  -- AI 层级原文：动词短语·修饰｜全国人民代表大会开会
              | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm as deputySession =>
                  { explanation := "沿用第二条的全国人民代表大会。" }
              | VERB "开会" => model deputySitting := annual.hold => { explanation := "事实是全国人大开会。" }
            | NOUN "期间", { explanation := "期限限于该会议期间。", value := .term interpellation.deputySitting }
      | PUNCT "，"
      | NOUN .conj  -- AI 层级原文：名词短语｜全国人民代表大会常务委员会组成人员在常务委员会开会期间
        | NOUN  -- AI 层级原文：名词短语｜全国人民代表大会常务委员会组成人员
          | PROPN "全国人民代表大会常务委员会" => use_term standing.npcscTerm as memberBody =>
              { explanation := "沿用第五十七条的全国人大常委会。" }
          | NOUN "组成人员" =>
              use_term proposal.committeeMemberTerm as member =>
                { explanation := "承接第七十二条的常委会组成人员。" }
        | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜在常务委员会开会期间
          | ADP "在", { explanation := "引出常委会组成人员所对应的会期。", value := .term interpellation.memberSession }
          | NOUN  -- AI 层级原文：名词短语｜常务委员会开会期间
            | VERB .adjunction  -- AI 层级原文：动词短语·修饰｜常务委员会开会
              | PROPN "常务委员会" => use_term standing.npcscTerm as memberSession =>
                  { explanation := "在本句回指全国人大常委会。" }
              | VERB "开会" => model memberSitting := annual.hold => { explanation := "事实是常委会开会。" }
            | NOUN "期间", { explanation := "期限限于该会议期间。", value := .term interpellation.memberSitting }
    | PUNCT "，"
    | VERB  -- AI 层级原文：动词短语｜有权依照法律规定的程序提出对国务院或者国务院各部、各委员会的质询案
      | VERB "有", { explanation := "引出提出质询的权利。", value := .term interpellation.authorization }
      | NOUN "权" => model authorization : NKind := .right => { explanation := "本句赋予依法提出质询案的权利。" }
      | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜依照法律规定的程序
        | ADP "依照", { explanation := "规范提出质询的法律依据。", value := .term interpellation.procedure }
        | NOUN  -- AI 层级原文：名词短语｜法律规定的程序
          | VERB .adjunction  -- AI 层级原文：动词短语·修饰｜法律规定的
            | NOUN "法律" => model statute := proposal.statute => { explanation := "法律是程序依据。" }
            | VERB "规定" => model prescribe := proposal.prescribe => { explanation := "用法律规定的程序。" }
            | PART "的", { explanation := "连接法律规定与程序。", value := .term interpellation.prescribe }
          | NOUN "程序" =>
              model procedure := proposal.procedure =>
                { explanation := "本次质询的程序须按适用法律查明。" }
      | VERB "提出" =>
          model submit : ObjectId := ⟨"cn.constitution.art73.submit"⟩ =>
            { explanation := "提出的对象是质询案。" }
      | NOUN  -- AI 层级原文：名词短语｜对国务院或者国务院各部、各委员会的质询案
        | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜对国务院或者国务院各部、各委员会的
          | ADP "对", { explanation := "引出本案相对机关的范围。", value := .term interpellation.cabinet }
          | NOUN  -- AI 层级原文：名词短语｜国务院或者国务院各部、各委员会
            | PROPN "国务院" =>
                model cabinet : CnLaw.Objects.ObjectRef := (.object CnLaw.Semantics.Constitution.StateInstitution.powers.premierInstitution) =>
                  { explanation := "复用第六十二条的国务院机关身份。" }
            | CCONJ "或者", { explanation := "列明国务院或其部门两类选择。", value := .term interpellation.cabinet }
            | NOUN .conj  -- AI 层级原文：名词短语｜国务院各部、各委员会
              | PROPN "国务院" =>
                  model departmentOwner := interpellation.cabinet =>
                    { explanation := "各部、各委员会隶属同一国务院。" }
              | NOUN as departmentTypes  -- AI 层级原文：名词短语｜各部、各委员会
                | NOUN "各部" =>
                    use_term StateCouncilOrganization.departmentResponsibility.ministryTerm as ministry =>
                      { explanation := "国务院各部的类别。" }
                | PUNCT "、",
                  { explanation := "并列国务院的部与委员会。", value := .term interpellation.departmentTypes }
                | NOUN "各委员会" .conj =>
                    use_term StateCouncilOrganization.departmentResponsibility.commissionTerm as commission =>
                      { explanation := "国务院各委员会的类别。" }
          | PART "的", { explanation := "相对机关限定后接质询案。", value := .term interpellation.departmentOwner }
        | NOUN "质询案" =>
            model question : ObjectId := ⟨"cn.constitution.art73.question"⟩ =>
              { explanation := "区分本案、其他质询及其他事项。" }
      , { formalization := fun node =>
          model filing : (NKind × ObjectId × ObjectId × ObjectId × ObjectId) :=
            (interpellation.authorization, interpellation.submit, interpellation.question,
              interpellation.statute, interpellation.procedure) =>
          model targetEligible :=
            (fun (target : CnLaw.Objects.ObjectRef)
                (department : CnLaw.Objects.ObjectRef → CnLaw.Objects.ObjectRef → CnLaw.Objects.ObjectRef → FactStatus) =>
              if target == interpellation.cabinet then .established else
                FactStatus.any (interpellation.departmentTypes.map
                  (department target interpellation.departmentOwner))) =>
          model maySubmitAt :=
            (fun (person meeting motion : ObjectId) (capacity : CnLaw.Objects.ObjectRef × ObjectId)
                (assembly target : CnLaw.Objects.ObjectRef)
                (holdsRole : ObjectId → CnLaw.Objects.ObjectRef → ObjectId → FactStatus)
                (sitting : CnLaw.Objects.ObjectRef → ObjectId → ObjectId → ObjectId → FactStatus)
                (department : CnLaw.Objects.ObjectRef → CnLaw.Objects.ObjectRef → CnLaw.Objects.ObjectRef → FactStatus)
                (followed : ObjectId → CnLaw.Objects.ObjectRef → CnLaw.Objects.ObjectRef → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) =>
              match interpellation.routes.find? (fun (body, role, session, _) =>
                (body, role) == capacity && session == assembly) with
              | none => FactStatus.negated
              | some (_, _, body, openMeeting) =>
                FactStatus.all [holdsRole person capacity.1 capacity.2, sitting body meeting motion openMeeting,
                  targetEligible target department,
                  followed person body target motion interpellation.question interpellation.statute
                    interpellation.procedure]) => node }
    | PUNCT "。"
  | S reply source 73 "1" model rule  -- AI 层级原文：句子｜受质询的机关必须负责答复。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜受质询的机关
      | VERB .adjunction .acl condition receive  -- AI 层级原文：动词短语·修饰｜受质询的
        | VERB "受" =>
            model receive : ObjectId := ⟨"cn.constitution.art73.receive"⟩ =>
              { explanation := "机关实际是本次质询相对者。" }
        | NOUN "质询" .obj =>
            model question := interpellation.question =>
              { explanation := "回指前一句所列范围内的质询案。" }
        | PART "的" .case, { explanation := "限定义务承担的机关。" }
      | NOUN "机关" =>
          model agency : ObjectId := ⟨"cn.constitution.art73.agency"⟩ =>
            { explanation := "必须是本案的被质询机关。" }
    | VERB  -- AI 层级原文：动词短语｜必须负责答复
      | AUX "必须" .aux => model answerDuty : NKind := .duty => { explanation := "答复是受质询机关的法定义务。" }
      | VERB "负责" .compound, { explanation := "义务由该机关承担。" }
      | VERB "答复" =>
          model answer : ObjectId := ⟨"cn.constitution.art73.answer"⟩ =>
            { explanation := "本项义务与实际答复分开。" }

    | PUNCT "。"

end CnLaw.Semantics.Constitution.Interpellation

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Query.SourceQueries.PredicateCases
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«073-Interpellation»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.Interpellation
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

private def rows := article73.reviewProjection.get.sentences
private def reference := CnLawNational.N.Constitution.S001.i_157.rules
#guard rows.length == 12 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.right, .duty]
private def states : List FactStatus := [.established, .negated, .undetermined]

open CnLaw.Semantics.Constitution.CongressComposition
private def bill : ObjectId := ⟨"bill"⟩
private def otherBill : ObjectId := ⟨"other-bill"⟩
private def meeting : ObjectId := ⟨"meeting"⟩
private def proposer : ObjectId := ⟨"member"⟩
private def cabinet : CnLaw.Objects.ObjectRef := .object ⟨"cn-state-council"⟩
private def ministry : CnLaw.Objects.ObjectRef := .object ⟨"ministry"⟩
private def unrelated : CnLaw.Objects.ObjectRef := .object ⟨"not-a-department"⟩
private def department (target owner : CnLaw.Objects.ObjectRef) (kind : CnLaw.Objects.ObjectRef) :=
  FactStatus.ofBool (target == ministry && owner == cabinet && kind == (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.sc_ministry"⟩))
#guard interpellation.routes.map (fun (org, role, body, _) => ((org, role), body)) == [
  ((powerOrgans.npc, composition.deputy), powerOrgans.npc),
  ((standing.committee, ⟨"cn.constitution.art72.committeeMember"⟩), standing.committee)]
#guard interpellation.routes.all fun (org, role, body, _) =>
  let capacity := (org, role)
  states.all fun active =>
    let holding := fun who actor role => FactStatus.ofBool (who == proposer && (actor, role) == capacity)
    let sitting := fun actor actual motion operation =>
      if (actor, actual, motion, operation) == (body, meeting, bill, ⟨"cn.constitution.art61.hold"⟩)
      then active else .undetermined
    let followed := fun _ _ _ _ _ _ _ => .established
    let query := interpellation.maySubmitAt proposer meeting
    let wrong := if body == powerOrgans.npc then standing.committee else powerOrgans.npc
    query bill capacity body cabinet holding sitting department followed == active &&
    query bill capacity body ministry holding sitting department followed == active &&
    query bill capacity wrong cabinet holding sitting department followed == .negated &&
    query bill capacity body unrelated holding sitting department followed == .negated &&
    query otherBill capacity body cabinet holding sitting department followed == .undetermined
private def replyDutyAt (target respondent : ObjectRef) (motion : ObjectId)
    (department : ObjectRef → ObjectRef → ObjectRef → FactStatus)
    (addressed : ObjectRef → ObjectId → ObjectId → ObjectId → FactStatus) : FactStatus :=
  let scope := (FactStatus.ofBool (target == respondent)).and
    (interpellation.targetEligible target department)
  let facts : SourceConditionEvidence := ⟨fun condition =>
    match condition.content with
    | .predicate frame =>
      match frame.predicate, frame.membersAt? .obj with
      | some action, some [question] => addressed target motion question action
      | _, _ => .undetermined
    | _ => .undetermined⟩
  ((reply.rule.query.evaluate (RuleCase.mk scope facts)).toOption.map (·.status)).getD .undetermined

private def replyPerformanceAt (target respondent : ObjectRef) (motion : ObjectId)
    (department : ObjectRef → ObjectRef → ObjectRef → FactStatus)
    (addressed answered : ObjectRef → ObjectId → ObjectId → ObjectId → FactStatus) : FactStatus :=
  Id.run do
    let query := reply.rule.query
    let some actual := query.tree.conditionSource? `receive | return .undetermined
    let .predicate premise := actual.content | return .undetermined
    let some [question] := premise.membersAt? .obj | return .undetermined
    let [position] := query.value.effect.positions | return .undetermined
    let [frame] := position.contents | return .undetermined
    let some action := frame.predicate | return .undetermined
    return (replyDutyAt target respondent motion department addressed).and
      (answered respondent motion question action)

#guard [CnLaw.Semantics.Constitution.Edition.enacted1982,.amended1988,.amended1993,
  .amended1999,.amended2004,.amended2018].all fun edition =>
    (reply.rule.queryAt edition).any fun query => Id.run do
      let some actual := query.tree.conditionSource? `receive | return false
      let .predicate frame := actual.content | return false
      let [position] := query.value.effect.positions | return false
      let [answer] := position.contents | return false
      return actual.role == .acl && actual.governed.any (·.value == reply.agency) &&
        frame.predicate == some reply.receive && frame.membersAt? .obj == some [interpellation.question] &&
        position.modality.value == .duty && answer.predicate == some reply.answer

#guard states.all fun addressed => states.all fun answered =>
  let delivery := fun actor matter category action =>
    if (actor, matter, category, action) ==
      (ministry, bill, ⟨"cn.constitution.art73.question"⟩, ⟨"cn.constitution.art73.receive"⟩)
    then addressed else .undetermined
  let response := fun actor matter category action =>
    if (actor, matter, category, action) ==
      (ministry, bill, ⟨"cn.constitution.art73.question"⟩, ⟨"cn.constitution.art73.answer"⟩)
    then answered else .undetermined
  replyDutyAt ministry ministry bill department delivery == addressed &&
  replyDutyAt ministry cabinet bill department delivery == .negated &&
  replyDutyAt ministry ministry otherBill department delivery == .undetermined &&
  replyPerformanceAt ministry ministry bill department delivery response == addressed.and answered

CNLAW-END-TESTS -/
