import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 质询权与受质询机关的答复义务

代表和常委会组成人员各有对应会期。核验提出权、实际质询的相对机关和该机关的答复义务，分别使用对应证据。
-/

namespace CnLaw.Semantics.Constitution.Interpellation
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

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
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«031-SpecialAdministrativeRegions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«059-CongressComposition»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«061-CongressSessions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«070-SpecialCommittees»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«072-ProposalRights»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«073-Interpellation»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«086-StateCouncilOrganization»
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLawNational.N.Constitution.S001.Part002

namespace DelegationTest73
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.Tests
open InstitutionEvidence Interpellation
private def inputs := [
  GeneralPrinciple.article1,
  GeneralPrinciple.article2,
  EthnicRelations.article4,
  RuleOfLaw.article5,
  GeneralPrinciple.article30,
  GeneralPrinciple.article31,
  CongressStatus.article57,
  CongressComposition.article59,
  CongressSessions.article61,
  StateInstitution.article62,
  SpecialCommittees.article70,
  ProposalRights.article72,
  Interpellation.article73,
  StateCouncilOrganization.article86]
private def registry := (History.registryFor inputs).toOption
private def npc : ObjectRef := .object ⟨"cn-npc"⟩
private def committee : ObjectRef := .object ⟨"cn-npcsc"⟩
private def rows := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article73] article73).getD []
private def reference := CnLawNational.N.Constitution.S001.i_157.rules
#guard rows.length == 12 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.right, .duty]
private def states : List FactStatus := [.established, .negated, .undetermined]

private def bill : ObjectId := ⟨"bill"⟩
private def otherBill : ObjectId := ⟨"other-bill"⟩
private def meeting : ObjectId := ⟨"meeting"⟩
private def proposer : ObjectId := ⟨"member"⟩
private def cabinet : CnLaw.Objects.ObjectRef := .object ⟨"cn-state-council"⟩
private def ministry : CnLaw.Objects.ObjectRef := .object ⟨"ministry"⟩
private def unrelated : CnLaw.Objects.ObjectRef := .object ⟨"not-a-department"⟩
private def department (target owner : CnLaw.Objects.ObjectRef) (kind : CnLaw.Objects.ObjectRef) :=
  FactStatus.ofBool (target == ministry && owner == cabinet && kind == (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.sc_ministry"⟩))

private def sittings (e : Edition) : Option (List (ObjectRef × ObjectId × ObjectRef × ObjectId)) := do
  let s ← ((← registry).atEdition (article73.key `interpellation) e).toOption
  let group ← (← loc s `interpellation.routes).coordination
  group.members.mapM fun part => do
    let [capacity,adp] ← part.children | none
    let [organ,seat] ← capacity.children | none
    let [_,period] ← adp.children | none
    let [scope,_] ← period.children | none
    let [assembly,action] ← scope.children | none
    guard (adp.node.row.grammar.adjunction && scope.node.row.grammar.adjunction)
    return (← refAt organ, ← idAt seat, ← refAt assembly, ← idAt action)

private def addressees (e : Edition) : Option (ObjectRef × ObjectRef × List ObjectRef) := do
  let s ← ((← registry).atEdition (article73.key `interpellation) e).toOption
  let owner ← refAt (← loc s `interpellation.departmentOwner)
  let direct ← refAt (← loc s `interpellation.cabinet)
  let departments ← (← (← loc s `interpellation.departmentTypes).coordination).members.mapM refAt
  guard (direct == owner && departments.length == 2 && departments.eraseDups.length == 2)
  return (direct,owner,departments)

private def eligible (scope : ObjectRef × ObjectRef × List ObjectRef) (target : ObjectRef) :=
  if target == scope.1 then FactStatus.established
  else FactStatus.any (scope.2.2.map (department target scope.2.1))

#guard History.supportedEditions.all fun e => (sittings e).any fun routes =>
  routes.map (fun (org,role,body,_) => ((org,role),body)) == [
  ((npc, (⟨"cn.constitution.art59.deputy"⟩ : ObjectId)), npc),
  ((committee, ⟨"cn.constitution.art72.committeeMember"⟩), committee)]
#guard History.supportedEditions.all fun e => (show Option Bool from do
  let s ← ((← registry).atEdition (article73.key `interpellation) e).toOption
  let routes ← sittings e
  let scope ← addressees e
  let subject ← idAt (← loc s `interpellation.question)
  let law ← idAt (← loc s `interpellation.statute)
  let process ← idAt (← loc s `interpellation.procedure)
  guard ((← loc s `interpellation.authorization).modality == some .right &&
    idAt (← loc s `interpellation.submit) == some ⟨"cn.constitution.art73.submit"⟩)
  return routes.all fun (org,role,body,action) => states.all fun active =>
    let query (who motion : ObjectId) (assembly target : ObjectRef) :=
      let holds := FactStatus.ofBool (who == proposer && org == assembly && body == assembly &&
        routes.contains (org,role,assembly,action))
      let session := if (assembly,meeting,motion,action) == (body,meeting,bill,⟨"cn.constitution.art61.hold"⟩)
        then active else .undetermined
      let procedure := FactStatus.ofBool (subject == ⟨"cn.constitution.art73.question"⟩ &&
        law == ⟨"cn.constitution.art72.statute"⟩ && process == ⟨"cn.constitution.art72.procedure"⟩)
      FactStatus.all [holds,session,eligible scope target,procedure]
    let wrong := if body == npc then committee else npc
    query proposer bill body cabinet == active && query proposer bill body ministry == active &&
      query proposer bill wrong cabinet == .negated && query proposer bill body unrelated == .negated &&
      query proposer otherBill body cabinet == .undetermined) == some true

private def responseFacts (e : Edition) : Option (CompiledCondition Facts × ObjectId × ObjectId × ObjectId) := do
  let s ← ((← registry).atEdition (article73.key `reply) e).toOption
  let root ← (query s `reply).toOption
  let plan ← (interpret root).toOption
  let agency ← root.cursor.role .nsubj
  let premise ← agency.role .acl
  let receipt ← loc s `reply.receive
  let answer ← loc s `reply.answer
  guard (plan.inputs == [`reply.receive] && idAt agency == some ⟨"cn.constitution.art73.agency"⟩ &&
    receipt.id >= premise.node.start && receipt.id < premise.id &&
    (← (← answer.parent?).role .aux).modality == some .duty)
  return (plan, ← idAt receipt, ← idAt (← premise.role .obj), ← idAt answer)

#guard History.supportedEditions.all fun e => (responseFacts e).any fun (_,action,question,answer) =>
  action == ⟨"cn.constitution.art73.receive"⟩ && question == ⟨"cn.constitution.art73.question"⟩ &&
    answer == ⟨"cn.constitution.art73.answer"⟩

#guard History.supportedEditions.all fun e => (show Option Bool from do
  let (plan,action,thing,answer) ← responseFacts e
  let scope ← addressees e
  return states.all fun addressed => states.all fun answered =>
    let delivery := fun actor matter category action =>
      if (actor, matter, category, action) ==
        (ministry, bill, ⟨"cn.constitution.art73.question"⟩, ⟨"cn.constitution.art73.receive"⟩)
      then addressed else .undetermined
    let response := fun actor matter category action =>
      if (actor, matter, category, action) ==
        (ministry, bill, ⟨"cn.constitution.art73.question"⟩, ⟨"cn.constitution.art73.answer"⟩)
      then answered else .undetermined
    let duty (target respondent : ObjectRef) (matter : ObjectId) :=
      FactStatus.all [.ofBool (target == respondent), eligible scope target,
        plan.evaluate (fun _ => delivery target matter thing action)]
    let due := duty ministry ministry bill
    due == addressed && duty ministry cabinet bill == .negated &&
      duty ministry ministry otherBill == .undetermined &&
      due.and (response ministry bill thing answer) == addressed.and answered) == some true

end DelegationTest73
CNLAW-END-TESTS -/
