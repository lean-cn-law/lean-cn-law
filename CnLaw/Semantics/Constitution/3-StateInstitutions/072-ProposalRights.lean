import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 全国人大代表和常委会组成人员的提案权

按「分别」配对两类提出者和各自的职权范围。法定程序及议案是否在该机关权限内须分别核实。
-/

namespace CnLaw.Semantics.Constitution.ProposalRights
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article72
  retained_from .enacted1982
  where
  | S proposal source 72 "1"
    -- AI 层级原文：句子｜全国人民代表大会代表和全国人民代表大会常务委员会组成人员，有权依照法律规定的程序分别提出属于全国人民代表大会和全国人民代表大会常务委员会职权范围内的议案。
    | NOUN .nsubj as capacities  -- AI 层级原文：名词短语｜全国人民代表大会代表和全国人民代表大会常务委员会组成人员
      | NOUN  -- AI 层级原文：名词短语｜全国人民代表大会代表
        , { description := "代表对应全国人民代表大会职权。", pairedWith := some `congressAuthority }
        | PROPN "全国人民代表大会" .nmod => use_term powerOrgans.npcTerm as deputyBody =>
            { explanation := "沿用第二条的全国人民代表大会。" }
        | NOUN "代表" =>
            use_term composition.deputyTerm as deputy =>
              { explanation := "沿用第五十九条的全国人大代表。" }
      | CCONJ "和", { explanation := "并列两种提出者身份。", value := .term proposal.capacities }
      | NOUN .conj  -- AI 层级原文：名词短语｜全国人民代表大会常务委员会组成人员
        , { description := "常委会组成人员对应常委会职权。", pairedWith := some `standingAuthority }
        | PROPN "全国人民代表大会常务委员会" .nmod => use_term standing.npcscTerm as memberBody =>
            { explanation := "沿用第五十七条的全国人大常委会。" }
        | NOUN "组成人员" export_term committeeMemberTerm =>
            model member : ObjectId := ⟨"cn.constitution.art72.committeeMember"⟩ =>
              { explanation := "包括常委会各组成职务，不仅指普通委员。" }
    | PUNCT "，"
    | VERB
      -- AI 层级原文：动词短语｜有权依照法律规定的程序分别提出属于全国人民代表大会和全国人民代表大会常务委员会职权范围内的议案
      | VERB "有", { explanation := "引出提出议案的权利。", value := .term proposal.authorization }
      | NOUN "权" => model authorization : NKind := .right => { explanation := "本条保障提出议案的权利。" }
      | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜依照法律规定的程序
        | ADP "依照", { explanation := "引入提出本案的程序依据。", value := .term proposal.procedure }
        | NOUN  -- AI 层级原文：名词短语｜法律规定的程序
          | VERB .adjunction  -- AI 层级原文：动词短语·修饰｜法律规定的
            | NOUN "法律" =>
                model statute : ObjectId := ⟨"cn.constitution.art72.statute"⟩ =>
                  { explanation := "这里的程序应有法律依据。" }
            | VERB "规定" =>
                model prescribe : ObjectId := ⟨"cn.constitution.art72.prescribe"⟩ =>
                  { explanation := "限制程序的来源。" }
            | PART "的", { explanation := "连接法律规定及程序。", value := .term proposal.prescribe }
          | NOUN "程序" =>
              model procedure : ObjectId := ⟨"cn.constitution.art72.procedure"⟩ =>
                { explanation := "具体案件在相应机关遵守的法定程序。" }
      | ADV "分别" .advmod, { explanation := "提出身份对应相应职权机关；并非交叉组合。" }
      | VERB "提出" =>
          model submit : ObjectId := ⟨"cn.constitution.art72.submit"⟩ =>
            { explanation := "提出的对象是属于对应职权范围的议案。" }
      | NOUN  -- AI 层级原文：名词短语｜属于全国人民代表大会和全国人民代表大会常务委员会职权范围内的议案
        | VERB .adjunction  -- AI 层级原文：动词短语·修饰｜属于全国人民代表大会和全国人民代表大会常务委员会职权范围内的
          | VERB "属于" =>
              model belongs : ObjectId := ⟨"cn.constitution.art72.belongs"⟩ =>
                { explanation := "判断本议案是否在对应机关的职权范围。" }
          | NOUN  -- AI 层级原文：名词短语｜全国人民代表大会和全国人民代表大会常务委员会职权范围
            | NOUN as authorities  -- AI 层级原文：名词短语｜全国人民代表大会和全国人民代表大会常务委员会
              | NOUN
                , { description := "与全国人大代表的身份相对应。", syntaxRef := some `congressAuthority }
                | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm as congress =>
                    { explanation := "沿用第二条的全国人民代表大会。" }
              | CCONJ "和", { explanation := "并列两个职权机关。", value := .term proposal.authorities }
              | NOUN .conj
                , { description := "与常委会组成人员身份相对应。", syntaxRef := some `standingAuthority }
                | PROPN "全国人民代表大会常务委员会" => use_term standing.npcscTerm as standingCommittee =>
                    { explanation := "沿用第五十七条的全国人大常委会。" }
            | NOUN "职权" =>
                model authority : ObjectId := ⟨"cn.constitution.art72.authority"⟩ =>
                  { explanation := "用机关的职权检验议案范围。" }
            | NOUN "范围" =>
                model scope : ObjectId := ⟨"cn.constitution.art72.scope"⟩ =>
                  { explanation := "本案必须落在对应机关职权内。" }
          | PART "内", { explanation := "属于职权范围的内部。", value := .term proposal.scope }
          | PART "的", { explanation := "前面整支限定议案。", value := .term proposal.belongs }
        | NOUN "议案" => model bill := billWork.bill => { explanation := "与第七十条同为议案。" }

    | PUNCT "。"

end CnLaw.Semantics.Constitution.ProposalRights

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
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLawNational.N.Constitution.S001.Part002

namespace DelegationTest72
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.Tests
open InstitutionEvidence ProposalRights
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
  ProposalRights.article72]
private def registry := (History.registryFor inputs).toOption
private def npc : ObjectRef := .object ⟨"cn-npc"⟩
private def committee : ObjectRef := .object ⟨"cn-npcsc"⟩
private def rows := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article72] article72).getD []
private def reference := CnLawNational.N.Constitution.S001.i_156.rules
#guard rows.length == 6 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.right]
private def states : List FactStatus := [.established, .negated, .undetermined]


private def mandates (e : Edition) : Option (List ((ObjectRef × ObjectId) × ObjectRef)) := do
  let s ← ((← registry).atEdition (article72.key `proposal) e).toOption
  let classList ← loc s `proposal.capacities
  let organs ← loc s `proposal.authorities
  let pairs ← (organs.pairedMembers classList).toOption
  guard ((← loc s `proposal.authorization).modality == some .right &&
    classList.id == (← (← loc s `proposal).role .nsubj).id)
  pairs.mapM fun (recipient,holder) => do
    let actor ← refAt (← holder.role .nmod)
    let body ← refAt recipient
    guard (actor == body)
    return ((actor,← idAt holder),body)

#guard History.supportedEditions.all fun e => mandates e == some [
  ((npc, (⟨"cn.constitution.art59.deputy"⟩ : ObjectId)), npc),
  ((committee, ⟨"cn.constitution.art72.committeeMember"⟩), committee)]
private def member : ObjectId := ⟨"member"⟩
private def bill : ObjectId := ⟨"bill"⟩
private def otherBill : ObjectId := ⟨"other-bill"⟩
#guard History.supportedEditions.all fun e => (show Option Bool from do
  let s ← ((← registry).atEdition (article72.key `proposal) e).toOption
  let routes ← mandates e
  let subject ← idAt (← loc s `proposal.bill)
  let authority ← idAt (← loc s `proposal.authority)
  let scope ← idAt (← loc s `proposal.scope)
  let submit ← idAt (← loc s `proposal.submit)
  let law ← idAt (← loc s `proposal.statute)
  let process ← idAt (← loc s `proposal.procedure)
  guard (subject == ⟨"cn.constitution.art70.bill"⟩ &&
    idAt (← loc s `proposal.prescribe) == some ⟨"cn.constitution.art72.prescribe"⟩ &&
    idAt (← loc s `proposal.belongs) == some ⟨"cn.constitution.art72.belongs"⟩)
  return routes.all fun (capacity, body) =>
    states.all fun competent => states.all fun followed =>
      let test (person motion : ObjectId) (recipient : ObjectRef) :=
        let holds := FactStatus.ofBool (routes.contains (capacity,recipient))
        let within := if (recipient,motion,subject,authority,scope) ==
            (body,bill,⟨"cn.constitution.art70.bill"⟩,⟨"cn.constitution.art72.authority"⟩,⟨"cn.constitution.art72.scope"⟩)
          then competent else .undetermined
        let procedure := if (person,recipient,motion,submit,law,process) ==
            (member,body,bill,⟨"cn.constitution.art72.submit"⟩,⟨"cn.constitution.art72.statute"⟩,⟨"cn.constitution.art72.procedure"⟩)
          then followed else .undetermined
        FactStatus.all [holds,.ofBool (person == member),within,procedure]
      let other := if body == npc then committee else npc
      test member bill body == competent.and followed && test member otherBill body == .undetermined &&
        test member bill other == .negated && test otherBill bill body == .negated) == some true

end DelegationTest72
CNLAW-END-TESTS -/
