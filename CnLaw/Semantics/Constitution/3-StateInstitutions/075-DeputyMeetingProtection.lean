import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 全国人大会议上的代表发言与表决保障

保护依赖代表身份、本次大会会议和该行为与会议的实际关联。一般发表及会外言行留待其他法源判断。
-/

namespace CnLaw.Semantics.Constitution.DeputyMeetingProtection
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article75
  retained_from .enacted1982
  where
  | S proceedings source 75 "1"
    -- AI 层级原文：句子｜全国人民代表大会代表在全国人民代表大会各种会议上的发言和表决，不受法律追究。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜全国人民代表大会代表在全国人民代表大会各种会议上的发言和表决
      | NOUN .adjunction .nmod  -- AI 层级原文：名词短语｜全国人民代表大会代表
        , { description := "代表身份共同限定两类会议行为。", adjunctDistribution := .distributive }
        | PROPN "全国人民代表大会" .nmod => use_term powerOrgans.npcTerm as holderCongress =>
            { explanation := "沿用第二条的全国人民代表大会。" }
        | NOUN "代表" =>
            use_term composition.deputyTerm as holderDeputy =>
              { explanation := "沿用第五十九条的全国人大代表。" }
      | NOUN  -- AI 层级原文：名词短语｜在全国人民代表大会各种会议上的发言和表决
        | ADP .adjunction .nmod  -- AI 层级原文：介词短语·修饰｜在全国人民代表大会各种会议上的
          , { description := "同一会议范围共同限定两类行为。", adjunctDistribution := .distributive }
          | ADP "在", { explanation := "限定后面两类受保障行为的地点和场合。" }
          | NOUN .obl  -- AI 层级原文：名词短语｜全国人民代表大会各种会议
            | PROPN "全国人民代表大会" .nmod => use_term powerOrgans.npcTerm as meetingBody =>
                { explanation := "沿用第二条的全国人民代表大会。" }
            | DET "各种" .det =>
                model allMeetings : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                  { explanation := "覆盖全国人大的各类会议。" }
            | NOUN "会议" => use_term annual.meetingTerm as meeting => { explanation := "对应本案发生的全国人大会议。" }
          | ADP "上" .case, { explanation := "行为须发生在对应会议上。" }
          | PART "的" .case, { explanation := "修饰发言和表决。" }
        | NOUN  -- AI 层级原文：名词性行为短语｜发言和表决
          | NOUN "发言" =>
              model speak : ObjectId := ⟨"cn.constitution.art75.speak"⟩ =>
                { explanation := "会议发言属于列明保障行为。" }
          | CCONJ "和", { explanation := "并列发言和表决。" }
          | NOUN "表决" .conj =>
              model vote : ObjectId := ⟨"cn.constitution.art75.vote"⟩ =>
                { explanation := "会议表决属于列明保障行为。" }
    | PUNCT "，"
    | VERB model exemptionKind : NKind := .exemption  -- AI 层级原文：动词短语｜不受法律追究
      | ADV "不" .advmod, { explanation := "本条效果是免于法律追究。" }
      | VERB "受", { explanation := "法律追究由该项保障排除。" }
      | NOUN .obj  -- AI 层级原文：动词短语｜法律追究
        | NOUN "法律" .nmod =>
            use_term constitutionalSupremacy.nationalLawTerm as legalBasis =>
              { explanation := "沿用第五条的法律类别。" }
        | VERB "追究" =>
            model pursue : ObjectId := ⟨"cn.constitution.art75.pursue"⟩ =>
              { explanation := "指向对本次会议行为的法律追究。" }

    | PUNCT "。"

end CnLaw.Semantics.Constitution.DeputyMeetingProtection

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«059-CongressComposition»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«061-CongressSessions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«075-DeputyMeetingProtection»
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLawNational.N.Constitution.S001.Part002

namespace VerifiedScope75
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.Tests
open InstitutionEvidence DeputyMeetingProtection
private def inputs := [
  GeneralPrinciple.article1,
  GeneralPrinciple.article2,
  RuleOfLaw.article5,
  CongressComposition.article59,
  CongressSessions.article61,
  DeputyMeetingProtection.article75]
private def registry := (History.registryFor inputs).toOption
private def npc : ObjectRef := .object ⟨"cn-npc"⟩
private def rows := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article75] article75).getD []
private def reference := CnLawNational.N.Constitution.S001.i_159.rules
#guard rows.length == 6 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.exemption]
private def states : List FactStatus := [.established, .negated, .undetermined]

private def person : ObjectId := ⟨"person"⟩
private def meeting : ObjectId := ⟨"meeting"⟩
private def event : ObjectId := ⟨"event"⟩
private def conduct := [(⟨"cn.constitution.art75.speak"⟩ : ObjectId), (⟨"cn.constitution.art75.vote"⟩ : ObjectId)]

private def meetingGeometry? (edition : CnLaw.Semantics.Constitution.Edition) (action : ObjectId) :
    Option (ObjectRef × ObjectId × ObjectRef × ObjectId) := do

  let db ← registry
  let s ← (db.atEdition (article75.key `proceedings) edition).toOption
  let top ← loc s `proceedings
  let g ← (← top.role .nsubj).projectedGroup
  let [member] := g.members.filter (fun m => idAt m == some action) | none
  let [role,venue] ← g.modifiersFor member | none
  guard ([role,venue].all (fun c => c.node.row.grammar.dependency == some .nmod))
  let holder ← role.role .nmod
  let atMeeting ← venue.role .obl
  let body ← atMeeting.role .nmod
  let scope ← atMeeting.role .det
  guard ((← scope.binding).meaning == some (.quantifier .universal))
  let modal ← loc s `proceedings.exemptionKind
  let target ← modal.role .obj
  guard ((← target.role .nmod).id == (← loc s `proceedings.legalBasis).id &&
    (← target.nominalHead.toOption).id == (← loc s `proceedings.pursue).id &&
    (← role.nominalHead.toOption).id == (← loc s `proceedings.holderDeputy).id &&
    (← atMeeting.nominalHead.toOption).id == (← loc s `proceedings.meeting).id &&
    (g.modifiersFor target).isNone)
  guard ((← modal.binding).meaning == some (.modality .exemption))
  return (← refAt holder,← idAt role,← refAt body,← idAt atMeeting)

#guard [CnLaw.Semantics.Constitution.Edition.enacted1982,.amended1988,.amended1993,
  .amended1999,.amended2004,.amended2018].all fun edition =>
    conduct.all (fun action => meetingGeometry? edition action ==
      some (npc,(⟨"cn.constitution.art59.deputy"⟩ : ObjectId),npc,(⟨"cn.constitution.art61.meeting"⟩ : ObjectId))) &&
    (meetingGeometry? edition ⟨"unlisted-action"⟩).isNone

private def protectionAt (holder meeting event action : ObjectId)
    (holds : ObjectId → ObjectRef → ObjectId → FactStatus)
    (meetingOf : ObjectId → ObjectRef → ObjectId → FactStatus)
    (during : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) : FactStatus :=
  match meetingGeometry? .amended2018 action with
  | some (congress,role,meetingBody,kind) =>
      FactStatus.all [holds holder congress role, meetingOf meeting meetingBody kind,
        during holder meeting event action]
  | none => .negated

#guard conduct.all fun action =>
  states.all fun atMeeting =>
    let holds := fun who body _ => FactStatus.ofBool (who == person && body == npc)
    let meetingOf := fun session body _ => FactStatus.ofBool (session == meeting && body == npc)
    let during := fun who session act kind =>
      if (who, session, act, kind) == (person, meeting, event, action) then atMeeting else .undetermined
    protectionAt person meeting event action holds meetingOf during == atMeeting &&
    protectionAt person ⟨"outside"⟩ event action holds meetingOf during == .negated &&
    protectionAt person meeting ⟨"other-event"⟩ action holds meetingOf during == .undetermined

end VerifiedScope75
CNLAW-END-TESTS -/
