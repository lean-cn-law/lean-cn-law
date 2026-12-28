import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«059-CongressComposition»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«061-CongressSessions»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»

/-!
# 全国人大会议上的代表发言与表决保障

保护依赖代表身份、本次大会会议和该行为与会议的实际关联。一般发表及会外言行留待其他法源判断。
-/

namespace CnLaw.Semantics.Constitution.DeputyMeetingProtection
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution.CongressComposition
open CnLaw.Semantics.Constitution.CongressSessions (annual)
open CnLaw.Semantics.Constitution.RuleOfLaw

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
import CnLaw.Kernel.Syntax.Query.SourceQueries.GroupedNominalCases
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«075-DeputyMeetingProtection»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.DeputyMeetingProtection
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

private def rows := article75.reviewProjection.get.sentences
private def reference := CnLawNational.N.Constitution.S001.i_159.rules
#guard rows.length == 6 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.exemption]
private def states : List FactStatus := [.established, .negated, .undetermined]

private def person : ObjectId := ⟨"person"⟩
private def meeting : ObjectId := ⟨"meeting"⟩
private def event : ObjectId := ⟨"event"⟩
private def conduct := [proceedings.speak, proceedings.vote]

private def meetingGeometry? (edition : CnLaw.Semantics.Constitution.Edition) (action : ObjectId) :
    Option (ObjectRef × ObjectId × ObjectRef × ObjectId) := do
  let [source] := article75.nativeSourcesAt edition | none
  let some [frame] := source.predicateFrames? | none
  guard ((frame.scopedModalities.map (·.value)).eraseDups == [.exemption])
  let subject ← frame.argumentAt? .nsubj
  let [member] := subject.nominalStructure.filter (fun part =>
    part.headBinding.any (fun binding => binding.value == some action)) | none
  let head ← member.headBinding
  let modifiers ← (member.ownersAtChecked head .nmod).toOption
  let [holder] := modifiers.filter (·.value == some proceedings.holderDeputy) | none
  let [meeting] := modifiers.filter (·.value == some proceedings.meeting) | none
  let holderId ← holder.value
  let meetingId ← meeting.value
  let congress ← (member.ownerAlongFromChecked holder [.nmod]).toOption.join.bind SourceBinding.reference?
  let meetingBody ← (member.ownerAlongFromChecked meeting [.nmod]).toOption.join.bind SourceBinding.reference?
  let scopes ← (member.ownersAtChecked meeting .det).toOption
  let [scope] := scopes | none
  guard (scope.meaning == some (.quantifier .universal))
  let object ← frame.argumentAt? .obj
  let [pursuit] := object.nominalStructure | none
  guard (pursuit.headBinding.any (fun binding => binding.value == some proceedings.pursue))
  guard ((pursuit.ownerAlong? [.nmod]).bind (·.value) == some proceedings.legalBasis)
  return (congress,holderId,meetingBody,meetingId)

#guard [CnLaw.Semantics.Constitution.Edition.enacted1982,.amended1988,.amended1993,
  .amended1999,.amended2004,.amended2018].all fun edition =>
    conduct.all (fun action => meetingGeometry? edition action ==
      some (powerOrgans.npc,proceedings.holderDeputy,powerOrgans.npc,proceedings.meeting)) &&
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
    let holds := fun who body _ => FactStatus.ofBool (who == person && body == powerOrgans.npc)
    let meetingOf := fun session body _ => FactStatus.ofBool (session == meeting && body == powerOrgans.npc)
    let during := fun who session act kind =>
      if (who, session, act, kind) == (person, meeting, event, action) then atMeeting else .undetermined
    protectionAt person meeting event action holds meetingOf during == atMeeting &&
    protectionAt person ⟨"outside"⟩ event action holds meetingOf during == .negated &&
    protectionAt person meeting ⟨"other-event"⟩ action holds meetingOf during == .undetermined

CNLAW-END-TESTS -/
