import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«085-StateCouncilIdentity»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«086-StateCouncilOrganization»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«087-StateCouncilTerm»

/-!
# 国务院领导、协助与会议

总理领导，副总理及国务委员协助。常务会议的组成和总理对两类会议的职权分别登记。
-/

namespace CnLaw.Semantics.Constitution.StateCouncilMeetings
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.StateCouncilIdentity (identity)
open CnLaw.Semantics.Constitution.StateCouncilOrganization (composition councilResponsibility)

formalized_article article88
  retained_from .enacted1982
  source 88
  where
  | S leadership source "1"  -- AI 层级原文：句子｜总理领导国务院的工作。
    | NOUN "总理" =>
        model premier := councilResponsibility.head =>
          { explanation := "与国务院组成中的对应职务一致。" }
    | VERB  -- AI 层级原文：动词短语｜领导国务院的工作
      | VERB "领导" =>
          model lead : ObjectId := ⟨"cn.constitution.art88.lead"⟩ =>
            { explanation := "由总理领导国务院工作。" }
      | NOUN  -- AI 层级原文：名词短语｜国务院的工作
        | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜国务院的
          | PROPN "国务院" =>
              use_term identity.cabinetTerm as cabinet =>
                { explanation := "指第八十五条规定的国务院。" }
          | PART "的", { explanation := "工作属于国务院。", value := .term leadership.cabinet }
        | NOUN "工作" =>
            model work : ObjectId := ⟨"cn.constitution.art88.work"⟩ =>
              { explanation := "总理领导国务院的工作。" }
      , { formalization := fun node =>
          model rule : ((ClauseKey `office) × ObjectId × ObjectId × ObjectId) :=
            (leadership.premier, leadership.lead, leadership.cabinet, leadership.work) => node }
    | PUNCT "。"
  | S assistance source "1"  -- AI 层级原文：句子｜副总理、国务委员协助总理工作。
    | NOUN as assistants  -- AI 层级原文：名词短语｜副总理、国务委员
      | NOUN "副总理" =>
          model vice : (ClauseKey `office) := composition.viceSeat.1 =>
            { explanation := "与国务院组成中的对应职务一致。" }
      | PUNCT "、", { explanation := "连接同一谓语支配的职务。", value := .term assistants }
      | NOUN "国务委员" .conj =>
          model councillor : (ClauseKey `office) := composition.councillorSeat.1 =>
            { explanation := "与国务院组成中的对应职务一致。" }
    | VERB  -- AI 层级原文：动词短语｜协助总理工作
      | VERB "协助" =>
          model assist : ObjectId := ⟨"cn.constitution.art88.assist"⟩ =>
            { explanation := "所列职务协助总理。" }
      | VERB  -- AI 层级原文：动词短语｜总理工作
        | NOUN "总理" =>
            model recipient := leadership.premier =>
              { explanation := "与国务院组成中的对应职务一致。" }
        | VERB "工作" => model work := leadership.work => { explanation := "协助总理的工作。" }
      , { formalization := fun node =>
          model rule : (List (ClauseKey `office) × ObjectId × (ClauseKey `office) × ObjectId) :=
            (assistance.assistants, assistance.assist, assistance.recipient, assistance.work) =>
          model appliesTo :=
            (fun (actor recipient : (ClauseKey `office)) =>
              assistance.assistants.contains actor && recipient == assistance.recipient) => node }
    | PUNCT "。"
  | S standingMeeting source "2"  -- AI 层级原文：句子｜总理、副总理、国务委员、秘书长组成国务院常务会议。
    | NOUN as members  -- AI 层级原文：名词短语｜总理、副总理、国务委员、秘书长
      | NOUN "总理" =>
          model premier := councilResponsibility.head =>
            { explanation := "与国务院组成中的对应职务一致。" }
      | PUNCT "、", { explanation := "连接同一谓语支配的职务。", value := .term members }
      | NOUN "副总理" .conj =>
          model vice : (ClauseKey `office) := composition.viceSeat.1 =>
            { explanation := "与国务院组成中的对应职务一致。" }
      | PUNCT "、", { explanation := "连接同一谓语支配的职务。", value := .term members }
      | NOUN "国务委员" .conj =>
          model councillor : (ClauseKey `office) := composition.councillorSeat.1 =>
            { explanation := "与国务院组成中的对应职务一致。" }
      | PUNCT "、", { explanation := "连接同一谓语支配的职务。", value := .term members }
      | NOUN "秘书长" .conj =>
          model secretary : (ClauseKey `office) := composition.secretarySeat.1 =>
            { explanation := "与国务院组成中的对应职务一致。" }
    | VERB  -- AI 层级原文：动词短语｜组成国务院常务会议
      | VERB "组成" => model compose := composition.compose => { explanation := "用于本条常务会议成员范围。" }
      | NOUN  -- AI 层级原文：名词短语｜国务院常务会议
        | PROPN "国务院" => use_term identity.cabinetTerm as cabinet => { explanation := "指第八十五条规定的国务院。" }
        | NOUN "常务会议" export_term standingMeetingTerm =>
            model meeting : ObjectId := ⟨"cn.constitution.art88.standingMeeting"⟩ =>
              { explanation := "国务院常务会议类别。" }
      , { formalization := fun node =>
          model rule : (List (ClauseKey `office) × ObjectId × ObjectId × ObjectId) :=
            (standingMeeting.members, standingMeeting.compose, standingMeeting.cabinet, standingMeeting.meeting) =>
          model memberOf :=
            (fun (organ : ObjectId) (office : (ClauseKey `office)) =>
              organ == standingMeeting.cabinet && standingMeeting.members.contains office) => node }
    | PUNCT "。"
  | S proceedings source "3"  -- AI 层级原文：句子｜总理召集和主持国务院常务会议和国务院全体会议。
    | NOUN "总理" =>
        model premier := councilResponsibility.head =>
          { explanation := "与国务院组成中的对应职务一致。" }
    | VERB  -- AI 层级原文：动词短语｜召集和主持国务院常务会议和国务院全体会议
      | VERB as actions  -- AI 层级原文：动词短语｜召集和主持
        | VERB "召集" =>
            model convene : ObjectId := ⟨"cn.constitution.art88.convene"⟩ =>
              { explanation := "总理召集两类会议。" }
        | CCONJ "和", { explanation := "两种行动各自适用。", value := .term proceedings.actions }
        | VERB "主持" =>
            model chair : ObjectId := ⟨"cn.constitution.art88.chair"⟩ =>
              { explanation := "总理主持两类会议。" }
      | NOUN as meetings  -- AI 层级原文：名词短语｜国务院常务会议和国务院全体会议
        | NOUN  -- AI 层级原文：名词短语｜国务院常务会议
          | PROPN "国务院" =>
              use_term identity.cabinetTerm as standingCouncil =>
                { explanation := "指第八十五条规定的国务院。" }
          | NOUN "常务会议" =>
              use_term standingMeeting.standingMeetingTerm as standing =>
                { explanation := "指本条常务会议。" }
        | CCONJ "和", { explanation := "两类会议都是召集及主持的对象。", value := .term proceedings.meetings }
        | NOUN .conj  -- AI 层级原文：名词短语｜国务院全体会议
          | PROPN "国务院" =>
              use_term identity.cabinetTerm as plenaryCouncil =>
                { explanation := "指第八十五条规定的国务院。" }
          | NOUN "全体会议" =>
              model plenary : ObjectId := ⟨"cn.constitution.art88.plenary"⟩ =>
                { explanation := "国务院全体会议。" }
      , { formalization := fun node =>
          model rule :=
            (proceedings.premier, proceedings.actions, proceedings.meetings) =>
          model authorizes :=
            (fun (organ : ObjectId) (office : (ClauseKey `office)) (act meeting : ObjectId) =>
              match proceedings.rule with
              | (premier, actions, meetings) =>
                office == premier && actions.contains act &&
                  meetings.contains (organ, meeting)) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StateCouncilMeetings

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Query.Quantifiers
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«088-StateCouncilMeetings»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«068-StandingCommitteeLeadership»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.StateCouncilMeetings
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

private def rows := article88.reviewProjection.sentences
private def reference := CnLawNational.N.Constitution.S001.i_188.rules ++ CnLawNational.N.Constitution.S001.i_189.rules ++ CnLawNational.N.Constitution.S001.i_190.rules
#guard rows.length == 24 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.power, .duty, .definition, .power]
private def states : List FactStatus := [.established, .negated, .undetermined]

open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.StateCouncilOrganization (composition)
open CnLaw.Semantics.Constitution.StateCouncilTerm (limit)
private def council : ObjectId := ⟨"cn-state-council"⟩
#guard leadership.rule == (⟨⟨"cn.office.premier"⟩⟩, ⟨"cn.constitution.art88.lead"⟩, council, ⟨"cn.constitution.art88.work"⟩)
#guard assistance.assistants == [⟨⟨"cn.office.vicePremier"⟩⟩, ⟨⟨"cn.office.stateCouncillor"⟩⟩]
#guard assistance.appliesTo ⟨⟨"cn.office.vicePremier"⟩⟩ ⟨⟨"cn.office.premier"⟩⟩ && assistance.appliesTo ⟨⟨"cn.office.stateCouncillor"⟩⟩ ⟨⟨"cn.office.premier"⟩⟩
#guard !assistance.appliesTo ⟨⟨"cn.office.vicePremier"⟩⟩ ⟨⟨"cn.office.stateCouncillor"⟩⟩ &&
  !assistance.appliesTo ⟨⟨"cn.office.secretaryGeneral"⟩⟩ ⟨⟨"cn.office.premier"⟩⟩
#guard standingMeeting.members == [⟨⟨"cn.office.premier"⟩⟩, ⟨⟨"cn.office.vicePremier"⟩⟩, ⟨⟨"cn.office.stateCouncillor"⟩⟩, ⟨⟨"cn.office.secretaryGeneral"⟩⟩]
#guard
  let secretary : ObjectId := ⟨"cn.office.secretaryGeneral"⟩
  let basis : CnLaw.Semantics.ComparisonConditions.Basis := ⟨secretary.key,"consecutive-terms"⟩
  let facts : NumericMemberBoundCase := {
    participant := .object secretary
    caseKey := "test.term"
    sample := ⟨3,.count,basis,"test.term"⟩
    observeParticipant := fun member => if member.attachments.isEmpty then .established else .undetermined
    observeBasis := fun _ contexts => match contexts with
      | [frame] =>
        if frame.predicate == some limit.holding &&
            (frame.singleBindingAt? .advmod).any (·.value == some limit.consecutive) then some basis else none
      | _ => none }
  standingMeeting.memberOf council ⟨secretary⟩ &&
    (composition.seatScope ⟨secretary⟩).isSome &&
      (limit.limitFrame.query.evaluate facts).toOption.any Option.isNone
#guard [CnLaw.Semantics.Constitution.Edition.enacted1982,.amended1988,.amended1993,
  .amended1999,.amended2004,.amended2018].all fun edition => Id.run do
  let sources := CnLaw.Semantics.Constitution.StandingCommitteeLeadership.article68.nativeSourcesAt edition
  let [leadershipSource] := sources.filter
    (fun source => (source.tree.fieldOccurrence? ``CnLaw.Semantics.Constitution.StandingCommitteeLeadership.leadership.preside).isSome)
    | return false
  let [assistanceSource] := sources.filter
    (fun source => (source.tree.fieldOccurrence? ``CnLaw.Semantics.Constitution.StandingCommitteeLeadership.assistance.assist).isSome)
    | return false
  let some leadershipFrames := leadershipSource.predicateFrames? | return false
  let some [assistanceFrame] := assistanceSource.predicateFrames? | return false
  let some content := (assistanceFrame.clauseAt? .ccomp).bind assistanceSource.tree.predicateFrameAt? | return false
  let some recipient := content.subjectBinding?.bind (·.value) | return false
  return !leadershipFrames.isEmpty && leadershipFrames.all (fun frame => Id.run do
    let some argument := frame.argumentAt? .nsubj | return false
    let [actor] := argument.nominalStructure | return false
    return actor.headBinding.bind (·.value) == some recipient &&
      (actor.ownerAlong? [.compound]).bind SourceBinding.reference? == some standing.committee) &&
    (assistanceFrame.membersAt? .nsubj).any (·.contains
      CnLaw.Semantics.Constitution.StandingCommitteeComposition.offices.secretary)
#guard match standing.committee with
  | .object employer => !standingMeeting.memberOf employer ⟨⟨"cn.office.secretaryGeneral"⟩⟩
  | _ => false
#guard ([proceedings.convene, proceedings.chair].all fun act =>
  [proceedings.standing, proceedings.plenary].all fun meeting =>
    proceedings.authorizes council ⟨⟨"cn.office.premier"⟩⟩ act meeting &&
    !proceedings.authorizes council ⟨⟨"cn.office.secretaryGeneral"⟩⟩ act meeting &&
    !proceedings.authorizes ⟨"cn-npc-standing-committee"⟩ ⟨⟨"cn.office.premier"⟩⟩ act meeting)

CNLAW-END-TESTS -/
