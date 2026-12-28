import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«065-StandingCommitteeComposition»

/-!
# 全国人大常委会委员长与委员长会议

主持常委会工作和召集常委会会议由委员长负责。副委员长和秘书长是协助者。
委员长会议另有组成与事项范围。职务、事项资格与某次行为的证据分别核验。
-/

namespace CnLaw.Semantics.Constitution.StandingCommitteeLeadership
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution.StandingCommitteeComposition (offices)

formalized_article article68
  retained_from .enacted1982
  where
  | S leadership source 68 "1"
    -- AI 层级原文：句子｜全国人民代表大会常务委员会委员长主持全国人民代表大会常务委员会的工作，召集全国人民代表大会常务委员会会议。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜全国人民代表大会常务委员会委员长
      | PROPN "全国人民代表大会常务委员会" .compound => use_term standing.npcscTerm as employer =>
          { explanation := "沿用第五十七条的全国人大常委会。" }
      | NOUN "委员长" => use_term offices.chairTerm as chair => { explanation := "沿用第六十五条的常委会职务。" }
    | VERB model powerKind : NKind := .power
      -- AI 层级原文：动词短语｜主持全国人民代表大会常务委员会的工作，召集全国人民代表大会常务委员会会议
      | VERB  -- AI 层级原文：动词短语｜主持全国人民代表大会常务委员会的工作
        | VERB "主持" =>
            model preside : ObjectId := ⟨"cn.constitution.art68.preside"⟩ =>
              { explanation := "职务行为的对象是常委会工作。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜全国人民代表大会常务委员会的工作
          | PROPN .adjunction .nmod  -- AI 层级原文：专名短语·修饰｜全国人民代表大会常务委员会的
            | PROPN "全国人民代表大会常务委员会" => use_term standing.npcscTerm as workOwner =>
                { explanation := "沿用第五十七条的全国人大常委会。" }
            | PART "的" .case, { explanation := "把工作归于全国人大常委会。" }
          | NOUN "工作" =>
              model work : ObjectId := ⟨"cn.constitution.art68.committeeWork"⟩ =>
                { explanation := "主持的对象是常委会工作。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜召集全国人民代表大会常务委员会会议
        | VERB "召集" =>
            model convene : ObjectId := ⟨"cn.constitution.art68.convene"⟩ =>
              { explanation := "与主持并列，共用委员长主语。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜全国人民代表大会常务委员会会议
          | PROPN "全国人民代表大会常务委员会" .compound => use_term standing.npcscTerm as meetingOwner =>
              { explanation := "沿用第五十七条的全国人大常委会。" }
          | NOUN "会议" =>
              model meeting : ObjectId := ⟨"cn.constitution.art68.committeeMeeting"⟩ =>
                { explanation := "召集的对象是常委会会议。" }

    | PUNCT "。"
  | S assistance source 68 "1"  -- AI 层级原文：句子｜副委员长、秘书长协助委员长工作。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜副委员长、秘书长
      | NOUN "副委员长" => use_term offices.viceChairTerm as vice => { explanation := "沿用第六十五条的常委会职务。" }
      | PUNCT "、", { explanation := "两类协助职务的并列分隔。" }
      | NOUN "秘书长" .conj =>
          use_term offices.secretaryTerm as secretary =>
            { explanation := "沿用第六十五条的常委会职务。" }
    | VERB model dutyKind : NKind := .duty  -- AI 层级原文：动词短语｜协助委员长工作
      | VERB "协助" =>
          model assist : ObjectId := ⟨"cn.constitution.art68.assist"⟩ =>
            { explanation := "协助委员长履职，区别于主持或者召集。" }
      | S .ccomp  -- AI 层级原文：动词短语｜委员长工作
        | NOUN "委员长" .nsubj => use_term offices.chairTerm as recipient => { explanation := "沿用第六十五条的常委会职务。" }
        | VERB "工作" => model work := leadership.work => { explanation := "限定协助委员长工作的内容。" }
    | PUNCT "。"
  | S chairsMeeting source 68 "2"
    -- AI 层级原文：句子｜委员长、副委员长、秘书长组成委员长会议，处理全国人民代表大会常务委员会的重要日常工作。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜委员长、副委员长、秘书长
      | NOUN "委员长" => use_term offices.chairTerm as chair => { explanation := "沿用第六十五条的常委会职务。" }
      | PUNCT "、", { explanation := "组成职务的并列分隔。" }
      | NOUN "副委员长" .conj =>
          use_term offices.viceChairTerm as vice =>
            { explanation := "沿用第六十五条的常委会职务。" }
      | PUNCT "、", { explanation := "组成职务的并列分隔。" }
      | NOUN "秘书长" .conj =>
          use_term offices.secretaryTerm as secretary =>
            { explanation := "沿用第六十五条的常委会职务。" }
    | VERB  -- AI 层级原文：动词短语｜组成委员长会议，处理全国人民代表大会常务委员会的重要日常工作
      | VERB  -- AI 层级原文：动词短语｜组成委员长会议
        | VERB "组成" =>
            model compose : ObjectId := ⟨"cn.constitution.art68.compose"⟩ =>
              { explanation := "把所列职务编入委员长会议。" }
        | NOUN "委员长会议" .obj export_term chairsMeetingTerm =>
            model body : CnLaw.Objects.ObjectRef := (.category ⟨"cn.classification.npcsc-body"⟩ ⟨"prc.npcsc.chair_meeting"⟩) =>
              { explanation := "表示委员长会议这一组织类别。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜处理全国人民代表大会常务委员会的重要日常工作
        | VERB "处理" =>
            model handle : ObjectId := ⟨"cn.constitution.art68.handle"⟩ =>
              { explanation := "后分句以所组成的委员长会议为处理事务的机关。" }
        | NOUN  -- AI 层级原文：名词短语｜全国人民代表大会常务委员会的重要日常工作
          | PROPN .adjunction  -- AI 层级原文：专名短语·修饰｜全国人民代表大会常务委员会的
            | PROPN "全国人民代表大会常务委员会" => use_term standing.npcscTerm as workOwner =>
                { explanation := "沿用第五十七条的全国人大常委会。" }
            | PART "的", { explanation := "将事务限定为常委会工作。", value := .term chairsMeeting.workOwner }
          | NOUN  -- AI 层级原文：名词短语｜重要日常工作
            | ADJ "重要" .amod =>
                model importance : ObjectId := ⟨"cn.constitution.art68.important"⟩ =>
                  { explanation := "重要性须针对同一事务判断。" }
            | ADJ "日常" .amod =>
                model routine : ObjectId := ⟨"cn.constitution.art68.routine"⟩ =>
                  { explanation := "须属于日常工作。" }
            | NOUN "工作" => model work := leadership.work => { explanation := "与第一款常委会工作的对象一致。" }
      , { formalization := fun node =>
          model jurisdiction : (CnLaw.Objects.ObjectRef × ObjectId × CnLaw.Objects.ObjectRef × ObjectId × ObjectId × ObjectId) :=
            (chairsMeeting.body, chairsMeeting.handle, chairsMeeting.workOwner, chairsMeeting.work,
              chairsMeeting.importance, chairsMeeting.routine) =>
          model matterAt :=
            (fun (forum : CnLaw.Objects.ObjectRef) (owner : CnLaw.Objects.ObjectRef) (matter : ObjectId)
                (classified : CnLaw.Objects.ObjectRef → ObjectId → ObjectId → ObjectId → FactStatus) =>
              let (forumKind, _, workOwner, work, importance, routine) := jurisdiction
              (FactStatus.ofBool (forum == forumKind && owner == workOwner)).and
                ((classified owner matter work importance).and (classified owner matter work routine))) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StandingCommitteeLeadership

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Query.SourceQueries.GroupedNominalCases
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«068-StandingCommitteeLeadership»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.StandingCommitteeLeadership
open CnLaw.Semantics.Constitution.StandingCommitteeComposition (offices)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

private def rows := article68.reviewProjection.get.sentences
private def reference := CnLawNational.N.Constitution.S001.i_149.rules ++ CnLawNational.N.Constitution.S001.i_150.rules
#guard rows.length == 18 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard (rows.map (·.source.quotation)).eraseDups == reference.map (·.quote)
#guard reference.map (·.kind) == [.power, .duty, .procedure]
private def mandates68 (edition : CnLaw.Semantics.Constitution.Edition) :
    Option (List ((ObjectRef × ObjectId) × ObjectId × ObjectRef × ObjectId)) := do
  let [source] := (article68.nativeSourcesAt edition).filter
    (fun source => (source.tree.fieldOccurrence? ``leadership.preside).isSome) | none
  let frames ← source.predicateFrames?
  frames.mapM fun frame => do
    guard ((frame.scopedModalities.map (·.value)).eraseDups == [.power])
    let actorArg ← frame.argumentAt? .nsubj
    let [actor] := actorArg.nominalStructure | none
    let chair ← actor.headBinding.bind (·.value)
    let employer ← (actor.ownerAlong? [.compound]).bind SourceBinding.reference?
    let action ← frame.predicate
    let objectArg ← frame.argumentAt? .obj
    let [object] := objectArg.nominalStructure | none
    let target ← object.headBinding.bind (·.value)
    let owner ← ((object.ownerAlong? [.nmod]).orElse (fun _ =>
      object.ownerAlong? [.compound])).bind SourceBinding.reference?
    return ((employer,chair),action,owner,target)

#guard [CnLaw.Semantics.Constitution.Edition.enacted1982,.amended1988,.amended1993,
  .amended1999,.amended2004,.amended2018].all fun edition =>
  mandates68 edition == some [
    ((standing.committee,offices.chair),leadership.preside,standing.committee,leadership.work),
    ((standing.committee,offices.chair),leadership.convene,standing.committee,leadership.meeting)]

private def actionAt68 (actor : ObjectRef × ObjectId) (event action : ObjectId)
    (owner : ObjectRef) (target : ObjectId)
    (observed : (ObjectRef × ObjectId) → ObjectId → ObjectId → ObjectRef → ObjectId → FactStatus) :
    FactStatus :=
  match mandates68 .amended2018 with
  | some rows => (FactStatus.ofBool (rows.contains (actor,action,owner,target))).and
      (observed actor event action owner target)
  | none => .undetermined

private def assistanceGeometry68 (edition : CnLaw.Semantics.Constitution.Edition) :
    Option (ObjectRef × List ObjectId × ObjectId × ObjectId × ObjectId) := do
  let [source] := (article68.nativeSourcesAt edition).filter
    (fun source => (source.tree.fieldOccurrence? ``assistance.assist).isSome) | none
  let [frame] ← source.predicateFrames? | none
  guard ((frame.scopedModalities.map (·.value)).eraseDups == [.duty])
  let helpers ← frame.membersAt? .nsubj
  let action ← frame.predicate
  let content ← (frame.clauseAt? .ccomp).bind source.tree.predicateFrameAt?
  let recipient ← content.subjectBinding?.bind (·.value)
  let work ← content.predicate
  -- The same paragraph establishes the chair's employer; the assistance
  -- clause itself names the recipient, not a separate employer argument.
  let [(owner, chair), (owner', chair')] := (← mandates68 edition).map
    (fun row => (row.1.1, row.1.2)) | none
  guard (owner == owner' && chair == recipient && chair' == recipient)
  return (owner, helpers, action, recipient, work)

#guard [CnLaw.Semantics.Constitution.Edition.enacted1982,.amended1988,.amended1993,
  .amended1999,.amended2004,.amended2018].all fun edition =>
  assistanceGeometry68 edition == some
    (standing.committee, [offices.viceChair, offices.secretary], assistance.assist,
      offices.chair, leadership.work)

private def assistanceAt68 (body : ObjectRef) (helper recipient event : ObjectId)
    (observed : ObjectRef → ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) :
    FactStatus :=
  match assistanceGeometry68 .amended2018 with
  | some (owner, helpers, action, target, work) =>
    (FactStatus.ofBool (body == owner && helpers.contains helper && recipient == target)).and
      (observed body helper recipient event action work)
  | none => .undetermined
#guard [CnLaw.Semantics.Constitution.Edition.enacted1982,.amended1988,.amended1993,
  .amended1999,.amended2004,.amended2018].all fun edition => Id.run do
  let [source] := (article68.nativeSourcesAt edition).filter
    (·.reading.source.provision.paragraph == "2") | return false
  let some frame := source.nativeFrameFor? ``chairsMeeting.compose | return false
  return frame.predicate == some chairsMeeting.compose &&
    frame.membersAt? .nsubj == some [offices.chair,offices.viceChair,offices.secretary] &&
    (frame.singleBindingAt? .obj).bind SourceBinding.reference? == some chairsMeeting.body
-- The subsequent handling is legally attributed to the meeting itself,
-- not inferred as individual authority from the preceding grammatical subject.

private def firstEvent : ObjectId := ⟨"first"⟩
private def secondEvent : ObjectId := ⟨"second"⟩
private def states : List FactStatus := [.established, .negated, .undetermined]
#guard states.all fun state =>
  let proof := fun _ event _ _ _ => if event == firstEvent then state else .undetermined
  let chair := (standing.committee, offices.chair)
  actionAt68 chair firstEvent leadership.preside standing.committee leadership.work proof == state &&
  actionAt68 chair secondEvent leadership.preside standing.committee leadership.work proof == .undetermined &&
  actionAt68 chair firstEvent leadership.convene standing.committee leadership.work proof == .negated
#guard states.all fun state =>
  let proof := fun _ _ _ event _ _ => if event == firstEvent then state else .undetermined
  assistanceAt68 standing.committee offices.viceChair offices.chair firstEvent proof == state &&
  assistanceAt68 standing.committee offices.secretary offices.chair firstEvent proof == state &&
  assistanceAt68 standing.committee offices.chair offices.chair firstEvent proof == .negated &&
  assistanceAt68 standing.committee offices.viceChair offices.chair secondEvent proof == .undetermined
#guard states.all fun importance => states.all fun routine =>
  let proof := fun _ matter _ property =>
    if matter != firstEvent then .undetermined
    else if property == ⟨"cn.constitution.art68.important"⟩ then importance
    else if property == ⟨"cn.constitution.art68.routine"⟩ then routine else .undetermined
  chairsMeeting.matterAt chairsMeeting.body standing.committee firstEvent proof == importance.and routine &&
  chairsMeeting.matterAt chairsMeeting.body standing.committee secondEvent proof == .undetermined
CNLAW-END-TESTS -/
