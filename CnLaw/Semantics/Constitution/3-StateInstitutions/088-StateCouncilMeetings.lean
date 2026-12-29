import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 国务院领导、协助与会议

总理领导，副总理及国务委员协助。常务会议的组成和总理对两类会议的职权分别登记。
-/

namespace CnLaw.Semantics.Constitution.StateCouncilMeetings
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article88
  retained_from .enacted1982
  source 88
  where
  | S leadership source "1"  -- AI 层级原文：句子｜总理领导国务院的工作。
    | NOUN "总理" .nsubj =>
        model premier := councilResponsibility.head =>
          { explanation := "与国务院组成中的对应职务一致。" }
    | VERB model powerKind : NKind := .power  -- AI 层级原文：动词短语｜领导国务院的工作
      | VERB "领导" =>
          model lead : ObjectId := ⟨"cn.constitution.art88.lead"⟩ =>
            { explanation := "由总理领导国务院工作。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜国务院的工作
        | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜国务院的
          | PROPN "国务院" =>
              use_term identity.cabinetTerm as cabinet =>
                { explanation := "指第八十五条规定的国务院。" }
          | PART "的" .case, { explanation := "工作属于国务院。" }
        | NOUN "工作" =>
            model work : ObjectId := ⟨"cn.constitution.art88.work"⟩ =>
              { explanation := "总理领导国务院的工作。" }
    | PUNCT "。"
  | S assistance source "1"  -- AI 层级原文：句子｜副总理、国务委员协助总理工作。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜副总理、国务委员
      | NOUN "副总理" =>
          model vice : ObjectId := CnLaw.Semantics.Constitution.StateCouncilOrganization.composition.viceSeat =>
            { explanation := "与国务院组成中的对应职务一致。" }
      | PUNCT "、", { explanation := "连接同一谓语支配的职务。" }
      | NOUN "国务委员" .conj =>
          model councillor : ObjectId := composition.councillorSeat =>
            { explanation := "与国务院组成中的对应职务一致。" }
    | VERB model dutyKind : NKind := .duty  -- AI 层级原文：动词短语｜协助总理工作
      | VERB "协助" =>
          model assist : ObjectId := ⟨"cn.constitution.art88.assist"⟩ =>
            { explanation := "所列职务协助总理。" }
      | S .ccomp  -- AI 层级原文：动词短语｜总理工作
        | NOUN "总理" .nsubj =>
            model recipient := leadership.premier =>
              { explanation := "与国务院组成中的对应职务一致。" }
        | VERB "工作" => model work := leadership.work => { explanation := "协助总理的工作。" }
    | PUNCT "。"
  | S standingMeeting source "2"  -- AI 层级原文：句子｜总理、副总理、国务委员、秘书长组成国务院常务会议。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜总理、副总理、国务委员、秘书长
      | NOUN "总理" =>
          model premier := councilResponsibility.head =>
            { explanation := "与国务院组成中的对应职务一致。" }
      | PUNCT "、", { explanation := "连接同一谓语支配的职务。" }
      | NOUN "副总理" .conj =>
          model vice : ObjectId := CnLaw.Semantics.Constitution.StateCouncilOrganization.composition.viceSeat =>
            { explanation := "与国务院组成中的对应职务一致。" }
      | PUNCT "、", { explanation := "连接同一谓语支配的职务。" }
      | NOUN "国务委员" .conj =>
          model councillor : ObjectId := composition.councillorSeat =>
            { explanation := "与国务院组成中的对应职务一致。" }
      | PUNCT "、", { explanation := "连接同一谓语支配的职务。" }
      | NOUN "秘书长" .conj =>
          model secretary : ObjectId := composition.secretarySeat =>
            { explanation := "与国务院组成中的对应职务一致。" }
    | VERB model definitionKind : NKind := .definition  -- AI 层级原文：动词短语｜组成国务院常务会议
      | VERB "组成" => model compose := CnLaw.Semantics.Constitution.StateCouncilOrganization.composition.compose => { explanation := "用于本条常务会议成员范围。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜国务院常务会议
        | PROPN "国务院" .nmod => use_term identity.cabinetTerm as cabinet => { explanation := "指第八十五条规定的国务院。" }
        | NOUN "常务会议" export_term standingMeetingTerm =>
            model meeting : ObjectId := ⟨"cn.constitution.art88.standingMeeting"⟩ =>
              { explanation := "国务院常务会议类别。" }
    | PUNCT "。"
  | S proceedings source "3"  -- AI 层级原文：句子｜总理召集和主持国务院常务会议和国务院全体会议。
    | NOUN "总理" .nsubj =>
        model premier := councilResponsibility.head =>
          { explanation := "与国务院组成中的对应职务一致。" }
    | VERB model powerKind : NKind := .power  -- AI 层级原文：动词短语｜召集和主持国务院常务会议和国务院全体会议
      | VERB  -- AI 层级原文：动词短语｜召集和主持
        | VERB "召集" =>
            model convene : ObjectId := ⟨"cn.constitution.art88.convene"⟩ =>
              { explanation := "总理召集两类会议。" }
        | CCONJ "和", { explanation := "两种行动各自适用。" }
        | VERB "主持" .conj =>
            model chair : ObjectId := ⟨"cn.constitution.art88.chair"⟩ =>
              { explanation := "总理主持两类会议。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜国务院常务会议和国务院全体会议
        | NOUN  -- AI 层级原文：名词短语｜国务院常务会议
          | PROPN "国务院" .nmod =>
              use_term identity.cabinetTerm as standingCouncil =>
                { explanation := "指第八十五条规定的国务院。" }
          | NOUN "常务会议" =>
              use_term standingMeeting.standingMeetingTerm as standing =>
                { explanation := "指本条常务会议。" }
        | CCONJ "和", { explanation := "两类会议都是召集及主持的对象。" }
        | NOUN .conj  -- AI 层级原文：名词短语｜国务院全体会议
          | PROPN "国务院" .nmod =>
              use_term identity.cabinetTerm as plenaryCouncil =>
                { explanation := "指第八十五条规定的国务院。" }
          | NOUN "全体会议" =>
              model plenary : ObjectId := ⟨"cn.constitution.art88.plenary"⟩ =>
                { explanation := "国务院全体会议。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StateCouncilMeetings

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Semantics.ClauseEvidence
import CnLaw.Kernel.Syntax.Tree.Quantity
import CnLawNational.N.Constitution.S001.Part002
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«065-StandingCommitteeComposition»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«068-StandingCommitteeLeadership»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«085-StateCouncilIdentity»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«086-StateCouncilOrganization»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«087-StateCouncilTerm»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«088-StateCouncilMeetings»

namespace CheckOffice88
open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution StateCouncilMeetings Tests.ClauseEvidence

private def rows := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article88] article88).getD []
private def reference := CnLawNational.N.Constitution.S001.i_188.rules ++ CnLawNational.N.Constitution.S001.i_189.rules ++ CnLawNational.N.Constitution.S001.i_190.rules
#guard rows.length == 24 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.power, .duty, .definition, .power]

private def check88 : Option Bool := do
  let db ← (History.registryFor [CongressStatus.article57,StateInstitution.article62,
    StandingCommitteeComposition.article65,StandingCommitteeLeadership.article68,StateCouncilIdentity.article85,
    StateCouncilOrganization.article86,StateCouncilTerm.article87,article88]).toOption
  let cabinet : ObjectId := ⟨"cn-state-council"⟩
  let premier : ObjectId := ⟨"cn.office.premier"⟩
  let vice : ObjectId := ⟨"cn.office.vicePremier"⟩
  let councillor : ObjectId := ⟨"cn.office.stateCouncillor"⟩
  let officer : ObjectId := ⟨"cn.office.secretaryGeneral"⟩
  let work : ObjectId := ⟨"cn.constitution.art88.work"⟩
  let meeting : ObjectId := ⟨"cn.constitution.art88.standingMeeting"⟩
  let plenary : ObjectId := ⟨"cn.constitution.art88.plenary"⟩
  for e in History.supportedEditions do
    let lead ← (db.atEdition (article88.key `leadership) e).toOption
    let help ← (db.atEdition (article88.key `assistance) e).toOption
    guard (power lead `leadership.lead premier ⟨"cn.constitution.art88.lead"⟩ cabinet [work] == some true &&
      assistanceCases help [vice,councillor] ⟨"cn.constitution.art88.assist"⟩ premier work == some true)
    let meetingSource ← (db.atEdition (article88.key `standingMeeting) e).toOption
    let p ← (← (query meetingSource `standingMeeting.compose).toOption).cursor.predication.toOption
    let members ← p.subject.participantIds.toOption
    let ownerId ← p.object.institutionalOwner.toOption
    let memberOf := fun org office => org == ownerId && members.contains office
    guard (members == [premier,vice,councillor,officer] && p.modality == some .definition &&
      (← p.predicate.objectId.toOption) == ⟨"cn.constitution.art86.compose"⟩ &&
      (← (← p.object.nominalHead.toOption).objectId.toOption) == meeting &&
      memberOf cabinet officer && !memberOf committee officer && !memberOf cabinet secretary)
    let roster ← (db.atEdition (StateCouncilOrganization.article86.key `composition) e).toOption
    let persons ← (query roster `composition.persons).toOption
    let group ← (← persons.cursor.apposition.toOption).supplement.projectedGroup
    let heads ← (group.members.mapM Cursor.nominalHead).toOption
    let ids ← (heads.mapM Cursor.objectId).toOption
    let limits ← (db.atEdition (StateCouncilTerm.article87.key `limit) e).toOption
    let bound ← (← (query limits `limit.limitFrame).toOption).cursor.memberBound.toOption
    guard (ids.contains officer && (bound.evaluate officer "test.term"
      ⟨3,.count,⟨officer.key,"consecutive-terms"⟩,"test.term"⟩ []).isNone)
    let session ← (db.atEdition (article88.key `proceedings) e).toOption
    for (name,action) in [(`proceedings.convene,(⟨"cn.constitution.art88.convene"⟩ : ObjectId)),
        (`proceedings.chair,⟨"cn.constitution.art88.chair"⟩)] do
      let act ← (← (query session name).toOption).cursor.predication.toOption
      guard (power session name premier action cabinet [meeting,plenary] == some true)
      let targets ← act.targets.toOption
      for target in targets do
        let item ← (← target.member.nominalHead.toOption).objectId.toOption
        let test := fun who org => (target.performance event who action person item org []).toOption
        guard (test premier cabinet == some .undetermined && test officer cabinet == some .negated &&
          test premier committee == some .negated)
    let earlier ← (db.atEdition (StandingCommitteeLeadership.article68.key `leadership) e).toOption
    let prior ← (db.atEdition (StandingCommitteeLeadership.article68.key `assistance) e).toOption
    let support ← (← (query prior `assistance.assist).toOption).cursor.activity.toOption
    let content ← support.clausalAction.toOption
    guard (content.actors.contains secretary && !content.actors.contains officer)
    for action in [`leadership.preside,`leadership.convene] do
      let f ← (← (query earlier action).toOption).cursor.predication.toOption
      guard ((← f.subject.participantIds.toOption) == [content.participant] && f.subject.institutionalOwner.toOption == some committee)
  return true
#guard check88 == some true

end CheckOffice88
CNLAW-END-TESTS -/
