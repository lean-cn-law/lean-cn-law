import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 全国人大常委会委员长与委员长会议

主持常委会工作和召集常委会会议由委员长负责。副委员长和秘书长是协助者。
委员长会议另有组成与事项范围。职务、事项资格与某次行为的证据分别核验。
-/

namespace CnLaw.Semantics.Constitution.StandingCommitteeLeadership
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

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
        , { controlledSubjectFrom := some `chairsMeetingTerm }
        | VERB "处理" =>
            model handle : ObjectId := ⟨"cn.constitution.art68.handle"⟩ =>
              { explanation := "后分句以所组成的委员长会议为处理事务的机关。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜全国人民代表大会常务委员会的重要日常工作
          | PROPN .adjunction .nmod  -- AI 层级原文：专名短语·修饰｜全国人民代表大会常务委员会的
            | PROPN "全国人民代表大会常务委员会" => use_term standing.npcscTerm as workOwner =>
                { explanation := "沿用第五十七条的全国人大常委会。" }
            | PART "的" .case, { explanation := "将事务限定为常委会工作。" }
          | NOUN  -- AI 层级原文：名词短语｜重要日常工作
            | ADJ "重要" .amod =>
                model importance : ObjectId := ⟨"cn.constitution.art68.important"⟩ =>
                  { explanation := "重要性须针对同一事务判断。" }
            | ADJ "日常" .amod =>
                model routine : ObjectId := ⟨"cn.constitution.art68.routine"⟩ =>
                  { explanation := "须属于日常工作。" }
            | NOUN "工作" => model work := leadership.work => { explanation := "与第一款常委会工作的对象一致。" }

    | PUNCT "。"

end CnLaw.Semantics.Constitution.StandingCommitteeLeadership

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Semantics.ClauseEvidence
import CnLawNational.N.Constitution.S001.Part002
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«065-StandingCommitteeComposition»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«068-StandingCommitteeLeadership»

namespace CheckOffice68
open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution StandingCommitteeLeadership Tests.ClauseEvidence

private def rows := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article68] article68).getD []
private def reference := CnLawNational.N.Constitution.S001.i_149.rules ++ CnLawNational.N.Constitution.S001.i_150.rules
#guard rows.length == 18 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard (rows.map (·.source.quotation)).eraseDups == reference.map (·.quote)
#guard reference.map (·.kind) == [.power, .duty, .procedure]

private def check68 : Option Bool := do
  let db ← (History.registryFor [CongressStatus.article57,StandingCommitteeComposition.article65,article68]).toOption
  let work : ObjectId := ⟨"cn.constitution.art68.committeeWork"⟩
  let preside : ObjectId := ⟨"cn.constitution.art68.preside"⟩
  let convene : ObjectId := ⟨"cn.constitution.art68.convene"⟩
  let meeting : ObjectId := ⟨"cn.constitution.art68.committeeMeeting"⟩
  let board : ObjectRef := .category ⟨"cn.classification.npcsc-body"⟩ ⟨"prc.npcsc.chair_meeting"⟩
  for e in History.supportedEditions do
    let leader ← (db.atEdition (article68.key `leadership) e).toOption
    let help ← (db.atEdition (article68.key `assistance) e).toOption
    guard (power leader `leadership.preside chair preside committee [work] == some true &&
      power leader `leadership.convene chair convene committee [meeting] == some true &&
      assistanceCases help [deputy,secretary] ⟨"cn.constitution.art68.assist"⟩ chair work == some true)
    let h ← (query leader `leadership.preside).toOption
    let a ← h.cursor.predication.toOption
    let b ← (← (query leader `leadership.convene).toOption).cursor.predication.toOption
    guard (a.subject.id == b.subject.id && a.subject.institutionalOwner.toOption == some committee)
    let [one] ← a.targets.toOption | none
    let [two] ← b.targets.toOption | none
    let key : FactKey ObjectId := ⟨leader.record.site,h.id,event,.action chair preside person work committee⟩
    for value in states do
      let data := [(key,value)]
      guard ((← (one.performance event chair preside person work committee data).toOption) == value &&
        (← (one.performance other chair preside person work committee data).toOption) == .undetermined &&
        (← (two.performance event chair convene person work committee data).toOption) == .negated)
    let s ← (db.atEdition (article68.key `chairsMeeting) e).toOption
    let form ← (← (query s `chairsMeeting.compose).toOption).cursor.predication.toOption
    let handle ← (← (query s `chairsMeeting.handle).toOption).cursor.predication.toOption
    guard ((← form.subject.participantIds.toOption) == [chair,deputy,secretary] &&
      (← form.object.bound.toOption).referent == some board && handle.subject.id == form.object.id &&
      handle.subject.id != form.subject.id && (← handle.predicate.objectId.toOption) == ⟨"cn.constitution.art68.handle"⟩)
    let branch ← handle.predicate.parent?
    let altered := s.record.tree.rows.zipIdx.map fun (row,i) =>
      if i == branch.id then {row with grammar := {row.grammar with details :=
        {row.grammar.details with controlledSubjectFrom := some `individualOffices}}}
      else if i == form.subject.id then {row with grammar := {row.grammar with details :=
        {row.grammar.details with syntaxRef := some `individualOffices}}}
      else row
    let tree ← certify altered
    guard (tree.index.text == s.record.tree.index.text && !validate s s.record.site altered)
    let alt (id : ProvisionId) (edition : Edition) : Except Failure (CnLaw.Syntax.Static.Record Label Bindings) :=
      if id == article68.key `chairsMeeting && edition == e then .ok ⟨s.record.site,tree⟩ else db.record id edition
    let edited : Registry Edition := {db with record := alt}
    let selected ← (edited.atEdition (article68.key `chairsMeeting) e).toOption
    let wrong ← (selected.syntaxEndpoint `individualOffices).toOption
    guard (wrong.id == form.subject.id)
    let attempted ← (query selected `chairsMeeting.handle).toOption
    guard attempted.cursor.predication.toOption.isNone
    let important ← (query s `chairsMeeting.importance).toOption
    let routine ← (query s `chairsMeeting.routine).toOption
    let first : FactKey ObjectId := ⟨s.record.site,important.id,event,
      .assessment committee work ⟨"cn.constitution.art68.important"⟩⟩
    let next : FactKey ObjectId := ⟨s.record.site,routine.id,event,
      .assessment committee work ⟨"cn.constitution.art68.routine"⟩⟩
    for i in states do
      for r in states do
        let rows := [(first,i),(next,r)]
        guard ((← (handle.matterScope event board committee rows).toOption) == i.and r &&
          (← (handle.matterScope other board committee rows).toOption) == .undetermined &&
          (← (handle.matterScope event (.object chair) committee rows).toOption) == .negated)
  return true
#guard check68 == some true

end CheckOffice68
CNLAW-END-TESTS -/
