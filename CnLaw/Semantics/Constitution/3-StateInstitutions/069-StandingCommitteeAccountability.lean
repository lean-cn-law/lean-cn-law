import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 全国人大常委会向全国人大负责并报告工作

两个谓语共用常委会主语和「对全国人民代表大会」介词短语。
是否履行分别按事项和证据判断。
-/

namespace CnLaw.Semantics.Constitution.StandingCommitteeAccountability
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article69
  retained_from .enacted1982
  where
  | S accountability source 69 "1"  -- AI 层级原文：句子｜全国人民代表大会常务委员会对全国人民代表大会负责并报告工作。
    | PROPN "全国人民代表大会常务委员会" .nsubj => use_term standing.npcscTerm as actor =>
        { explanation := "沿用第五十七条的全国人大常委会。" }
    | VERB as duties model dutyKind : NKind := .duty  -- AI 层级原文：动词短语｜对全国人民代表大会负责并报告工作
      | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜对全国人民代表大会
        , { description := "同一受领机关分配至两项义务。", adjunctDistribution := .distributive }
        | ADP "对" => model receives : ArgumentStructure.ThetaRole := .recipient => { explanation := "引出负责和报告所指向的同一个机关。" }
        | PROPN "全国人民代表大会" .obl => use_term powerOrgans.npcTerm as recipient =>
            { explanation := "沿用第二条的全国人民代表大会。" }
      | VERB  -- AI 层级原文：动词短语｜负责并报告工作
        | VERB "负责" =>
            model responsibility : ObjectId := ⟨"cn.constitution.art69.responsibility"⟩ =>
              { explanation := "负责义务与报告工作分别履行。" }
        | CCONJ "并", { explanation := "并列两项义务，共用主体和相对机关。" }
        | VERB .conj  -- AI 层级原文：动词短语｜报告工作
          | VERB "报告" =>
              model report : ObjectId := ⟨"cn.constitution.art69.report"⟩ =>
                { explanation := "向同一相对机关报告工作。" }
          | NOUN "工作" .obj => model work := CnLaw.Semantics.Constitution.StandingCommitteeLeadership.leadership.work => { explanation := "限定报告的内容。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StandingCommitteeAccountability

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Semantics.DirectedEvidence
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLawNational.N.Constitution.S001.Part002
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«068-StandingCommitteeLeadership»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«069-StandingCommitteeAccountability»

namespace CheckDirected69
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution StandingCommitteeAccountability Tests.DirectedEvidence

private def rows := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article69] article69).getD []
private def reference := CnLawNational.N.Constitution.S001.i_151.rules
#guard rows.length == 6 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard (rows.map (·.source.quotation)).eraseDups == reference.map (·.quote)
#guard reference.map (·.kind) == [.duty]

private def check69 : Option Bool := do
  let db ← (History.registryFor [GeneralPrinciple.article2,CongressStatus.article57,
    StandingCommitteeLeadership.article68,article69]).toOption
  let windows := articlePreparedWindows.windowIndex article69.domain.editions
  let work : ObjectId := ⟨"cn.constitution.art68.committeeWork"⟩
  for (epoch,day) in days do
    let s ← (select db (article69.key `accountability) (windows.selectionAtLegalDay day)).toOption
    guard (s.edition == epoch)
    let a ← (← (query s `accountability.responsibility).toOption).cursor.activity.toOption
    let b ← (← (query s `accountability.report).toOption).cursor.predication.toOption
    let duty ← a.directedAction.toOption
    let reporting ← b.directedAction.toOption
    guard (duty.action == answer && reporting.action == report && duty.object.isNone &&
      reporting.object == some work && duty.addressee.id == reporting.addressee.id &&
      a.subject.id == b.subject.id)
    for act in [duty,reporting] do
      guard (act.actor == committee && act.recipients == [npc] && act.kind == .duty &&
        act.during.isNone && act.institution.isNone)
    let origin := s.record.site.source
    for responsible in states do
      for reported in states do
        let evidence := data origin day
          (claim origin day committee none npc first answer none responsible ++
           claim origin day committee none npc first report (some work) reported)
        guard (status (duty.performance npc first evidence) == responsible &&
          status (reporting.performance npc first evidence) == reported &&
          (reporting.performance npc other evidence).isNone &&
          (reporting.performance committee first evidence).isNone)
    for (otherEpoch,_) in days do
      let witness ← (db.atEdition (article69.key `accountability) otherEpoch).toOption
      let record := data witness.record.site.source day (claim origin day committee none npc first answer none .established)
      guard ((duty.performance npc first record) == if otherEpoch == epoch then some true else none)
    let missingObject := data origin day (claim origin day committee none npc first report none .established)
    guard (reporting.performance npc first missingObject).isNone
    let bad := s.record.tree.rows.map fun row =>
      if row.names.contains `accountability.receives then {row with value := none} else row
    guard ((← prepare bad).text == s.record.tree.index.text && !validate s s.record.site bad)
  return true
#guard check69 == some true

end CheckDirected69
CNLAW-END-TESTS -/
