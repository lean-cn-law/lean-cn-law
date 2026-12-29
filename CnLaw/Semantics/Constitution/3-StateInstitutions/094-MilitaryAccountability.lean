import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 中央军事委员会主席的负责对象

本条同时列两机关，未按闭会与否分配，也未在“负责”之外写出“报告工作”。
-/
namespace CnLaw.Semantics.Constitution.MilitaryAccountability
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article94
  retained_from .enacted1982
  source 94
  where
  | S accountability source "1"
    -- AI 层级原文：句子｜中央军事委员会主席对全国人民代表大会和全国人民代表大会常务委员会负责。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜中央军事委员会主席
      | PROPN "中央军事委员会" .nmod =>
          use_term leadership.commissionTerm as commission =>
            { explanation := "限定主席所属机关，责任主体为该机关的主席。" }
      | NOUN "主席" =>
          model chair := responsibility.head =>
            { explanation := "沿用第九十三条主席负责制的职务，不含副主席。" }
    | VERB as duty model dutyKind : NKind := .duty  -- AI 层级原文：动词短语｜对全国人民代表大会和全国人民代表大会常务委员会负责
      | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜对全国人民代表大会和全国人民代表大会常务委员会
        | ADP "对" => model receives : ArgumentStructure.ThetaRole := .recipient => { explanation := "引出两项负责对象。" }
        | NOUN .obl  -- AI 层级原文：名词短语｜全国人民代表大会和全国人民代表大会常务委员会
          | PROPN "全国人民代表大会" =>
              use_term powerOrgans.npcTerm =>
                { explanation := "全国人大是第一项负责对象。" }
          | CCONJ "和"
          | PROPN "全国人民代表大会常务委员会" .conj =>
              use_term standing.npcscTerm =>
                { explanation := "全国人大常委会是独立的第二项负责对象。" }
      | VERB "负责" =>
          model answer := CnLaw.Semantics.Constitution.StandingCommitteeAccountability.accountability.responsibility =>
            { explanation := "只沿用负责行为，不引入第六十九条的报告义务。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.MilitaryAccountability

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Semantics.DirectedEvidence
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLawNational.N.Constitution.S001.Part002
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«069-StandingCommitteeAccountability»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«093-MilitaryCommission»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«094-MilitaryAccountability»

namespace CheckDirected94
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution MilitaryAccountability Tests.DirectedEvidence

#guard Id.run do
  let some rows := CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article94] article94 | return false
  let rules := CnLawNational.N.Constitution.S001.i_204.rules
  return rows.length == 6 && (rows.map (·.source.provision.edition)).eraseDups.length == 6 &&
    rules.map (·.kind) == [.duty] && rows.all fun row =>
      row.source.provision.paragraph == "1" && [row.source.quotation] == rules.map (·.quote)

private def check94 : Option Bool := do
  let db ← (History.registryFor [GeneralPrinciple.article2,CongressStatus.article57,
    StateInstitution.article62, StandingCommitteeAccountability.article69,
    MilitaryCommission.article93,article94]).toOption
  let windows := articlePreparedWindows.windowIndex article94.domain.editions
  let commission : ObjectId := ⟨"cn-cmc"⟩
  let chair : ObjectId := ⟨"cn.office.militaryChair"⟩
  let vice : ObjectId := ⟨"cn.office.militaryViceChair"⟩
  for (epoch,day) in days do
    let s ← (select db (article94.key `accountability) (windows.selectionAtLegalDay day)).toOption
    guard (s.edition == epoch)
    let original := s.record.site.source
    let a ← (← (query s `accountability.answer).toOption).cursor.activity.toOption
    let duty ← a.directedAction.toOption
    guard (duty.kind == .duty && duty.actor == chair && duty.institution == some commission &&
      duty.recipients == [npc,committee] && duty.action == answer && duty.object.isNone &&
      duty.during.isNone && (a.subject.role .compound).isNone)
    let claimAt := fun who org recipient act value =>
      claim original day who (some org) recipient first act none value
    let yes := claimAt chair commission npc answer .established
    let no := claimAt chair commission committee answer .negated
    let evidence := data original day (yes ++ no)
    guard (duty.performance npc first evidence == some true &&
      duty.performance committee first evidence == some false &&
      (duty.performance committee first (data original day yes)).isNone &&
      (duty.performance npc other evidence).isNone &&
      (duty.performance npc first (data original (day + 1) yes)).isNone &&
      (duty.performance other first evidence).isNone)
    for bad in [claimAt vice commission npc answer .established,
        claimAt chair other npc answer .established,claimAt chair commission npc report .established,
        yes ++ claimAt chair commission npc answer .negated] do
      guard (duty.performance npc first (data original day bad)).isNone
    let bad := s.record.tree.rows.map fun row =>
      if row.names.contains `accountability.commission then
        {row with grammar := {row.grammar with dependency := some .compound}} else row
    guard ((← prepare bad).text == s.record.tree.index.text && !validate s s.record.site bad)
    let otherSite ← (db.atEdition (StandingCommitteeAccountability.article69.key `accountability) epoch).toOption
    guard (duty.performance npc first (data otherSite.record.site.source day yes)).isNone
  return true
#guard check94 == some true

end CheckDirected94
CNLAW-END-TESTS -/
