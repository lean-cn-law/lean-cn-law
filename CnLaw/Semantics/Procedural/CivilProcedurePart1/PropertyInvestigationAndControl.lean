import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国民事诉讼法》第二百五十三条：查询财产与扣押、冻结、划拨、变价

现行《中华人民共和国民事诉讼法》（`cn_09_003`，2023 年修正，2024-01-01 施行）第二百五十三条：

被执行人未按执行通知履行法律文书确定的义务，人民法院有权向有关单位查询被执行人的存款、债券、股票、基金份额等财产情况。人民法院有权根据不同情形扣押、冻结、划拨、变价被执行人的财产。人民法院查询、扣押、冻结、划拨、变价的财产不得超出被执行人应当履行义务的范围。

人民法院决定扣押、冻结、划拨、变价财产，应当作出裁定，并发出协助执行通知书，有关单位必须办理。

本模块分两款核验第253条：
- 第1款：未按执行通知履行义务 ∧ 法院查询财产情况 ∧ 根据不同情形扣押冻结划拨变价 ∧ 措施不超出应履行义务范围。
- 第2款：法院决定相关措施 ∧ 作出裁定 ∧ 发出协助执行通知书 ∧ 有关单位必须办理。
-/

namespace CnLaw.Semantics.Procedural.CivilProcedurePart2.PropertyInvestigationAndControl

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_09_003", "2024-01-01", 253, "1"⟩
  quotation := "被执行人未按执行通知履行法律文书确定的义务，人民法院有权向有关单位查询被执行人的存款、债券、股票、基金份额等财产情况。人民法院有权根据不同情形扣押、冻结、划拨、变价被执行人的财产。人民法院查询、扣押、冻结、划拨、变价的财产不得超出被执行人应当履行义务的范围。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_09_003", "2024-01-01", 253, "2"⟩
  quotation := "人民法院决定扣押、冻结、划拨、变价财产，应当作出裁定，并发出协助执行通知书，有关单位必须办理。"

@[legal_model] structure InvestigationAndControlFacts where
  /-- 被执行人未按执行通知履行法律文书确定的义务。 -/
  enforceeFailsToPerformPerExecutionNotice : FactStatus
  /-- 人民法院向有关单位查询被执行人的存款、债券、股票、基金份额等财产情况。 -/
  courtQueriesProperty : FactStatus
  /-- 人民法院根据不同情形扣押、冻结、划拨、变价被执行人的财产。 -/
  courtSeizesFreezesTransfersOrRealizes : FactStatus
  /-- 查询、扣押、冻结、划拨、变价的财产不得超出应当履行义务的范围。 -/
  measuresDoNotExceedObligationScope : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art253InvestigationAndControl :
    LegalModel (InvestigationAndControlFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "未按执行通知履行义务 ∧ 法院查询财产 ∧ 根据不同情形扣押冻结划拨变价 ∧ 不超出应履行义务范围的，第253条第1款要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第253条第1款四要件：履行通知、财产查询与控制措施及范围限度的认定由外部事实或有权解释核定。"
     externalFacts := ["是否被执行人未按执行通知履行义务，是否查询财产情况，是否根据不同情形扣押冻结划拨变价，是否不超出应当履行义务的范围。"] },
   fun f =>
     ((f.enforceeFailsToPerformPerExecutionNotice.and
        f.courtQueriesProperty).and
        f.courtSeizesFreezesTransfersOrRealizes).and
        f.measuresDoNotExceedObligationScope⟩

theorem art253_investigation_and_control_iff (f : InvestigationAndControlFacts) :
    art253InvestigationAndControl.expected f = .established ↔
      (f.enforceeFailsToPerformPerExecutionNotice = .established ∧
        f.courtQueriesProperty = .established ∧
        f.courtSeizesFreezesTransfersOrRealizes = .established ∧
        f.measuresDoNotExceedObligationScope = .established) := by
  unfold art253InvestigationAndControl
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art253_investigation_and_control_negated_iff (f : InvestigationAndControlFacts) :
    art253InvestigationAndControl.expected f = .negated ↔
      (f.enforceeFailsToPerformPerExecutionNotice = .negated ∨
        f.courtQueriesProperty = .negated ∨
        f.courtSeizesFreezesTransfersOrRealizes = .negated ∨
        f.measuresDoNotExceedObligationScope = .negated) := by
  unfold art253InvestigationAndControl
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art253_investigation_and_control_edges :
    art253InvestigationAndControl.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art253InvestigationAndControl.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art253InvestigationAndControl.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art253InvestigationAndControl.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art253InvestigationAndControl.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art253InvestigationAndControl.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure RulingAndAssistanceFacts where
  /-- 人民法院决定扣押、冻结、划拨、变价财产。 -/
  courtDecidesPropertyMeasure : FactStatus
  /-- 应当作出裁定。 -/
  issuesRuling : FactStatus
  /-- 发出协助执行通知书。 -/
  issuesAssistanceEnforcementNotice : FactStatus
  /-- 有关单位必须办理。 -/
  relevantUnitsMustComply : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art253RulingAndAssistance :
    LegalModel (RulingAndAssistanceFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "法院决定相关财产措施 ∧ 作出裁定 ∧ 发出协助执行通知书 ∧ 有关单位必须办理的，第253条第2款要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第253条第2款四要件：决定、裁定、协助执行通知书与单位办理义务的认定由外部事实或有权解释核定。"
     externalFacts := ["是否法院决定扣押冻结划拨变价财产，是否作出裁定，是否发出协助执行通知书，是否有关单位必须办理。"] },
   fun f =>
     ((f.courtDecidesPropertyMeasure.and
        f.issuesRuling).and
        f.issuesAssistanceEnforcementNotice).and
        f.relevantUnitsMustComply⟩

theorem art253_ruling_and_assistance_iff (f : RulingAndAssistanceFacts) :
    art253RulingAndAssistance.expected f = .established ↔
      (f.courtDecidesPropertyMeasure = .established ∧
        f.issuesRuling = .established ∧
        f.issuesAssistanceEnforcementNotice = .established ∧
        f.relevantUnitsMustComply = .established) := by
  unfold art253RulingAndAssistance
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art253_ruling_and_assistance_negated_iff (f : RulingAndAssistanceFacts) :
    art253RulingAndAssistance.expected f = .negated ↔
      (f.courtDecidesPropertyMeasure = .negated ∨
        f.issuesRuling = .negated ∨
        f.issuesAssistanceEnforcementNotice = .negated ∨
        f.relevantUnitsMustComply = .negated) := by
  unfold art253RulingAndAssistance
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art253_ruling_and_assistance_edges :
    art253RulingAndAssistance.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art253RulingAndAssistance.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art253RulingAndAssistance.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art253RulingAndAssistance.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art253RulingAndAssistance.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art253RulingAndAssistance.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art253InvestigationAndControl.reading.source.provision.article.base,
        art253InvestigationAndControl.reading.source.provision.paragraph),
     (art253RulingAndAssistance.reading.source.provision.article.base,
        art253RulingAndAssistance.reading.source.provision.paragraph)] =
      [(253, "1"), (253, "2")] := rfl

end CnLaw.Semantics.Procedural.CivilProcedurePart2.PropertyInvestigationAndControl
