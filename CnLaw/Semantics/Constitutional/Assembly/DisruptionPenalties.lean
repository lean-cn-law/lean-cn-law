import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国集会游行示威法》第三十条：扰乱、冲击或者破坏依法举行的活动的处罚

现行《中华人民共和国集会游行示威法》（`cn_02_015`，2009-08-27 修正并施行）第三十条：

扰乱、冲击或者以其他方法破坏依法举行的集会、游行、示威的，公安机关可以处以警告或者十五日以下拘留；情节严重，构成犯罪的，依照刑法有关规定追究刑事责任。

本模块分句核验第30条：
- 行政拘留：依法举行的集会、游行、示威 ∧ 扰乱、冲击或者以其他方法破坏 ∧ 拘留天数不超过十五日（`detentionDays ≤ 15`）∧ 公安机关处以警告或者拘留 → 行政责任要求成立。
- 刑事责任：依法举行的集会、游行、示威 ∧ 扰乱、冲击或者以其他方法破坏 ∧ 情节严重构成犯罪 ∧ 依照刑法有关规定追究刑事责任 → 刑事责任要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.Assembly.DisruptionPenalties

open CnLaw CnLaw.Organization

@[legal_source] def articleText : LawSource.SourceText where
  provision := ⟨.registered "cn_02_015", "2009-08-27", 30, "1"⟩
  quotation := "扰乱、冲击或者以其他方法破坏依法举行的集会、游行、示威的，公安机关可以处以警告或者十五日以下拘留；情节严重，构成犯罪的，依照刑法有关规定追究刑事责任。"

@[legal_model] structure DisruptionAdministrativePenaltyFacts where
  /-- 依法举行的集会、游行、示威。 -/
  lawfullyHeldAssemblyProcessionDemonstration : FactStatus
  /-- 扰乱、冲击或者以其他方法破坏。 -/
  disruptsAttacksOrOtherwiseDestroys : FactStatus
  /-- 拘留天数（自然日，精确整数）。 -/
  detentionDays : Nat
  /-- 公安机关处以警告或者拘留。 -/
  publicSecurityOrganImposesWarningOrDetention : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art30DisruptionAdministrativePenalty :
    LegalModel (DisruptionAdministrativePenaltyFacts → FactStatus) :=
  ⟨{ source := articleText, methods := [.literal]
     conclusion := "依法举行的集会、游行、示威 ∧ 扰乱、冲击或者以其他方法破坏 ∧ 拘留不超过十五日（detentionDays ≤ 15）∧ 公安机关处以警告或者拘留的，第30条行政责任要求成立；否则不成立。"
     scopeNote := "只核第30条行政责任：依法举行、扰乱冲击破坏及警告或拘留的认定由外部事实或有权解释核定；十五日上限以精确整数天数表达；“可以处以”为裁量性规范，由输入事实标明是否处罚。"
     externalFacts := ["集会、游行、示威是否依法举行，是否扰乱、冲击或者以其他方法破坏，拘留天数为几日，公安机关是否处以警告或者拘留。"] },
   fun f =>
     ((f.lawfullyHeldAssemblyProcessionDemonstration.and
        f.disruptsAttacksOrOtherwiseDestroys).and
        (FactStatus.ofBool (decide (f.detentionDays ≤ 15)))).and
        f.publicSecurityOrganImposesWarningOrDetention⟩

theorem art30_disruption_administrative_penalty_iff
    (f : DisruptionAdministrativePenaltyFacts) :
    art30DisruptionAdministrativePenalty.expected f = .established ↔
      (f.lawfullyHeldAssemblyProcessionDemonstration = .established ∧
        f.disruptsAttacksOrOtherwiseDestroys = .established ∧
        f.detentionDays ≤ 15 ∧
        f.publicSecurityOrganImposesWarningOrDetention = .established) := by
  unfold art30DisruptionAdministrativePenalty
  by_cases h : f.detentionDays ≤ 15 <;>
    simp [FactStatus.and_eq_established_iff, FactStatus.ofBool, h] <;>
    grind

theorem art30_disruption_administrative_penalty_negated_iff
    (f : DisruptionAdministrativePenaltyFacts) :
    art30DisruptionAdministrativePenalty.expected f = .negated ↔
      (f.lawfullyHeldAssemblyProcessionDemonstration = .negated ∨
        f.disruptsAttacksOrOtherwiseDestroys = .negated ∨
        ¬ f.detentionDays ≤ 15 ∨
        f.publicSecurityOrganImposesWarningOrDetention = .negated) := by
  unfold art30DisruptionAdministrativePenalty
  by_cases h : f.detentionDays ≤ 15 <;>
    simp [FactStatus.and_eq_negated_iff, FactStatus.ofBool, h] <;>
    grind

theorem art30_disruption_administrative_penalty_edges :
    art30DisruptionAdministrativePenalty.expected ⟨.established, .established, 15, .established⟩ = .established ∧
    art30DisruptionAdministrativePenalty.expected ⟨.established, .established, 16, .established⟩ = .negated ∧
    art30DisruptionAdministrativePenalty.expected ⟨.negated, .established, 1, .established⟩ = .negated ∧
    art30DisruptionAdministrativePenalty.expected ⟨.established, .negated, 1, .established⟩ = .negated ∧
    art30DisruptionAdministrativePenalty.expected ⟨.established, .established, 1, .negated⟩ = .negated ∧
    art30DisruptionAdministrativePenalty.expected ⟨.undetermined, .established, 15, .established⟩ = .undetermined := by
  decide

@[legal_model] structure DisruptionCriminalLiabilityFacts where
  /-- 依法举行的集会、游行、示威。 -/
  lawfullyHeldAssemblyProcessionDemonstration : FactStatus
  /-- 扰乱、冲击或者以其他方法破坏。 -/
  disruptsAttacksOrOtherwiseDestroys : FactStatus
  /-- 情节严重，构成犯罪。 -/
  seriousCircumstancesConstitutingCrime : FactStatus
  /-- 依照刑法有关规定追究刑事责任。 -/
  criminalLiabilityPursuedPerCriminalLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art30DisruptionCriminalLiability :
    LegalModel (DisruptionCriminalLiabilityFacts → FactStatus) :=
  ⟨{ source := articleText, methods := [.literal]
     conclusion := "依法举行的集会、游行、示威 ∧ 扰乱、冲击或者以其他方法破坏 ∧ 情节严重构成犯罪 ∧ 依照刑法有关规定追究刑事责任的，第30条刑事责任要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第30条刑事责任四要件：依法举行、扰乱冲击破坏、情节严重构成犯罪与追究刑事责任的认定由外部事实或有权解释核定。"
     externalFacts := ["集会、游行、示威是否依法举行，是否扰乱、冲击或者以其他方法破坏，是否情节严重构成犯罪，是否依照刑法有关规定追究刑事责任。"] },
   fun f =>
     ((f.lawfullyHeldAssemblyProcessionDemonstration.and
        f.disruptsAttacksOrOtherwiseDestroys).and
        f.seriousCircumstancesConstitutingCrime).and
        f.criminalLiabilityPursuedPerCriminalLaw⟩

theorem art30_disruption_criminal_liability_iff
    (f : DisruptionCriminalLiabilityFacts) :
    art30DisruptionCriminalLiability.expected f = .established ↔
      (f.lawfullyHeldAssemblyProcessionDemonstration = .established ∧
        f.disruptsAttacksOrOtherwiseDestroys = .established ∧
        f.seriousCircumstancesConstitutingCrime = .established ∧
        f.criminalLiabilityPursuedPerCriminalLaw = .established) := by
  unfold art30DisruptionCriminalLiability
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art30_disruption_criminal_liability_negated_iff
    (f : DisruptionCriminalLiabilityFacts) :
    art30DisruptionCriminalLiability.expected f = .negated ↔
      (f.lawfullyHeldAssemblyProcessionDemonstration = .negated ∨
        f.disruptsAttacksOrOtherwiseDestroys = .negated ∨
        f.seriousCircumstancesConstitutingCrime = .negated ∨
        f.criminalLiabilityPursuedPerCriminalLaw = .negated) := by
  unfold art30DisruptionCriminalLiability
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art30_disruption_criminal_liability_edges :
    art30DisruptionCriminalLiability.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art30DisruptionCriminalLiability.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art30DisruptionCriminalLiability.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art30DisruptionCriminalLiability.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art30DisruptionCriminalLiability.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art30DisruptionCriminalLiability.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art30DisruptionAdministrativePenalty.reading.source.provision.article.base,
        art30DisruptionAdministrativePenalty.reading.source.provision.paragraph),
     (art30DisruptionCriminalLiability.reading.source.provision.article.base,
        art30DisruptionCriminalLiability.reading.source.provision.paragraph)] =
      [(30, "1"), (30, "1")] := rfl

end CnLaw.Semantics.Constitutional.Assembly.DisruptionPenalties
