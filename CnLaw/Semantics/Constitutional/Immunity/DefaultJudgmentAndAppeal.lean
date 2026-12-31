import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国外国国家豁免法》第十八条：缺席判决与上诉期限

现行《中华人民共和国外国国家豁免法》（`cn_02_052`，2023-09-01 通过，2024-01-01 施行）第十八条：

经送达完成，外国国家未在中华人民共和国的法院指定期限内出庭的，法院应当主动查明该外国国家是否享有管辖豁免。对于外国国家在中华人民共和国的法院不享有管辖豁免的案件，法院可以缺席判决，但应当在诉讼文书送达之日的六个月以后。

中华人民共和国的法院对外国国家作出的缺席判决，应当按照本法第十七条的规定送达。

外国国家对中华人民共和国的法院缺席判决提起上诉的期限为六个月，从判决书送达之日起计算。

本模块分三款核验第18条：
- 第1款：送达完成 ∧ 未在指定期限出庭 ∧ 法院主动查明豁免 ∧ 不享有管辖豁免 ∧ 可以缺席判决 ∧ 送达之日六个月以后（monthsAfterService ≥ 6）。
- 第2款：作出缺席判决 ∧ 按照第17条规定送达。
- 第3款：外国国家对缺席判决提起上诉 ∧ 自判决书送达之日起六个月内（monthsSinceJudgmentService ≤ 6）。
-/

namespace CnLaw.Semantics.Constitutional.Immunity.DefaultJudgmentAndAppeal

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_052", "2023-09-01", 18, "1"⟩
  quotation := "经送达完成，外国国家未在中华人民共和国的法院指定期限内出庭的，法院应当主动查明该外国国家是否享有管辖豁免。对于外国国家在中华人民共和国的法院不享有管辖豁免的案件，法院可以缺席判决，但应当在诉讼文书送达之日的六个月以后。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_052", "2023-09-01", 18, "2"⟩
  quotation := "中华人民共和国的法院对外国国家作出的缺席判决，应当按照本法第十七条的规定送达。"

@[legal_source] def paragraph3Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_052", "2023-09-01", 18, "3"⟩
  quotation := "外国国家对中华人民共和国的法院缺席判决提起上诉的期限为六个月，从判决书送达之日起计算。"

@[legal_model] structure DefaultJudgmentFacts where
  /-- 送达完成。 -/
  serviceCompleted : FactStatus
  /-- 外国国家未在中国法院指定期限内出庭。 -/
  foreignStateFailsToAppearWithinDesignatedPeriod : FactStatus
  /-- 法院应当主动查明该外国国家是否享有管辖豁免。 -/
  courtExOfficioAscertainsJurisdictionalImmunity : FactStatus
  /-- 外国国家在中国法院不享有管辖豁免。 -/
  foreignStateDoesNotEnjoyJurisdictionalImmunity : FactStatus
  /-- 法院可以缺席判决。 -/
  courtMayEnterDefaultJudgment : FactStatus
  /-- 自诉讼文书送达之日的月数。 -/
  monthsAfterService : Nat
  deriving DecidableEq, Repr

@[legal_model] def art18DefaultJudgment :
    LegalModel (DefaultJudgmentFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "送达完成 ∧ 未指定期限出庭 ∧ 主动查明管辖豁免 ∧ 不享有管辖豁免 ∧ 可以缺席判决 ∧ 送达之日六个月以后的，第18条第1款要求成立；任一要件不成立的不成立。"
     scopeNote := "只核第18条第1款要件：送达、出庭、豁免查明与缺席判决条件的认定由外部事实或有权解释核定；六个月以后以 monthsAfterService ≥ 6 精确表示。"
     externalFacts := ["是否送达完成，是否未在指定期限内出庭，是否法院主动查明管辖豁免，是否不享有管辖豁免，是否可以缺席判决，自送达之日起经过月数。"] },
   fun f =>
     (((((f.serviceCompleted.and
        f.foreignStateFailsToAppearWithinDesignatedPeriod).and
        f.courtExOfficioAscertainsJurisdictionalImmunity).and
        f.foreignStateDoesNotEnjoyJurisdictionalImmunity).and
        f.courtMayEnterDefaultJudgment).and
        (FactStatus.ofBool (decide (6 ≤ f.monthsAfterService))))⟩

theorem art18_default_judgment_iff (f : DefaultJudgmentFacts) :
    art18DefaultJudgment.expected f = .established ↔
      (f.serviceCompleted = .established ∧
        f.foreignStateFailsToAppearWithinDesignatedPeriod = .established ∧
        f.courtExOfficioAscertainsJurisdictionalImmunity = .established ∧
        f.foreignStateDoesNotEnjoyJurisdictionalImmunity = .established ∧
        f.courtMayEnterDefaultJudgment = .established ∧
        6 ≤ f.monthsAfterService) := by
  have hb (b : Bool) : FactStatus.ofBool b = .established ↔ b = true := by
    cases b <;> decide
  have ht : (decide (6 ≤ f.monthsAfterService) = true) ↔ 6 ≤ f.monthsAfterService := by simp
  simp only [art18DefaultJudgment, FactStatus.and_eq_established_iff, hb, ht, and_assoc]

theorem art18_default_judgment_negated_iff (f : DefaultJudgmentFacts) :
    art18DefaultJudgment.expected f = .negated ↔
      (f.serviceCompleted = .negated ∨
        f.foreignStateFailsToAppearWithinDesignatedPeriod = .negated ∨
        f.courtExOfficioAscertainsJurisdictionalImmunity = .negated ∨
        f.foreignStateDoesNotEnjoyJurisdictionalImmunity = .negated ∨
        f.courtMayEnterDefaultJudgment = .negated ∨
        f.monthsAfterService < 6) := by
  have hbn (b : Bool) : FactStatus.ofBool b = .negated ↔ b = false := by
    cases b <;> decide
  have ht : (decide (6 ≤ f.monthsAfterService) = false) ↔ f.monthsAfterService < 6 := by simp
  simp only [art18DefaultJudgment, FactStatus.and_eq_negated_iff, hbn, ht, or_assoc]

theorem art18_default_judgment_edges :
    art18DefaultJudgment.expected ⟨.established, .established, .established, .established, .established, 6⟩ = .established ∧
    art18DefaultJudgment.expected ⟨.established, .established, .established, .established, .established, 5⟩ = .negated ∧
    art18DefaultJudgment.expected ⟨.negated, .established, .established, .established, .established, 6⟩ = .negated ∧
    art18DefaultJudgment.expected ⟨.established, .established, .established, .established, .established, 7⟩ = .established ∧
    art18DefaultJudgment.expected ⟨.undetermined, .established, .established, .established, .established, 6⟩ = .undetermined := by
  decide

@[legal_model] structure DefaultJudgmentServiceFacts where
  /-- 中华人民共和国法院对外国国家作出缺席判决。 -/
  courtEntersDefaultJudgmentAgainstForeignState : FactStatus
  /-- 按照本法第十七条的规定送达。 -/
  servedPerArticle17 : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art18DefaultJudgmentService :
    LegalModel (DefaultJudgmentServiceFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "中国法院作出缺席判决 ∧ 按照本法第17条规定送达的，第18条第2款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第18条第2款两要件：缺席判决与依第17条送达的认定由外部事实或有权解释核定。"
     externalFacts := ["是否中国法院对外国国家作出缺席判决，是否按照本法第十七条的规定送达。"] },
   fun f =>
     f.courtEntersDefaultJudgmentAgainstForeignState.and f.servedPerArticle17⟩

theorem art18_default_judgment_service_iff (f : DefaultJudgmentServiceFacts) :
    art18DefaultJudgmentService.expected f = .established ↔
      (f.courtEntersDefaultJudgmentAgainstForeignState = .established ∧
        f.servedPerArticle17 = .established) := by
  unfold art18DefaultJudgmentService
  simp only [FactStatus.and_eq_established_iff]

theorem art18_default_judgment_service_negated_iff (f : DefaultJudgmentServiceFacts) :
    art18DefaultJudgmentService.expected f = .negated ↔
      (f.courtEntersDefaultJudgmentAgainstForeignState = .negated ∨
        f.servedPerArticle17 = .negated) := by
  unfold art18DefaultJudgmentService
  simp only [FactStatus.and_eq_negated_iff]

theorem art18_default_judgment_service_edges :
    art18DefaultJudgmentService.expected ⟨.established, .established⟩ = .established ∧
    art18DefaultJudgmentService.expected ⟨.negated, .established⟩ = .negated ∧
    art18DefaultJudgmentService.expected ⟨.established, .negated⟩ = .negated ∧
    art18DefaultJudgmentService.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure DefaultJudgmentAppealFacts where
  /-- 外国对中国法院缺席判决提起上诉。 -/
  foreignStateAppealsDefaultJudgment : FactStatus
  /-- 自判决书送达之日起的月数。 -/
  monthsSinceJudgmentService : Nat
  deriving DecidableEq, Repr

@[legal_model] def art18DefaultJudgmentAppeal :
    LegalModel (DefaultJudgmentAppealFacts → FactStatus) :=
  ⟨{ source := paragraph3Text, methods := [.literal]
     conclusion := "外国国家对缺席判决提起上诉 ∧ 自判决书送达之日起六个月内（monthsSinceJudgmentService ≤ 6）的，第18条第3款要求成立；任一要件不成立的不成立。"
     scopeNote := "只核第18条第3款两要件：上诉行为与自判决书送达之日起六个月的认定由外部事实或有权解释核定；期限以 monthsSinceJudgmentService ≤ 6 精确表示。"
     externalFacts := ["是否外国对中国法院缺席判决提起上诉，自判决书送达之日起经过月数。"] },
   fun f =>
     f.foreignStateAppealsDefaultJudgment.and
       (FactStatus.ofBool (decide (f.monthsSinceJudgmentService ≤ 6)))⟩

theorem art18_default_judgment_appeal_iff (f : DefaultJudgmentAppealFacts) :
    art18DefaultJudgmentAppeal.expected f = .established ↔
      (f.foreignStateAppealsDefaultJudgment = .established ∧
        f.monthsSinceJudgmentService ≤ 6) := by
  have hb (b : Bool) : FactStatus.ofBool b = .established ↔ b = true := by
    cases b <;> decide
  have ht : (decide (f.monthsSinceJudgmentService ≤ 6) = true) ↔ f.monthsSinceJudgmentService ≤ 6 := by simp
  simp only [art18DefaultJudgmentAppeal, FactStatus.and_eq_established_iff, hb, ht]

theorem art18_default_judgment_appeal_negated_iff (f : DefaultJudgmentAppealFacts) :
    art18DefaultJudgmentAppeal.expected f = .negated ↔
      (f.foreignStateAppealsDefaultJudgment = .negated ∨
        6 < f.monthsSinceJudgmentService) := by
  have hbn (b : Bool) : FactStatus.ofBool b = .negated ↔ b = false := by
    cases b <;> decide
  have ht : (decide (f.monthsSinceJudgmentService ≤ 6) = false) ↔ 6 < f.monthsSinceJudgmentService := by simp
  simp only [art18DefaultJudgmentAppeal, FactStatus.and_eq_negated_iff, hbn, ht]

theorem art18_default_judgment_appeal_edges :
    art18DefaultJudgmentAppeal.expected ⟨.established, 6⟩ = .established ∧
    art18DefaultJudgmentAppeal.expected ⟨.established, 7⟩ = .negated ∧
    art18DefaultJudgmentAppeal.expected ⟨.negated, 6⟩ = .negated ∧
    art18DefaultJudgmentAppeal.expected ⟨.undetermined, 6⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art18DefaultJudgment.reading.source.provision.article.base,
        art18DefaultJudgment.reading.source.provision.paragraph),
     (art18DefaultJudgmentService.reading.source.provision.article.base,
        art18DefaultJudgmentService.reading.source.provision.paragraph),
     (art18DefaultJudgmentAppeal.reading.source.provision.article.base,
        art18DefaultJudgmentAppeal.reading.source.provision.paragraph)] =
      [(18, "1"), (18, "2"), (18, "3")] := rfl

end CnLaw.Semantics.Constitutional.Immunity.DefaultJudgmentAndAppeal
