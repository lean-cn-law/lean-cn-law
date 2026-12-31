import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国保险法》第二十六条：保险金请求的诉讼时效期间

现行《中华人民共和国保险法》（`cn_03_010`，2015-04-24 修正并施行）第二十六条：

人寿保险以外的其他保险的被保险人或者受益人，向保险人请求赔偿或者给付保险金的诉讼时效期间为二年，自其知道或者应当知道保险事故发生之日起计算。

人寿保险的被保险人或者受益人向保险人请求给付保险金的诉讼时效期间为五年，自其知道或者应当知道保险事故发生之日起计算。

本模块分款核验第26条：
- 第1款：人寿保险以外的其他保险 ∧ 被保险人或者受益人 ∧ 自其知道或者应当知道保险事故发生之日起未超过二年（`years ≤ 2`）→ 第1款要求成立。
- 第2款：人寿保险 ∧ 被保险人或者受益人 ∧ 自其知道或者应当知道保险事故发生之日起未超过五年（`years ≤ 5`）→ 第2款要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CivilCommercial.Insurance.ClaimLimitationPeriods

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 26, "1"⟩
  quotation := "人寿保险以外的其他保险的被保险人或者受益人，向保险人请求赔偿或者给付保险金的诉讼时效期间为二年，自其知道或者应当知道保险事故发生之日起计算。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 26, "2"⟩
  quotation := "人寿保险的被保险人或者受益人向保险人请求给付保险金的诉讼时效期间为五年，自其知道或者应当知道保险事故发生之日起计算。"

@[legal_model] structure NonLifeLimitationFacts where
  /-- 属于人寿保险以外的其他保险。 -/
  belongsToNonLifeInsurance : FactStatus
  /-- 被保险人或者受益人向保险人请求赔偿或者给付保险金。 -/
  insuredOrBeneficiaryClaims : FactStatus
  /-- 自其知道或者应当知道保险事故发生之日起已届满的年数（精确整数）。 -/
  yearsSinceKnowingAccident : Nat
  deriving DecidableEq, Repr

@[legal_model] def art26NonLifeLimitation :
    LegalModel (NonLifeLimitationFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "人寿保险以外的其他保险 ∧ 被保险人或者受益人请求 ∧ 自知道或者应当知道保险事故发生之日起未超过二年（yearsSinceKnowingAccident ≤ 2）的，第26条第1款二年诉讼时效要求成立；否则不成立。"
     scopeNote := "只核第26条第1款：险种、请求主体及起算事实的认定由外部事实或有权解释核定；期间以精确整数年数表达。"
     externalFacts := ["是否属于人寿保险以外的其他保险，是否由被保险人或者受益人请求，自知道或者应当知道保险事故发生之日起已届满几年。"] },
   fun f =>
     (f.belongsToNonLifeInsurance.and f.insuredOrBeneficiaryClaims).and
       (FactStatus.ofBool (decide (f.yearsSinceKnowingAccident ≤ 2)))⟩

theorem art26_non_life_limitation_iff (f : NonLifeLimitationFacts) :
    art26NonLifeLimitation.expected f = .established ↔
      (f.belongsToNonLifeInsurance = .established ∧
        f.insuredOrBeneficiaryClaims = .established ∧
        f.yearsSinceKnowingAccident ≤ 2) := by
  unfold art26NonLifeLimitation
  by_cases h : f.yearsSinceKnowingAccident ≤ 2 <;>
    simp [FactStatus.and_eq_established_iff, FactStatus.ofBool, h] <;>
    grind

theorem art26_non_life_limitation_negated_iff (f : NonLifeLimitationFacts) :
    art26NonLifeLimitation.expected f = .negated ↔
      (f.belongsToNonLifeInsurance = .negated ∨
        f.insuredOrBeneficiaryClaims = .negated ∨
        ¬ f.yearsSinceKnowingAccident ≤ 2) := by
  unfold art26NonLifeLimitation
  by_cases h : f.yearsSinceKnowingAccident ≤ 2 <;>
    simp [FactStatus.and_eq_negated_iff, FactStatus.ofBool, h] <;>
    grind

theorem art26_non_life_limitation_edges :
    art26NonLifeLimitation.expected ⟨.established, .established, 2⟩ = .established ∧
    art26NonLifeLimitation.expected ⟨.established, .established, 3⟩ = .negated ∧
    art26NonLifeLimitation.expected ⟨.negated, .established, 1⟩ = .negated ∧
    art26NonLifeLimitation.expected ⟨.established, .negated, 1⟩ = .negated ∧
    art26NonLifeLimitation.expected ⟨.undetermined, .established, 2⟩ = .undetermined := by
  decide

@[legal_model] structure LifeLimitationFacts where
  /-- 属于人寿保险。 -/
  belongsToLifeInsurance : FactStatus
  /-- 被保险人或者受益人向保险人请求给付保险金。 -/
  insuredOrBeneficiaryClaims : FactStatus
  /-- 自其知道或者应当知道保险事故发生之日起已届满的年数（精确整数）。 -/
  yearsSinceKnowingAccident : Nat
  deriving DecidableEq, Repr

@[legal_model] def art26LifeLimitation :
    LegalModel (LifeLimitationFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "人寿保险 ∧ 被保险人或者受益人请求给付保险金 ∧ 自知道或者应当知道保险事故发生之日起未超过五年（yearsSinceKnowingAccident ≤ 5）的，第26条第2款五年诉讼时效要求成立；否则不成立。"
     scopeNote := "只核第26条第2款：险种、请求主体及起算事实的认定由外部事实或有权解释核定；期间以精确整数年数表达。"
     externalFacts := ["是否属于人寿保险，是否由被保险人或者受益人请求给付保险金，自知道或者应当知道保险事故发生之日起已届满几年。"] },
   fun f =>
     (f.belongsToLifeInsurance.and f.insuredOrBeneficiaryClaims).and
       (FactStatus.ofBool (decide (f.yearsSinceKnowingAccident ≤ 5)))⟩

theorem art26_life_limitation_iff (f : LifeLimitationFacts) :
    art26LifeLimitation.expected f = .established ↔
      (f.belongsToLifeInsurance = .established ∧
        f.insuredOrBeneficiaryClaims = .established ∧
        f.yearsSinceKnowingAccident ≤ 5) := by
  unfold art26LifeLimitation
  by_cases h : f.yearsSinceKnowingAccident ≤ 5 <;>
    simp [FactStatus.and_eq_established_iff, FactStatus.ofBool, h] <;>
    grind

theorem art26_life_limitation_negated_iff (f : LifeLimitationFacts) :
    art26LifeLimitation.expected f = .negated ↔
      (f.belongsToLifeInsurance = .negated ∨
        f.insuredOrBeneficiaryClaims = .negated ∨
        ¬ f.yearsSinceKnowingAccident ≤ 5) := by
  unfold art26LifeLimitation
  by_cases h : f.yearsSinceKnowingAccident ≤ 5 <;>
    simp [FactStatus.and_eq_negated_iff, FactStatus.ofBool, h] <;>
    grind

theorem art26_life_limitation_edges :
    art26LifeLimitation.expected ⟨.established, .established, 5⟩ = .established ∧
    art26LifeLimitation.expected ⟨.established, .established, 6⟩ = .negated ∧
    art26LifeLimitation.expected ⟨.negated, .established, 1⟩ = .negated ∧
    art26LifeLimitation.expected ⟨.established, .negated, 1⟩ = .negated ∧
    art26LifeLimitation.expected ⟨.undetermined, .established, 5⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art26NonLifeLimitation.reading.source.provision.article.base,
        art26NonLifeLimitation.reading.source.provision.paragraph),
     (art26LifeLimitation.reading.source.provision.article.base,
        art26LifeLimitation.reading.source.provision.paragraph)] =
      [(26, "1"), (26, "2")] := rfl

end CnLaw.Semantics.CivilCommercial.Insurance.ClaimLimitationPeriods
