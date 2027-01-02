import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第五十九条：没收财产的范围与禁止

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第五十九条：

第一款：没收财产是没收犯罪分子个人所有财产的一部或者全部。没收全部财产的，应当对犯罪分子个人及其扶养的家属保留必需的生活费用。

第二款：在判处没收财产的时候，不得没收属于犯罪分子家属所有或者应有的财产。

本模块按「没收范围 → 保留必需生活费用 → 禁止没收家属财产」核验第59条：
没收财产范围要件为“没收犯罪分子个人所有财产的一部 ∨ 没收犯罪分子个人所有财产的全部”；
没收全部财产的，对犯罪分子个人及其扶养的家属保留必需的生活费用（模型以“没收全部财产 ∧ 未保留必需生活费用”为违反保留义务的要件）；
在判处没收财产的时候，不得没收属于犯罪分子家属所有或者应有的财产（模型以“判处没收财产 ∧ 没收家属所有或者应有的财产”为违反禁止性规定的要件）。
第60条以没收财产偿还正当债务的规定、没收财产的执行程序不在本模型。

本模块不认定立法缺陷。“个人所有财产”“一部或者全部”“必需的生活费用”“扶养的家属”“家属所有或者应有的财产”的认定、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalConfiscationPropertyScope

open CnLaw CnLaw.Organization

/-! ## 一、第59条第一款前段：没收财产的范围 -/

@[legal_model] structure ConfiscationScopeFacts where
  /-- 没收犯罪分子个人所有财产的一部。 -/
  confiscatesPart : FactStatus
  /-- 没收犯罪分子个人所有财产的全部。 -/
  confiscatesAll : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art59ConfiscationScope :
    LegalModel (ConfiscationScopeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 59 "1"
       "没收财产是没收犯罪分子个人所有财产的一部或者全部。"
     methods := [.literal]
     conclusion := "没收犯罪分子个人所有财产的一部 ∨ 没收犯罪分子个人所有财产的全部的，属于第59条第一款没收财产的范围；二者均不成立的不属于。"
     scopeNote := "只核第59条第一款前段没收财产的范围：“个人所有财产”“一部或者全部”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否没收犯罪分子个人所有财产的一部，是否没收犯罪分子个人所有财产的全部。"] },
   fun f => f.confiscatesPart.or f.confiscatesAll⟩

theorem art59_confiscation_scope_iff (f : ConfiscationScopeFacts) :
    art59ConfiscationScope.expected f = .established ↔
      (f.confiscatesPart = .established ∨ f.confiscatesAll = .established) := by
  unfold art59ConfiscationScope
  simp only [FactStatus.or_eq_established_iff]

theorem art59_confiscation_scope_negated_iff (f : ConfiscationScopeFacts) :
    art59ConfiscationScope.expected f = .negated ↔
      (f.confiscatesPart = .negated ∧ f.confiscatesAll = .negated) := by
  unfold art59ConfiscationScope
  simp only [FactStatus.or_eq_negated_iff]

theorem art59_confiscation_scope_edges :
    art59ConfiscationScope.expected ⟨.established, .negated⟩ = .established ∧
    art59ConfiscationScope.expected ⟨.negated, .established⟩ = .established ∧
    art59ConfiscationScope.expected ⟨.negated, .negated⟩ = .negated ∧
    art59ConfiscationScope.expected ⟨.undetermined, .negated⟩ = .undetermined ∧
    art59ConfiscationScope.expected ⟨.undetermined, .established⟩ = .established := by
  decide

/-! ## 二、第59条第一款后段：没收全部财产时保留必需生活费用 -/

@[legal_model] structure ConfiscationRetentionFacts where
  /-- 没收全部财产。 -/
  confiscatesAll : FactStatus
  /-- 未对犯罪分子个人及其扶养的家属保留必需的生活费用。 -/
  failsToRetainNecessaryLivingExpenses : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art59RetentionViolation :
    LegalModel (ConfiscationRetentionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 59 "1"
       "没收全部财产的，应当对犯罪分子个人及其扶养的家属保留必需的生活费用。"
     methods := [.literal]
     conclusion := "没收全部财产 ∧ 未对犯罪分子个人及其扶养的家属保留必需的生活费用的，违反第59条第一款后段的保留义务；二者之一不成立的不构成违反。"
     scopeNote := "只核第59条第一款后段没收全部财产时保留必需生活费用义务的违反要件：“必需的生活费用”“扶养的家属”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否没收全部财产，是否未对犯罪分子个人及其扶养的家属保留必需的生活费用。"] },
   fun f => f.confiscatesAll.and f.failsToRetainNecessaryLivingExpenses⟩

theorem art59_retention_violation_iff (f : ConfiscationRetentionFacts) :
    art59RetentionViolation.expected f = .established ↔
      f.confiscatesAll = .established ∧
        f.failsToRetainNecessaryLivingExpenses = .established := by
  unfold art59RetentionViolation
  simp only [FactStatus.and_eq_established_iff]

theorem art59_retention_violation_negated_iff (f : ConfiscationRetentionFacts) :
    art59RetentionViolation.expected f = .negated ↔
      f.confiscatesAll = .negated ∨
        f.failsToRetainNecessaryLivingExpenses = .negated := by
  unfold art59RetentionViolation
  simp only [FactStatus.and_eq_negated_iff]

theorem art59_retention_violation_edges :
    art59RetentionViolation.expected ⟨.established, .established⟩ = .established ∧
    art59RetentionViolation.expected ⟨.negated, .established⟩ = .negated ∧
    art59RetentionViolation.expected ⟨.established, .negated⟩ = .negated ∧
    art59RetentionViolation.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 三、第59条第二款：判处没收财产时不得没收家属所有或者应有的财产 -/

@[legal_model] structure ConfiscationFamilyPropertyFacts where
  /-- 在判处没收财产的时候。 -/
  sentencesConfiscation : FactStatus
  /-- 没收属于犯罪分子家属所有或者应有的财产。 -/
  confiscatesFamilyOwnedOrDueProperty : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art59FamilyPropertyViolation :
    LegalModel (ConfiscationFamilyPropertyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 59 "2"
       "在判处没收财产的时候，不得没收属于犯罪分子家属所有或者应有的财产。"
     methods := [.literal]
     conclusion := "在判处没收财产的时候 ∧ 没收属于犯罪分子家属所有或者应有的财产的，违反第59条第二款的禁止性规定；二者之一不成立的不构成违反。"
     scopeNote := "只核第59条第二款禁止没收家属财产规定的违反要件：“家属所有或者应有的财产”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否在判处没收财产的时候，是否没收属于犯罪分子家属所有或者应有的财产。"] },
   fun f => f.sentencesConfiscation.and f.confiscatesFamilyOwnedOrDueProperty⟩

theorem art59_family_property_violation_iff (f : ConfiscationFamilyPropertyFacts) :
    art59FamilyPropertyViolation.expected f = .established ↔
      f.sentencesConfiscation = .established ∧
        f.confiscatesFamilyOwnedOrDueProperty = .established := by
  unfold art59FamilyPropertyViolation
  simp only [FactStatus.and_eq_established_iff]

theorem art59_family_property_violation_negated_iff (f : ConfiscationFamilyPropertyFacts) :
    art59FamilyPropertyViolation.expected f = .negated ↔
      f.sentencesConfiscation = .negated ∨
        f.confiscatesFamilyOwnedOrDueProperty = .negated := by
  unfold art59FamilyPropertyViolation
  simp only [FactStatus.and_eq_negated_iff]

theorem art59_family_property_violation_edges :
    art59FamilyPropertyViolation.expected ⟨.established, .established⟩ = .established ∧
    art59FamilyPropertyViolation.expected ⟨.negated, .established⟩ = .negated ∧
    art59FamilyPropertyViolation.expected ⟨.established, .negated⟩ = .negated ∧
    art59FamilyPropertyViolation.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art59ConfiscationScope.reading.source.provision.article.base,
        art59ConfiscationScope.reading.source.provision.paragraph),
      (art59RetentionViolation.reading.source.provision.article.base,
        art59RetentionViolation.reading.source.provision.paragraph),
      (art59FamilyPropertyViolation.reading.source.provision.article.base,
        art59FamilyPropertyViolation.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(59, "1"), (59, "1"), (59, "2")] := rfl

end CnLaw.Semantics.CriminalConfiscationPropertyScope
