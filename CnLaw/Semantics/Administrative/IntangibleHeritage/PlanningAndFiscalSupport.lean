import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国非物质文化遗产法》第六条：规划纳入、财政预算与区域扶持

现行《中华人民共和国非物质文化遗产法》（`cn_04_056`，2011-02-25 通过，2011-06-01 施行）第六条：

县级以上人民政府应当将非物质文化遗产保护、保存工作纳入本级国民经济和社会发展规划，并将保护、保存经费列入本级财政预算。

国家扶持民族地区、边远地区、贫困地区的非物质文化遗产保护、保存工作。

本模块分款核验第6条：
- 第1款：县级以上人民政府 ∧ 将保护、保存工作纳入本级国民经济和社会发展规划 ∧ 将保护、保存经费列入本级财政预算 → 第1款要求成立。
- 第2款：民族地区、边远地区、贫困地区 ∧ 国家扶持其非物质文化遗产保护、保存工作 → 第2款要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.IntangibleHeritage.PlanningAndFiscalSupport

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_056", "2011-02-25", 6, "1"⟩
  quotation := "县级以上人民政府应当将非物质文化遗产保护、保存工作纳入本级国民经济和社会发展规划，并将保护、保存经费列入本级财政预算。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_056", "2011-02-25", 6, "2"⟩
  quotation := "国家扶持民族地区、边远地区、贫困地区的非物质文化遗产保护、保存工作。"

@[legal_model] structure PlanningAndBudgetFacts where
  /-- 县级以上人民政府。 -/
  countyOrAboveGovernment : FactStatus
  /-- 将非物质文化遗产保护、保存工作纳入本级国民经济和社会发展规划。 -/
  includesProtectionWorkInSocioeconomicPlan : FactStatus
  /-- 将保护、保存经费列入本级财政预算。 -/
  includesProtectionFundsInFiscalBudget : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6PlanningAndBudget :
    LegalModel (PlanningAndBudgetFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "县级以上人民政府 ∧ 将保护保存工作纳入本级国民经济和社会发展规划 ∧ 将保护保存经费列入本级财政预算的，第6条第1款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第6条第1款三要件：政府层级、规划纳入与预算列入的认定由外部事实或有权解释核定。"
     externalFacts := ["是否为县级以上人民政府，是否将非物质文化遗产保护、保存工作纳入本级国民经济和社会发展规划，是否将保护、保存经费列入本级财政预算。"] },
   fun f =>
     (f.countyOrAboveGovernment.and
        f.includesProtectionWorkInSocioeconomicPlan).and
        f.includesProtectionFundsInFiscalBudget⟩

theorem art6_planning_and_budget_iff (f : PlanningAndBudgetFacts) :
    art6PlanningAndBudget.expected f = .established ↔
      (f.countyOrAboveGovernment = .established ∧
        f.includesProtectionWorkInSocioeconomicPlan = .established ∧
        f.includesProtectionFundsInFiscalBudget = .established) := by
  unfold art6PlanningAndBudget
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art6_planning_and_budget_negated_iff (f : PlanningAndBudgetFacts) :
    art6PlanningAndBudget.expected f = .negated ↔
      (f.countyOrAboveGovernment = .negated ∨
        f.includesProtectionWorkInSocioeconomicPlan = .negated ∨
        f.includesProtectionFundsInFiscalBudget = .negated) := by
  unfold art6PlanningAndBudget
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art6_planning_and_budget_edges :
    art6PlanningAndBudget.expected ⟨.established, .established, .established⟩ = .established ∧
    art6PlanningAndBudget.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art6PlanningAndBudget.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art6PlanningAndBudget.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art6PlanningAndBudget.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure RegionalSupportFacts where
  /-- 民族地区、边远地区、贫困地区。 -/
  ethnicBorderOrPovertyRegion : FactStatus
  /-- 国家扶持其非物质文化遗产保护、保存工作。 -/
  stateSupportsProtectionAndPreservation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6RegionalSupport :
    LegalModel (RegionalSupportFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "属于民族地区、边远地区、贫困地区 ∧ 国家扶持其非物质文化遗产保护、保存工作的，第6条第2款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第6条第2款两要件：地区类别与国家扶持的认定由外部事实或有权解释核定。"
     externalFacts := ["是否属于民族地区、边远地区、贫困地区，国家是否扶持其非物质文化遗产保护、保存工作。"] },
   fun f =>
     f.ethnicBorderOrPovertyRegion.and f.stateSupportsProtectionAndPreservation⟩

theorem art6_regional_support_iff (f : RegionalSupportFacts) :
    art6RegionalSupport.expected f = .established ↔
      (f.ethnicBorderOrPovertyRegion = .established ∧
        f.stateSupportsProtectionAndPreservation = .established) := by
  unfold art6RegionalSupport
  simp only [FactStatus.and_eq_established_iff]

theorem art6_regional_support_negated_iff (f : RegionalSupportFacts) :
    art6RegionalSupport.expected f = .negated ↔
      (f.ethnicBorderOrPovertyRegion = .negated ∨
        f.stateSupportsProtectionAndPreservation = .negated) := by
  unfold art6RegionalSupport
  simp only [FactStatus.and_eq_negated_iff]

theorem art6_regional_support_edges :
    art6RegionalSupport.expected ⟨.established, .established⟩ = .established ∧
    art6RegionalSupport.expected ⟨.negated, .established⟩ = .negated ∧
    art6RegionalSupport.expected ⟨.established, .negated⟩ = .negated ∧
    art6RegionalSupport.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art6PlanningAndBudget.reading.source.provision.article.base,
        art6PlanningAndBudget.reading.source.provision.paragraph),
     (art6RegionalSupport.reading.source.provision.article.base,
        art6RegionalSupport.reading.source.provision.paragraph)] =
      [(6, "1"), (6, "2")] := rfl

end CnLaw.Semantics.Administrative.IntangibleHeritage.PlanningAndFiscalSupport
