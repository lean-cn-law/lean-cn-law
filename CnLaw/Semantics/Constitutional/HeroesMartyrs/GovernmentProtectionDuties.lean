import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国英雄烈士保护法》第四条：各级人民政府、有关部门及军队的保护职责与经费预算

现行《中华人民共和国英雄烈士保护法》（`cn_02_045`，2018-04-27 通过，2018-05-01 施行）第四条：

各级人民政府应当加强对英雄烈士的保护，将宣传、弘扬英雄烈士事迹和精神作为社会主义精神文明建设的重要内容。

县级以上人民政府负责英雄烈士保护工作的部门和其他有关部门应当依法履行职责，做好英雄烈士保护工作。

军队有关部门按照国务院、中央军事委员会的规定，做好英雄烈士保护工作。

县级以上人民政府应当将英雄烈士保护工作经费列入本级预算。

本模块分款核验第4条：
- 第1款：加强保护 ∧ 将宣传弘扬事迹精神作为精神文明建设重要内容 → 第1款要求成立。
- 第2款：县级以上负责部门和其他有关部门依法履行职责做好保护工作 → 第2款要求成立。
- 第3款：军队有关部门按国务院中央军委规定做好保护工作 → 第3款要求成立。
- 第4款：县级以上人民政府将保护工作经费列入本级预算 → 第4款要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.HeroesMartyrs.GovernmentProtectionDuties

open CnLaw CnLaw.Organization

@[legal_model] structure GovernmentProtectionFacts where
  /-- 各级人民政府加强对英雄烈士的保护。 -/
  governmentsStrengthenProtectionOfHeroesAndMartyrs : FactStatus
  /-- 将宣传、弘扬英雄烈士事迹和精神作为社会主义精神文明建设的重要内容。 -/
  includesPublicityAndPromotionInSpiritualCivilization : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art4GovernmentProtection :
    LegalModel (GovernmentProtectionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-04-27"⟩ 4 "1"
       "各级人民政府应当加强对英雄烈士的保护，将宣传、弘扬英雄烈士事迹和精神作为社会主义精神文明建设的重要内容。"
     methods := [.literal]
     conclusion := "各级人民政府加强保护 ∧ 将宣传弘扬英雄烈士事迹精神作为精神文明建设重要内容的，第4条第1款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第4条第1款两要件：加强保护及精神文明建设重要内容的认定由外部事实或有权解释核定。"
     externalFacts := ["各级人民政府是否加强对英雄烈士的保护", "是否将宣传、弘扬英雄烈士事迹和精神作为社会主义精神文明建设的重要内容"] },
   fun f =>
     f.governmentsStrengthenProtectionOfHeroesAndMartyrs.and
       f.includesPublicityAndPromotionInSpiritualCivilization⟩

theorem art4_government_protection_iff (f : GovernmentProtectionFacts) :
    art4GovernmentProtection.expected f = .established ↔
      (f.governmentsStrengthenProtectionOfHeroesAndMartyrs = .established ∧
        f.includesPublicityAndPromotionInSpiritualCivilization = .established) := by
  unfold art4GovernmentProtection
  simp only [FactStatus.and_eq_established_iff]

theorem art4_government_protection_negated_iff (f : GovernmentProtectionFacts) :
    art4GovernmentProtection.expected f = .negated ↔
      (f.governmentsStrengthenProtectionOfHeroesAndMartyrs = .negated ∨
        f.includesPublicityAndPromotionInSpiritualCivilization = .negated) := by
  unfold art4GovernmentProtection
  simp only [FactStatus.and_eq_negated_iff]

theorem art4_government_protection_edges :
    art4GovernmentProtection.expected ⟨.established, .established⟩ = .established ∧
    art4GovernmentProtection.expected ⟨.negated, .established⟩ = .negated ∧
    art4GovernmentProtection.expected ⟨.established, .negated⟩ = .negated ∧
    art4GovernmentProtection.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure DepartmentDutiesFacts where
  /-- 县级以上人民政府负责英雄烈士保护工作的部门和其他有关部门依法履行职责，做好英雄烈士保护工作。 -/
  countyAndAboveDepartmentsPerformProtectionDutiesAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art4DepartmentDuties :
    LegalModel (DepartmentDutiesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-04-27"⟩ 4 "2"
       "县级以上人民政府负责英雄烈士保护工作的部门和其他有关部门应当依法履行职责，做好英雄烈士保护工作。"
     methods := [.literal]
     conclusion := "县级以上人民政府负责部门和有关部门依法履行职责做好保护工作的，第4条第2款要求成立；否则不成立。"
     scopeNote := "只核第4条第2款：负责部门和其他有关部门依法履职及做好保护工作的认定由外部事实或有权解释核定。"
     externalFacts := ["县级以上人民政府负责英雄烈士保护工作的部门和其他有关部门是否依法履行职责，做好英雄烈士保护工作"] },
   fun f => f.countyAndAboveDepartmentsPerformProtectionDutiesAccordingToLaw⟩

theorem art4_department_duties_iff (f : DepartmentDutiesFacts) :
    art4DepartmentDuties.expected f = .established ↔
      f.countyAndAboveDepartmentsPerformProtectionDutiesAccordingToLaw = .established := by
  unfold art4DepartmentDuties
  rfl

theorem art4_department_duties_negated_iff (f : DepartmentDutiesFacts) :
    art4DepartmentDuties.expected f = .negated ↔
      f.countyAndAboveDepartmentsPerformProtectionDutiesAccordingToLaw = .negated := by
  unfold art4DepartmentDuties
  rfl

theorem art4_department_duties_edges :
    art4DepartmentDuties.expected ⟨.established⟩ = .established ∧
    art4DepartmentDuties.expected ⟨.negated⟩ = .negated ∧
    art4DepartmentDuties.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure MilitaryDutiesFacts where
  /-- 军队有关部门按照国务院、中央军事委员会的规定，做好英雄烈士保护工作。 -/
  militaryDepartmentsDoProtectionWorkPerStateCouncilAndCMCRegulations : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art4MilitaryDuties :
    LegalModel (MilitaryDutiesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-04-27"⟩ 4 "3"
       "军队有关部门按照国务院、中央军事委员会的规定，做好英雄烈士保护工作。"
     methods := [.literal]
     conclusion := "军队有关部门按照国务院、中央军委规定做好保护工作的，第4条第3款要求成立；否则不成立。"
     scopeNote := "只核第4条第3款：军队有关部门按国务院中央军委规定做好保护工作的认定由外部事实或有权解释核定。"
     externalFacts := ["军队有关部门是否按照国务院、中央军事委员会的规定做好英雄烈士保护工作"] },
   fun f => f.militaryDepartmentsDoProtectionWorkPerStateCouncilAndCMCRegulations⟩

theorem art4_military_duties_iff (f : MilitaryDutiesFacts) :
    art4MilitaryDuties.expected f = .established ↔
      f.militaryDepartmentsDoProtectionWorkPerStateCouncilAndCMCRegulations = .established := by
  unfold art4MilitaryDuties
  rfl

theorem art4_military_duties_negated_iff (f : MilitaryDutiesFacts) :
    art4MilitaryDuties.expected f = .negated ↔
      f.militaryDepartmentsDoProtectionWorkPerStateCouncilAndCMCRegulations = .negated := by
  unfold art4MilitaryDuties
  rfl

theorem art4_military_duties_edges :
    art4MilitaryDuties.expected ⟨.established⟩ = .established ∧
    art4MilitaryDuties.expected ⟨.negated⟩ = .negated ∧
    art4MilitaryDuties.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure BudgetFacts where
  /-- 县级以上人民政府将英雄烈士保护工作经费列入本级预算。 -/
  countyAndAboveGovernmentsIncludeProtectionFundingInBudget : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art4Budget :
    LegalModel (BudgetFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-04-27"⟩ 4 "4"
       "县级以上人民政府应当将英雄烈士保护工作经费列入本级预算。"
     methods := [.literal]
     conclusion := "县级以上人民政府将英雄烈士保护工作经费列入本级预算的，第4条第4款要求成立；否则不成立。"
     scopeNote := "只核第4条第4款：县级以上政府将保护工作经费列入本级预算的认定由外部事实或有权解释核定。"
     externalFacts := ["县级以上人民政府是否将英雄烈士保护工作经费列入本级预算"] },
   fun f => f.countyAndAboveGovernmentsIncludeProtectionFundingInBudget⟩

theorem art4_budget_iff (f : BudgetFacts) :
    art4Budget.expected f = .established ↔
      f.countyAndAboveGovernmentsIncludeProtectionFundingInBudget = .established := by
  unfold art4Budget
  rfl

theorem art4_budget_negated_iff (f : BudgetFacts) :
    art4Budget.expected f = .negated ↔
      f.countyAndAboveGovernmentsIncludeProtectionFundingInBudget = .negated := by
  unfold art4Budget
  rfl

theorem art4_budget_edges :
    art4Budget.expected ⟨.established⟩ = .established ∧
    art4Budget.expected ⟨.negated⟩ = .negated ∧
    art4Budget.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art4GovernmentProtection.reading.source.provision.article.base,
        art4GovernmentProtection.reading.source.provision.paragraph),
     (art4DepartmentDuties.reading.source.provision.article.base,
        art4DepartmentDuties.reading.source.provision.paragraph),
     (art4MilitaryDuties.reading.source.provision.article.base,
        art4MilitaryDuties.reading.source.provision.paragraph),
     (art4Budget.reading.source.provision.article.base,
        art4Budget.reading.source.provision.paragraph)] =
      [(4, "1"), (4, "2"), (4, "3"), (4, "4")] := rfl

end CnLaw.Semantics.Constitutional.HeroesMartyrs.GovernmentProtectionDuties
