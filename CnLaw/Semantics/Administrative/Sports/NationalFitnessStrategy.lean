import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第十六条：全民健身战略

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第十六条：

国家实施全民健身战略，构建全民健身公共服务体系，鼓励和支持公民参加健身活动，促进全民健身与全民健康深度融合。

本模块核验第16条：实施全民健身战略 ∧ 构建全民健身公共服务体系 ∧ 鼓励和支持公民参加健身活动 ∧ 促进全民健身与全民健康深度融合 → 第16条要求成立。
各项举措与深度融合的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.NationalFitnessStrategy

open CnLaw CnLaw.Organization

@[legal_model] structure NationalFitnessStrategyFacts where
  /-- 国家实施全民健身战略。 -/
  implementsNationalFitnessStrategy : FactStatus
  /-- 构建全民健身公共服务体系。 -/
  buildsNationalFitnessPublicServiceSystem : FactStatus
  /-- 鼓励和支持公民参加健身活动。 -/
  encouragesAndSupportsCitizensFitnessActivities : FactStatus
  /-- 促进全民健身与全民健康深度融合。 -/
  promotesDeepIntegrationOfFitnessAndHealth : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art16NationalFitnessStrategy :
    LegalModel (NationalFitnessStrategyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 16 "1"
       "国家实施全民健身战略，构建全民健身公共服务体系，鼓励和支持公民参加健身活动，促进全民健身与全民健康深度融合。"
     methods := [.literal]
     conclusion := "实施全民健身战略 ∧ 构建全民健身公共服务体系 ∧ 鼓励和支持公民参加健身活动 ∧ 促进全民健身与全民健康深度融合的，第16条要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第16条四项举措：各项举措与深度融合的认定由外部事实或有权解释核定。"
     externalFacts := ["是否实施全民健身战略，是否构建全民健身公共服务体系，是否鼓励和支持公民参加健身活动，是否促进全民健身与全民健康深度融合。"] },
   fun f =>
     ((f.implementsNationalFitnessStrategy.and
        f.buildsNationalFitnessPublicServiceSystem).and
        f.encouragesAndSupportsCitizensFitnessActivities).and
        f.promotesDeepIntegrationOfFitnessAndHealth⟩

theorem art16_national_fitness_strategy_iff (f : NationalFitnessStrategyFacts) :
    art16NationalFitnessStrategy.expected f = .established ↔
      (f.implementsNationalFitnessStrategy = .established ∧
        f.buildsNationalFitnessPublicServiceSystem = .established ∧
        f.encouragesAndSupportsCitizensFitnessActivities = .established ∧
        f.promotesDeepIntegrationOfFitnessAndHealth = .established) := by
  unfold art16NationalFitnessStrategy
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art16_national_fitness_strategy_negated_iff (f : NationalFitnessStrategyFacts) :
    art16NationalFitnessStrategy.expected f = .negated ↔
      (f.implementsNationalFitnessStrategy = .negated ∨
        f.buildsNationalFitnessPublicServiceSystem = .negated ∨
        f.encouragesAndSupportsCitizensFitnessActivities = .negated ∨
        f.promotesDeepIntegrationOfFitnessAndHealth = .negated) := by
  unfold art16NationalFitnessStrategy
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art16_national_fitness_strategy_edges :
    art16NationalFitnessStrategy.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art16NationalFitnessStrategy.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art16NationalFitnessStrategy.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art16NationalFitnessStrategy.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art16NationalFitnessStrategy.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art16NationalFitnessStrategy.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art16NationalFitnessStrategy.reading.source.provision.article.base,
        art16NationalFitnessStrategy.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(16, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.NationalFitnessStrategy
