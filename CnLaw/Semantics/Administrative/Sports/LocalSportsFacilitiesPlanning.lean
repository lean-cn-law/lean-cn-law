import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第八十一条：地方统筹配置体育场地设施

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第八十一条：

县级以上地方人民政府应当按照国家有关规定，根据本行政区域经济社会发展水平、人口结构、环境条件以及体育事业发展需要，统筹兼顾，优化配置各级各类体育场地设施，优先保障全民健身体育场地设施的建设和配置。

本模块核验第81条：县级以上地方人民政府按照国家有关规定 ∧ 根据本行政区域经济社会发展水平、人口结构、环境条件以及体育事业发展需要 ∧ 统筹兼顾 ∧ 优化配置各级各类体育场地设施 ∧ 优先保障全民健身体育场地设施的建设和配置 → 第81条要求成立。
各项因素的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.LocalSportsFacilitiesPlanning

open CnLaw CnLaw.Organization

@[legal_model] structure LocalSportsFacilitiesPlanningFacts where
  /-- 县级以上地方人民政府按照国家有关规定。 -/
  countyLevelOrAboveGovernmentPerStateRules : FactStatus
  /-- 根据本行政区域经济社会发展水平、人口结构、环境条件以及体育事业发展需要。 -/
  basedOnRegionalSocioeconomicPopulationEnvironmentAndSportsNeeds : FactStatus
  /-- 统筹兼顾。 -/
  overallPlanningAndBalance : FactStatus
  /-- 优化配置各级各类体育场地设施。 -/
  optimizesAllocationOfSportsVenuesAndFacilities : FactStatus
  /-- 优先保障全民健身体育场地设施的建设和配置。 -/
  prioritizesNationalFitnessVenueConstructionAndAllocation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art81LocalSportsFacilitiesPlanning :
    LegalModel (LocalSportsFacilitiesPlanningFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 81 "1"
       "县级以上地方人民政府应当按照国家有关规定，根据本行政区域经济社会发展水平、人口结构、环境条件以及体育事业发展需要，统筹兼顾，优化配置各级各类体育场地设施，优先保障全民健身体育场地设施的建设和配置。"
     methods := [.literal]
     conclusion := "县级以上地方政府按照国家规定 ∧ 根据经济社会人口环境与体育需要 ∧ 统筹兼顾 ∧ 优化配置各级各类场地设施 ∧ 优先保障全民健身场地建设和配置的，第81条要求成立；五要件之一不成立的不成立。"
     scopeNote := "只核第81条五要件：各级规划因素、统筹优化与优先保障的认定由外部事实或有权解释核定。"
     externalFacts := ["是否县级以上地方人民政府按照国家有关规定，是否根据本行政区域经济社会发展水平、人口结构、环境条件以及体育事业发展需要，是否统筹兼顾，是否优化配置各级各类体育场地设施，是否优先保障全民健身体育场地设施的建设和配置。"] },
   fun f =>
     (((f.countyLevelOrAboveGovernmentPerStateRules.and
        f.basedOnRegionalSocioeconomicPopulationEnvironmentAndSportsNeeds).and
        f.overallPlanningAndBalance).and
        f.optimizesAllocationOfSportsVenuesAndFacilities).and
        f.prioritizesNationalFitnessVenueConstructionAndAllocation⟩

theorem art81_local_sports_facilities_planning_iff (f : LocalSportsFacilitiesPlanningFacts) :
    art81LocalSportsFacilitiesPlanning.expected f = .established ↔
      (f.countyLevelOrAboveGovernmentPerStateRules = .established ∧
        f.basedOnRegionalSocioeconomicPopulationEnvironmentAndSportsNeeds = .established ∧
        f.overallPlanningAndBalance = .established ∧
        f.optimizesAllocationOfSportsVenuesAndFacilities = .established ∧
        f.prioritizesNationalFitnessVenueConstructionAndAllocation = .established) := by
  unfold art81LocalSportsFacilitiesPlanning
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art81_local_sports_facilities_planning_negated_iff (f : LocalSportsFacilitiesPlanningFacts) :
    art81LocalSportsFacilitiesPlanning.expected f = .negated ↔
      (f.countyLevelOrAboveGovernmentPerStateRules = .negated ∨
        f.basedOnRegionalSocioeconomicPopulationEnvironmentAndSportsNeeds = .negated ∨
        f.overallPlanningAndBalance = .negated ∨
        f.optimizesAllocationOfSportsVenuesAndFacilities = .negated ∨
        f.prioritizesNationalFitnessVenueConstructionAndAllocation = .negated) := by
  unfold art81LocalSportsFacilitiesPlanning
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art81_local_sports_facilities_planning_edges :
    art81LocalSportsFacilitiesPlanning.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art81LocalSportsFacilitiesPlanning.expected ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art81LocalSportsFacilitiesPlanning.expected ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art81LocalSportsFacilitiesPlanning.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art81LocalSportsFacilitiesPlanning.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art81LocalSportsFacilitiesPlanning.expected ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art81LocalSportsFacilitiesPlanning.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art81LocalSportsFacilitiesPlanning.reading.source.provision.article.base,
        art81LocalSportsFacilitiesPlanning.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(81, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.LocalSportsFacilitiesPlanning
