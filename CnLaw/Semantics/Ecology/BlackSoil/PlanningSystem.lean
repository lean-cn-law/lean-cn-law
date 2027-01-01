import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国黑土地保护法》第十条：黑土地保护规划

现行《中华人民共和国黑土地保护法》（`cn_07_021`，2022-06-24 通过，2022-08-01 施行）第十条分三款：

第一款：县级以上人民政府应当将黑土地保护工作纳入国民经济和社会发展规划。

第二款：国土空间规划应当充分考虑保护黑土地及其周边生态环境，合理布局各类用途土地，以利于黑土地水蚀、风蚀等的预防和治理。

第三款：县级以上人民政府农业农村主管部门会同有关部门以调查和监测为基础、体现整体集中连片治理，编制黑土地保护规划，明确保护范围、目标任务、技术模式、保障措施等，遏制黑土地退化趋势，提升黑土地质量，改善黑土地生态环境。县级黑土地保护规划应当与国土空间规划相衔接，落实到黑土地具体地块，并向社会公布。

本模块按三款分别建模：第1款纳入规划与政府落实两项合取；第2款充分考虑、合理布局、利于预防治理三项合取；第3款规划的编制依据、治理要求、内容、目标、衔接、落地与公布共九项合取。
本模块不认定立法缺陷；规划纳入、布局、编制、衔接及公布的认定，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.BlackSoil.PlanningSystem

open CnLaw CnLaw.Organization

@[legal_model] structure Paragraph1Facts where
  /-- 黑土地保护工作纳入国民经济和社会发展规划。 -/
  blackSoilProtectionWorkIncludedInNationalEconomicAndSocialDevelopmentPlan : FactStatus
  /-- 县级以上人民政府落实规划纳入职责。 -/
  countyLevelAndAboveGovernmentsImplementPlanningInclusion : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art10Paragraph1 :
    LegalModel (Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_021", "2022-06-24"⟩ 10 "1"
       "县级以上人民政府应当将黑土地保护工作纳入国民经济和社会发展规划。"
     methods := [.literal]
     conclusion := "黑土地保护工作纳入国民经济和社会发展规划 ∧ 县级以上人民政府落实纳入 两项均成立 → 第10条第1款要求成立。"
     scopeNote := "只核第10条第1款规划纳入：县级以上人民政府职责及国民经济和社会发展规划范围由外部事实或有权解释核定。"
     externalFacts := ["黑土地保护工作是否纳入国民经济和社会发展规划", "县级以上人民政府是否落实规划纳入职责"] },
   fun f =>
     f.blackSoilProtectionWorkIncludedInNationalEconomicAndSocialDevelopmentPlan.and
       f.countyLevelAndAboveGovernmentsImplementPlanningInclusion⟩

theorem art10_paragraph1_iff (f : Paragraph1Facts) :
    art10Paragraph1.expected f = .established ↔
      (f.blackSoilProtectionWorkIncludedInNationalEconomicAndSocialDevelopmentPlan = .established ∧
        f.countyLevelAndAboveGovernmentsImplementPlanningInclusion = .established) := by
  unfold art10Paragraph1
  simp only [FactStatus.and_eq_established_iff]

theorem art10_paragraph1_negated_iff (f : Paragraph1Facts) :
    art10Paragraph1.expected f = .negated ↔
      (f.blackSoilProtectionWorkIncludedInNationalEconomicAndSocialDevelopmentPlan = .negated ∨
        f.countyLevelAndAboveGovernmentsImplementPlanningInclusion = .negated) := by
  unfold art10Paragraph1
  simp only [FactStatus.and_eq_negated_iff]

theorem art10_paragraph1_edges :
    art10Paragraph1.expected ⟨.established, .established⟩ = .established ∧
    art10Paragraph1.expected ⟨.negated, .established⟩ = .negated ∧
    art10Paragraph1.expected ⟨.established, .negated⟩ = .negated ∧
    art10Paragraph1.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Paragraph2Facts where
  /-- 国土空间规划充分考虑保护黑土地及其周边生态环境。 -/
  fullyConsidersProtectionOfBlackSoilAndSurroundingEcologicalEnvironment : FactStatus
  /-- 合理布局各类用途土地。 -/
  reasonablyLaysOutLandForVariousUses : FactStatus
  /-- 利于黑土地水蚀、风蚀等的预防和治理。 -/
  facilitatesPreventionAndGovernanceOfBlackSoilWaterAndWindErosion : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art10Paragraph2 :
    LegalModel (Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_021", "2022-06-24"⟩ 10 "2"
       "国土空间规划应当充分考虑保护黑土地及其周边生态环境，合理布局各类用途土地，以利于黑土地水蚀、风蚀等的预防和治理。"
     methods := [.literal]
     conclusion := "第10条第2款三项要求全部成立的，第2款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第10条第2款国土空间规划三项要求：充分考虑黑土地及周边生态环境、合理布局及利于水蚀风蚀预防治理的认定由外部事实或有权解释核定；“等”为不穷尽列举。"
     externalFacts := ["是否充分考虑保护黑土地及其周边生态环境", "是否合理布局各类用途土地", "是否利于黑土地水蚀、风蚀等的预防和治理"] },
   fun f =>
     (f.fullyConsidersProtectionOfBlackSoilAndSurroundingEcologicalEnvironment.and
        f.reasonablyLaysOutLandForVariousUses).and
        f.facilitatesPreventionAndGovernanceOfBlackSoilWaterAndWindErosion⟩

theorem art10_paragraph2_iff (f : Paragraph2Facts) :
    art10Paragraph2.expected f = .established ↔
      (f.fullyConsidersProtectionOfBlackSoilAndSurroundingEcologicalEnvironment = .established ∧
        f.reasonablyLaysOutLandForVariousUses = .established ∧
        f.facilitatesPreventionAndGovernanceOfBlackSoilWaterAndWindErosion = .established) := by
  unfold art10Paragraph2
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art10_paragraph2_negated_iff (f : Paragraph2Facts) :
    art10Paragraph2.expected f = .negated ↔
      (f.fullyConsidersProtectionOfBlackSoilAndSurroundingEcologicalEnvironment = .negated ∨
        f.reasonablyLaysOutLandForVariousUses = .negated ∨
        f.facilitatesPreventionAndGovernanceOfBlackSoilWaterAndWindErosion = .negated) := by
  unfold art10Paragraph2
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art10_paragraph2_edges :
    art10Paragraph2.expected ⟨.established, .established, .established⟩ = .established ∧
    art10Paragraph2.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art10Paragraph2.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art10Paragraph2.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art10Paragraph2.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Paragraph3Facts where
  /-- 县级以上农业农村主管部门会同有关部门以调查和监测为基础编制黑土地保护规划。 -/
  compilesPlanBasedOnSurveyAndMonitoringTogetherWithRelevantDepartments : FactStatus
  /-- 体现整体集中连片治理。 -/
  reflectsHolisticCentralizedAndContiguousGovernance : FactStatus
  /-- 明确保护范围、目标任务、技术模式、保障措施等。 -/
  clarifiesScopeObjectivesTasksTechnicalModelsAndSafeguardMeasures : FactStatus
  /-- 遏制黑土地退化趋势。 -/
  curbsBlackSoilDegradationTrend : FactStatus
  /-- 提升黑土地质量。 -/
  improvesBlackSoilQuality : FactStatus
  /-- 改善黑土地生态环境。 -/
  improvesBlackSoilEcologicalEnvironment : FactStatus
  /-- 县级黑土地保护规划与国土空间规划相衔接。 -/
  countyPlanLinksWithTerritorialSpatialPlanning : FactStatus
  /-- 落实到黑土地具体地块。 -/
  implementsPlanToSpecificBlackSoilPlots : FactStatus
  /-- 向社会公布。 -/
  disclosesPlanToSociety : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art10Paragraph3 :
    LegalModel (Paragraph3Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_021", "2022-06-24"⟩ 10 "3"
       "县级以上人民政府农业农村主管部门会同有关部门以调查和监测为基础、体现整体集中连片治理，编制黑土地保护规划，明确保护范围、目标任务、技术模式、保障措施等，遏制黑土地退化趋势，提升黑土地质量，改善黑土地生态环境。县级黑土地保护规划应当与国土空间规划相衔接，落实到黑土地具体地块，并向社会公布。"
     methods := [.literal]
     conclusion := "第10条第3款九项要求全部成立的，第3款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第10条第3款规划编制、内容、目标、衔接、落地与公布九项要求：调查监测、集中连片治理、规划内容及目标认定的具体情况由外部事实或有权解释核定；“等”为不穷尽列举。"
     externalFacts := ["是否以调查和监测为基础并根据职责编制黑土地保护规划", "是否体现整体集中连片治理", "是否明确保护范围、目标任务、技术模式、保障措施等", "是否遏制黑土地退化趋势", "是否提升黑土地质量", "是否改善黑土地生态环境", "县级黑土地保护规划是否与国土空间规划相衔接", "是否落实到黑土地具体地块", "是否向社会公布"] },
   fun f =>
     (((f.compilesPlanBasedOnSurveyAndMonitoringTogetherWithRelevantDepartments.and
        f.reflectsHolisticCentralizedAndContiguousGovernance).and
        (f.clarifiesScopeObjectivesTasksTechnicalModelsAndSafeguardMeasures.and
          f.curbsBlackSoilDegradationTrend)).and
        ((f.improvesBlackSoilQuality.and
          f.improvesBlackSoilEcologicalEnvironment).and
          (f.countyPlanLinksWithTerritorialSpatialPlanning.and
            (f.implementsPlanToSpecificBlackSoilPlots.and
              f.disclosesPlanToSociety))))⟩

theorem art10_paragraph3_iff (f : Paragraph3Facts) :
    art10Paragraph3.expected f = .established ↔
      (f.compilesPlanBasedOnSurveyAndMonitoringTogetherWithRelevantDepartments = .established ∧
        f.reflectsHolisticCentralizedAndContiguousGovernance = .established ∧
        f.clarifiesScopeObjectivesTasksTechnicalModelsAndSafeguardMeasures = .established ∧
        f.curbsBlackSoilDegradationTrend = .established ∧
        f.improvesBlackSoilQuality = .established ∧
        f.improvesBlackSoilEcologicalEnvironment = .established ∧
        f.countyPlanLinksWithTerritorialSpatialPlanning = .established ∧
        f.implementsPlanToSpecificBlackSoilPlots = .established ∧
        f.disclosesPlanToSociety = .established) := by
  unfold art10Paragraph3
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art10_paragraph3_negated_iff (f : Paragraph3Facts) :
    art10Paragraph3.expected f = .negated ↔
      (f.compilesPlanBasedOnSurveyAndMonitoringTogetherWithRelevantDepartments = .negated ∨
        f.reflectsHolisticCentralizedAndContiguousGovernance = .negated ∨
        f.clarifiesScopeObjectivesTasksTechnicalModelsAndSafeguardMeasures = .negated ∨
        f.curbsBlackSoilDegradationTrend = .negated ∨
        f.improvesBlackSoilQuality = .negated ∨
        f.improvesBlackSoilEcologicalEnvironment = .negated ∨
        f.countyPlanLinksWithTerritorialSpatialPlanning = .negated ∨
        f.implementsPlanToSpecificBlackSoilPlots = .negated ∨
        f.disclosesPlanToSociety = .negated) := by
  unfold art10Paragraph3
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art10_paragraph3_edges :
    art10Paragraph3.expected ⟨.established, .established, .established, .established, .established, .established, .established, .established, .established⟩ = .established ∧
    art10Paragraph3.expected ⟨.negated, .established, .established, .established, .established, .established, .established, .established, .established⟩ = .negated ∧
    art10Paragraph3.expected ⟨.established, .negated, .established, .established, .established, .established, .established, .established, .established⟩ = .negated ∧
    art10Paragraph3.expected ⟨.established, .established, .negated, .established, .established, .established, .established, .established, .established⟩ = .negated ∧
    art10Paragraph3.expected ⟨.established, .established, .established, .negated, .established, .established, .established, .established, .established⟩ = .negated ∧
    art10Paragraph3.expected ⟨.established, .established, .established, .established, .negated, .established, .established, .established, .established⟩ = .negated ∧
    art10Paragraph3.expected ⟨.established, .established, .established, .established, .established, .negated, .established, .established, .established⟩ = .negated ∧
    art10Paragraph3.expected ⟨.established, .established, .established, .established, .established, .established, .negated, .established, .established⟩ = .negated ∧
    art10Paragraph3.expected ⟨.established, .established, .established, .established, .established, .established, .established, .negated, .established⟩ = .negated ∧
    art10Paragraph3.expected ⟨.established, .established, .established, .established, .established, .established, .established, .established, .negated⟩ = .negated ∧
    art10Paragraph3.expected ⟨.undetermined, .established, .established, .established, .established, .established, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art10Paragraph1.reading.source.provision.article.base,
        art10Paragraph1.reading.source.provision.paragraph),
     (art10Paragraph2.reading.source.provision.article.base,
        art10Paragraph2.reading.source.provision.paragraph),
     (art10Paragraph3.reading.source.provision.article.base,
        art10Paragraph3.reading.source.provision.paragraph)] =
      [(10, "1"), (10, "2"), (10, "3")] := rfl

end CnLaw.Semantics.BlackSoil.PlanningSystem
