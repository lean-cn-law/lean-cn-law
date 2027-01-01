import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国黑土地保护法》第三条：黑土地保护政策与目标

现行《中华人民共和国黑土地保护法》（`cn_07_021`，2022-06-24 通过，2022-08-01 施行）第三条：

国家实行科学、有效的黑土地保护政策，保障黑土地保护财政投入，综合采取工程、农艺、农机、生物等措施，保护黑土地的优良生产能力，确保黑土地总量不减少、功能不退化、质量有提升、产能可持续。

本模块核验第3条八项要求：科学有效政策、财政投入保障、四项综合措施、保护优良生产能力、总量不减少、功能不退化、质量有提升、产能可持续。
本模块不认定立法缺陷；政策、投入、措施及四项目标达成的认定，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.BlackSoil.PolicyAndObjectives

open CnLaw CnLaw.Organization

@[legal_model] structure Art3Facts where
  /-- 实行科学、有效的黑土地保护政策。 -/
  implementsScientificAndEffectiveBlackSoilProtectionPolicy : FactStatus
  /-- 保障黑土地保护财政投入。 -/
  guaranteesFinancialInvestmentInBlackSoilProtection : FactStatus
  /-- 综合采取工程、农艺、农机、生物等措施。 -/
  comprehensivelyAdoptsEngineeringAgronomicAgriculturalMachineryAndBiologicalMeasures : FactStatus
  /-- 保护黑土地的优良生产能力。 -/
  protectsExcellentBlackSoilProductionCapacity : FactStatus
  /-- 确保黑土地总量不减少。 -/
  ensuresTotalBlackSoilQuantityDoesNotDecrease : FactStatus
  /-- 确保功能不退化。 -/
  ensuresBlackSoilFunctionsDoNotDegrade : FactStatus
  /-- 确保质量有提升。 -/
  ensuresBlackSoilQualityImproves : FactStatus
  /-- 确保产能可持续。 -/
  ensuresBlackSoilProductionCapacityIsSustainable : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art3 :
    LegalModel (Art3Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_021", "2022-06-24"⟩ 3 "1"
       "国家实行科学、有效的黑土地保护政策，保障黑土地保护财政投入，综合采取工程、农艺、农机、生物等措施，保护黑土地的优良生产能力，确保黑土地总量不减少、功能不退化、质量有提升、产能可持续。"
     methods := [.literal]
     conclusion := "第3条八项要求全部成立的，第3条要求成立；任一项不成立的不成立。"
     scopeNote := "只核第3条八项要求：政策科学性有效性、财政投入、工程农艺农机生物措施、生产能力及总量功能质量产能目标的认定由外部事实或有权解释核定。"
     externalFacts := ["是否实行科学、有效的黑土地保护政策", "是否保障黑土地保护财政投入", "是否综合采取工程、农艺、农机、生物等措施", "是否保护黑土地的优良生产能力", "是否确保黑土地总量不减少", "是否确保功能不退化", "是否确保质量有提升", "是否确保产能可持续"] },
   fun f =>
     (((f.implementsScientificAndEffectiveBlackSoilProtectionPolicy.and
        f.guaranteesFinancialInvestmentInBlackSoilProtection).and
        (f.comprehensivelyAdoptsEngineeringAgronomicAgriculturalMachineryAndBiologicalMeasures.and
          f.protectsExcellentBlackSoilProductionCapacity)).and
        ((f.ensuresTotalBlackSoilQuantityDoesNotDecrease.and
          f.ensuresBlackSoilFunctionsDoNotDegrade).and
          (f.ensuresBlackSoilQualityImproves.and
            f.ensuresBlackSoilProductionCapacityIsSustainable)))⟩

theorem art3_iff (f : Art3Facts) :
    art3.expected f = .established ↔
      (f.implementsScientificAndEffectiveBlackSoilProtectionPolicy = .established ∧
        f.guaranteesFinancialInvestmentInBlackSoilProtection = .established ∧
        f.comprehensivelyAdoptsEngineeringAgronomicAgriculturalMachineryAndBiologicalMeasures = .established ∧
        f.protectsExcellentBlackSoilProductionCapacity = .established ∧
        f.ensuresTotalBlackSoilQuantityDoesNotDecrease = .established ∧
        f.ensuresBlackSoilFunctionsDoNotDegrade = .established ∧
        f.ensuresBlackSoilQualityImproves = .established ∧
        f.ensuresBlackSoilProductionCapacityIsSustainable = .established) := by
  unfold art3
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art3_negated_iff (f : Art3Facts) :
    art3.expected f = .negated ↔
      (f.implementsScientificAndEffectiveBlackSoilProtectionPolicy = .negated ∨
        f.guaranteesFinancialInvestmentInBlackSoilProtection = .negated ∨
        f.comprehensivelyAdoptsEngineeringAgronomicAgriculturalMachineryAndBiologicalMeasures = .negated ∨
        f.protectsExcellentBlackSoilProductionCapacity = .negated ∨
        f.ensuresTotalBlackSoilQuantityDoesNotDecrease = .negated ∨
        f.ensuresBlackSoilFunctionsDoNotDegrade = .negated ∨
        f.ensuresBlackSoilQualityImproves = .negated ∨
        f.ensuresBlackSoilProductionCapacityIsSustainable = .negated) := by
  unfold art3
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art3_edges :
    art3.expected ⟨.established, .established, .established, .established, .established, .established, .established, .established⟩ = .established ∧
    art3.expected ⟨.negated, .established, .established, .established, .established, .established, .established, .established⟩ = .negated ∧
    art3.expected ⟨.established, .negated, .established, .established, .established, .established, .established, .established⟩ = .negated ∧
    art3.expected ⟨.established, .established, .negated, .established, .established, .established, .established, .established⟩ = .negated ∧
    art3.expected ⟨.established, .established, .established, .negated, .established, .established, .established, .established⟩ = .negated ∧
    art3.expected ⟨.established, .established, .established, .established, .negated, .established, .established, .established⟩ = .negated ∧
    art3.expected ⟨.established, .established, .established, .established, .established, .negated, .established, .established⟩ = .negated ∧
    art3.expected ⟨.established, .established, .established, .established, .established, .established, .negated, .established⟩ = .negated ∧
    art3.expected ⟨.established, .established, .established, .established, .established, .established, .established, .negated⟩ = .negated ∧
    art3.expected ⟨.undetermined, .established, .established, .established, .established, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    (art3.reading.source.provision.article.base,
      art3.reading.source.provision.paragraph) = (3, "1") := rfl

end CnLaw.Semantics.BlackSoil.PolicyAndObjectives
