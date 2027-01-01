import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国黑土地保护法》第二十六条：黑土地保护责任考核

现行《中华人民共和国黑土地保护法》（`cn_07_021`，2022-06-24 通过，2022-08-01 施行）第二十六条：

国务院对四省区人民政府黑土地保护责任落实情况进行考核，将黑土地保护情况纳入耕地保护责任目标。

本模块核验第26条两项要求：国务院对四省区人民政府黑土地保护责任落实情况进行考核；将黑土地保护情况纳入耕地保护责任目标。
本模块不认定立法缺陷；考核结果、责任落实及耕地保护责任目标的内容，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.BlackSoil.AccountabilityAssessment

open CnLaw CnLaw.Organization

@[legal_model] structure Art26Facts where
  /-- 国务院对四省区人民政府黑土地保护责任落实情况进行考核。 -/
  stateCouncilAssessesImplementationOfBlackSoilProtectionResponsibilitiesByFourProvincialGovernments : FactStatus
  /-- 将黑土地保护情况纳入耕地保护责任目标。 -/
  includesBlackSoilProtectionInCultivatedLandProtectionResponsibilityObjectives : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art26 :
    LegalModel (Art26Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_021", "2022-06-24"⟩ 26 "1"
       "国务院对四省区人民政府黑土地保护责任落实情况进行考核，将黑土地保护情况纳入耕地保护责任目标。"
     methods := [.literal]
     conclusion := "对四省区黑土地保护责任落实考核 ∧ 纳入耕地保护责任目标 两项均成立的，第26条要求成立。"
     scopeNote := "只核第26条两项要求：四省区人民政府责任落实情况、国务院考核及耕地保护责任目标纳入的认定由外部事实或有权解释核定。"
     externalFacts := ["是否对四省区人民政府黑土地保护责任落实情况进行考核", "是否将黑土地保护情况纳入耕地保护责任目标"] },
   fun f =>
     f.stateCouncilAssessesImplementationOfBlackSoilProtectionResponsibilitiesByFourProvincialGovernments.and
       f.includesBlackSoilProtectionInCultivatedLandProtectionResponsibilityObjectives⟩

theorem art26_iff (f : Art26Facts) :
    art26.expected f = .established ↔
      (f.stateCouncilAssessesImplementationOfBlackSoilProtectionResponsibilitiesByFourProvincialGovernments = .established ∧
        f.includesBlackSoilProtectionInCultivatedLandProtectionResponsibilityObjectives = .established) := by
  unfold art26
  simp only [FactStatus.and_eq_established_iff]

theorem art26_negated_iff (f : Art26Facts) :
    art26.expected f = .negated ↔
      (f.stateCouncilAssessesImplementationOfBlackSoilProtectionResponsibilitiesByFourProvincialGovernments = .negated ∨
        f.includesBlackSoilProtectionInCultivatedLandProtectionResponsibilityObjectives = .negated) := by
  unfold art26
  simp only [FactStatus.and_eq_negated_iff]

theorem art26_edges :
    art26.expected ⟨.established, .established⟩ = .established ∧
    art26.expected ⟨.negated, .established⟩ = .negated ∧
    art26.expected ⟨.established, .negated⟩ = .negated ∧
    art26.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    (art26.reading.source.provision.article.base,
      art26.reading.source.provision.paragraph) = (26, "1") := rfl

end CnLaw.Semantics.BlackSoil.AccountabilityAssessment
