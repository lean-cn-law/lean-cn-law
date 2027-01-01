import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国环境保护税法》第二十二条：海洋工程排污的申报缴纳办法

现行《中华人民共和国环境保护税法》（`cn_05_049`，2025-10-28 修正并施行）第二十二条：

纳税人从事海洋工程向中华人民共和国管辖海域排放应税大气污染物、水污染物或者固体废物，申报缴纳环境保护税的具体办法，由国务院税务主管部门会同国务院生态环境主管部门规定。

本模块采用强克莱尼条件规范模型（`condition.not.or consequence`）核验第22条：纳税人在中华人民共和国管辖海域从事海洋工程排放应税污染物情形下，申报缴纳环境保护税的具体办法须由国务院税务主管部门会同国务院生态环境主管部门规定。
本模块不认定立法缺陷；海洋工程、管辖海域、应税污染物范围及具体办法的认定，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxMarineEngineering

open CnLaw CnLaw.Organization

@[legal_model] structure Art22Facts where
  /-- 纳税人从事海洋工程向中华人民共和国管辖海域排放应税大气污染物、水污染物或者固体废物。 -/
  taxpayerEngagesInMarineEngineeringDischargingTaxableAirWaterPollutantsOrSolidWasteIntoPRCJurisdictionalSeaAreas : FactStatus
  /-- 申报缴纳环境保护税的具体办法由国务院税务主管部门规定。 -/
  declarationAndPaymentMeasuresPrescribedByStateCouncilTaxAdministration : FactStatus
  /-- 具体办法会同国务院生态环境主管部门规定。 -/
  declarationAndPaymentMeasuresJointlyPrescribedByStateCouncilEcologyAndEnvironmentAdministration : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art22 :
    LegalModel (Art22Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_049", "2025-10-28"⟩ 22 "1"
       "纳税人从事海洋工程向中华人民共和国管辖海域排放应税大气污染物、水污染物或者固体废物，申报缴纳环境保护税的具体办法，由国务院税务主管部门会同国务院生态环境主管部门规定。"
     methods := [.literal]
     conclusion := "纳税人从事海洋工程向我国管辖海域排放应税污染物的，申报缴纳环境保护税的具体办法须由国务院税务主管部门 ∧ 会同国务院生态环境主管部门规定；情形不成立视为未触发。"
     scopeNote := "只核第22条海洋工程排污申报缴纳办法制定要求：海洋工程、中华人民共和国管辖海域、应税污染物及具体办法的认定由外部事实或有权解释核定；制定主体为国务院税务主管部门会同国务院生态环境主管部门，不另作主体类型门控。"
     externalFacts := ["纳税人是否从事海洋工程向中华人民共和国管辖海域排放应税大气污染物、水污染物或者固体废物", "具体办法是否由国务院税务主管部门规定", "具体办法是否会同国务院生态环境主管部门规定"] },
   fun f =>
     f.taxpayerEngagesInMarineEngineeringDischargingTaxableAirWaterPollutantsOrSolidWasteIntoPRCJurisdictionalSeaAreas.not.or
       (f.declarationAndPaymentMeasuresPrescribedByStateCouncilTaxAdministration.and
         f.declarationAndPaymentMeasuresJointlyPrescribedByStateCouncilEcologyAndEnvironmentAdministration)⟩

theorem art22_iff (f : Art22Facts) :
    art22.expected f = .established ↔
      (f.taxpayerEngagesInMarineEngineeringDischargingTaxableAirWaterPollutantsOrSolidWasteIntoPRCJurisdictionalSeaAreas = .negated ∨
        (f.declarationAndPaymentMeasuresPrescribedByStateCouncilTaxAdministration = .established ∧
          f.declarationAndPaymentMeasuresJointlyPrescribedByStateCouncilEcologyAndEnvironmentAdministration = .established)) := by
  unfold art22
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_established_iff]

theorem art22_negated_iff (f : Art22Facts) :
    art22.expected f = .negated ↔
      (f.taxpayerEngagesInMarineEngineeringDischargingTaxableAirWaterPollutantsOrSolidWasteIntoPRCJurisdictionalSeaAreas = .established ∧
        (f.declarationAndPaymentMeasuresPrescribedByStateCouncilTaxAdministration = .negated ∨
          f.declarationAndPaymentMeasuresJointlyPrescribedByStateCouncilEcologyAndEnvironmentAdministration = .negated)) := by
  unfold art22
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_negated_iff]

theorem art22_edges :
    art22.expected ⟨.negated, .negated, .negated⟩ = .established ∧
    art22.expected ⟨.established, .established, .established⟩ = .established ∧
    art22.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art22.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art22.expected ⟨.undetermined, .established, .established⟩ = .established ∧
    art22.expected ⟨.undetermined, .undetermined, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    (art22.reading.source.provision.article.base,
      art22.reading.source.provision.paragraph) = (22, "1") := rfl

end CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxMarineEngineering
