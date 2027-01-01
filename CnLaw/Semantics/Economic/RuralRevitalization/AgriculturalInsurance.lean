import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国乡村振兴促进法》第六十六条：农业保险体系

现行《中华人民共和国乡村振兴促进法》（`cn_05_060`，2021-04-29 通过，2021-06-01 施行）第六十六条分两款：

第一款：国家建立健全多层次农业保险体系，完善政策性农业保险制度，鼓励商业性保险公司开展农业保险业务，支持农民和农业经营主体依法开展互助合作保险。

第二款：县级以上人民政府应当采取保费补贴等措施，支持保险机构适当增加保险品种，扩大农业保险覆盖面，促进农业保险发展。

本模块按款分别建模：第1款四项任务合取；第2款四项任务合取。
本模块不认定立法缺陷；各项任务是否履行，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.RuralRevitalization.AgriculturalInsurance

open CnLaw CnLaw.Organization

@[legal_model] structure Paragraph1Facts where
  /-- 建立健全多层次农业保险体系。 -/
  establishesMultiTierAgriculturalInsuranceSystem : FactStatus
  /-- 完善政策性农业保险制度。 -/
  improvesPolicyBasedAgriculturalInsuranceSystem : FactStatus
  /-- 鼓励商业性保险公司开展农业保险业务。 -/
  encouragesCommercialInsuranceCompaniesToCarryOutAgriculturalInsuranceBusiness : FactStatus
  /-- 支持农民和农业经营主体依法开展互助合作保险。 -/
  supportsFarmersAndAgriculturalBusinessEntitiesInCarryingOutMutualCooperativeInsuranceAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art66Paragraph1 :
    LegalModel (Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_060", "2021-04-29"⟩ 66 "1"
       "国家建立健全多层次农业保险体系，完善政策性农业保险制度，鼓励商业性保险公司开展农业保险业务，支持农民和农业经营主体依法开展互助合作保险。"
     methods := [.literal]
     conclusion := "第66条第1款四项任务全部成立的，第1款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第66条第1款四项任务：多层次农业保险体系、政策性农业保险制度、商业性农业保险业务及互助合作保险的认定由外部事实或有权解释核定。"
     externalFacts := ["是否建立健全多层次农业保险体系", "是否完善政策性农业保险制度", "是否鼓励商业性保险公司开展农业保险业务", "是否支持农民和农业经营主体依法开展互助合作保险"] },
   fun f =>
     (f.establishesMultiTierAgriculturalInsuranceSystem.and
        f.improvesPolicyBasedAgriculturalInsuranceSystem).and
        (f.encouragesCommercialInsuranceCompaniesToCarryOutAgriculturalInsuranceBusiness.and
          f.supportsFarmersAndAgriculturalBusinessEntitiesInCarryingOutMutualCooperativeInsuranceAccordingToLaw)⟩

theorem art66_paragraph1_iff (f : Paragraph1Facts) :
    art66Paragraph1.expected f = .established ↔
      (f.establishesMultiTierAgriculturalInsuranceSystem = .established ∧
        f.improvesPolicyBasedAgriculturalInsuranceSystem = .established ∧
        f.encouragesCommercialInsuranceCompaniesToCarryOutAgriculturalInsuranceBusiness = .established ∧
        f.supportsFarmersAndAgriculturalBusinessEntitiesInCarryingOutMutualCooperativeInsuranceAccordingToLaw = .established) := by
  unfold art66Paragraph1
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art66_paragraph1_negated_iff (f : Paragraph1Facts) :
    art66Paragraph1.expected f = .negated ↔
      (f.establishesMultiTierAgriculturalInsuranceSystem = .negated ∨
        f.improvesPolicyBasedAgriculturalInsuranceSystem = .negated ∨
        f.encouragesCommercialInsuranceCompaniesToCarryOutAgriculturalInsuranceBusiness = .negated ∨
        f.supportsFarmersAndAgriculturalBusinessEntitiesInCarryingOutMutualCooperativeInsuranceAccordingToLaw = .negated) := by
  unfold art66Paragraph1
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art66_paragraph1_edges :
    art66Paragraph1.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art66Paragraph1.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art66Paragraph1.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art66Paragraph1.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art66Paragraph1.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art66Paragraph1.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Paragraph2Facts where
  /-- 采取保费补贴等措施。 -/
  takesPremiumSubsidyAndOtherMeasures : FactStatus
  /-- 支持保险机构适当增加保险品种。 -/
  supportsInsuranceInstitutionsInAppropriatelyIncreasingInsuranceVarieties : FactStatus
  /-- 扩大农业保险覆盖面。 -/
  expandsAgriculturalInsuranceCoverage : FactStatus
  /-- 促进农业保险发展。 -/
  promotesAgriculturalInsuranceDevelopment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art66Paragraph2 :
    LegalModel (Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_060", "2021-04-29"⟩ 66 "2"
       "县级以上人民政府应当采取保费补贴等措施，支持保险机构适当增加保险品种，扩大农业保险覆盖面，促进农业保险发展。"
     methods := [.literal]
     conclusion := "第66条第2款四项任务全部成立的，第2款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第66条第2款四项任务：“保费补贴等措施”为不穷尽列举；“县级以上人民政府”为责任主体，不另作主体类型门控；“适当”“覆盖面”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否采取保费补贴等措施", "是否支持保险机构适当增加保险品种", "是否扩大农业保险覆盖面", "是否促进农业保险发展"] },
   fun f =>
     (f.takesPremiumSubsidyAndOtherMeasures.and
        f.supportsInsuranceInstitutionsInAppropriatelyIncreasingInsuranceVarieties).and
        (f.expandsAgriculturalInsuranceCoverage.and
          f.promotesAgriculturalInsuranceDevelopment)⟩

theorem art66_paragraph2_iff (f : Paragraph2Facts) :
    art66Paragraph2.expected f = .established ↔
      (f.takesPremiumSubsidyAndOtherMeasures = .established ∧
        f.supportsInsuranceInstitutionsInAppropriatelyIncreasingInsuranceVarieties = .established ∧
        f.expandsAgriculturalInsuranceCoverage = .established ∧
        f.promotesAgriculturalInsuranceDevelopment = .established) := by
  unfold art66Paragraph2
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art66_paragraph2_negated_iff (f : Paragraph2Facts) :
    art66Paragraph2.expected f = .negated ↔
      (f.takesPremiumSubsidyAndOtherMeasures = .negated ∨
        f.supportsInsuranceInstitutionsInAppropriatelyIncreasingInsuranceVarieties = .negated ∨
        f.expandsAgriculturalInsuranceCoverage = .negated ∨
        f.promotesAgriculturalInsuranceDevelopment = .negated) := by
  unfold art66Paragraph2
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art66_paragraph2_edges :
    art66Paragraph2.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art66Paragraph2.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art66Paragraph2.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art66Paragraph2.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art66Paragraph2.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art66Paragraph2.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art66Paragraph1.reading.source.provision.article.base,
        art66Paragraph1.reading.source.provision.paragraph),
     (art66Paragraph2.reading.source.provision.article.base,
        art66Paragraph2.reading.source.provision.paragraph)] =
      [(66, "1"), (66, "2")] := rfl

end CnLaw.Semantics.Economic.RuralRevitalization.AgriculturalInsurance
