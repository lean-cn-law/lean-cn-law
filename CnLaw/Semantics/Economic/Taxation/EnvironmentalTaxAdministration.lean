import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国环境保护税法》第十四条：征收管理体制

现行《中华人民共和国环境保护税法》（`cn_05_049`，2025-10-28 修正并施行）第十四条分三款：

第一款：环境保护税由税务机关依照《中华人民共和国税收征收管理法》和本法的有关规定征收管理。

第二款：生态环境主管部门依照本法和有关环境保护法律法规的规定负责对污染物的监测管理。

第三款：县级以上地方人民政府应当建立税务机关、生态环境主管部门和其他相关单位分工协作工作机制，加强环境保护税征收管理，保障税款及时足额入库。

本模块按款分别建模：第1款税务机关征收管理及依据两项合取（依据拆为税收征管法与本法两项，共三项）；第2款生态环境主管部门监测管理及依据两项合取；第3款建立协作机制、加强征管、保障及时足额入库三项合取。
本模块不认定立法缺陷；征收管理、监测管理及协作机制的具体认定，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxAdministration

open CnLaw CnLaw.Organization

@[legal_model] structure Paragraph1Facts where
  /-- 环境保护税由税务机关征收管理。 -/
  collectedAndAdministeredByTaxAuthorities : FactStatus
  /-- 依照《中华人民共和国税收征收管理法》有关规定征收管理。 -/
  administeredAccordingToTaxCollectionAdministrationLaw : FactStatus
  /-- 依照本法有关规定征收管理。 -/
  administeredAccordingToThisLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art14Paragraph1 :
    LegalModel (Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_049", "2025-10-28"⟩ 14 "1"
       "环境保护税由税务机关依照《中华人民共和国税收征收管理法》和本法的有关规定征收管理。"
     methods := [.literal]
     conclusion := "税务机关征收管理 ∧ 依照税收征收管理法 ∧ 依照本法 三项全部成立 → 第14条第1款要求成立。"
     scopeNote := "只核第14条第1款税务机关征收管理及法律依据：“有关规定”的具体条款和税务机关职权行使由外部事实或有权解释核定；税务机关主体不另作类型门控。"
     externalFacts := ["是否由税务机关征收管理", "是否依照《中华人民共和国税收征收管理法》有关规定征收管理", "是否依照本法有关规定征收管理"] },
   fun f =>
     (f.collectedAndAdministeredByTaxAuthorities.and
        f.administeredAccordingToTaxCollectionAdministrationLaw).and
        f.administeredAccordingToThisLaw⟩

theorem art14_paragraph1_iff (f : Paragraph1Facts) :
    art14Paragraph1.expected f = .established ↔
      (f.collectedAndAdministeredByTaxAuthorities = .established ∧
        f.administeredAccordingToTaxCollectionAdministrationLaw = .established ∧
        f.administeredAccordingToThisLaw = .established) := by
  unfold art14Paragraph1
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art14_paragraph1_negated_iff (f : Paragraph1Facts) :
    art14Paragraph1.expected f = .negated ↔
      (f.collectedAndAdministeredByTaxAuthorities = .negated ∨
        f.administeredAccordingToTaxCollectionAdministrationLaw = .negated ∨
        f.administeredAccordingToThisLaw = .negated) := by
  unfold art14Paragraph1
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art14_paragraph1_edges :
    art14Paragraph1.expected ⟨.established, .established, .established⟩ = .established ∧
    art14Paragraph1.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art14Paragraph1.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art14Paragraph1.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art14Paragraph1.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Paragraph2Facts where
  /-- 生态环境主管部门负责污染物监测管理。 -/
  ecologyEnvironmentDepartmentsResponsibleForPollutantMonitoringManagement : FactStatus
  /-- 依照本法和有关环境保护法律法规规定监测管理。 -/
  monitoringManagementAccordingToThisLawAndEnvironmentalProtectionLawsAndRegulations : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art14Paragraph2 :
    LegalModel (Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_049", "2025-10-28"⟩ 14 "2"
       "生态环境主管部门依照本法和有关环境保护法律法规的规定负责对污染物的监测管理。"
     methods := [.literal]
     conclusion := "生态环境主管部门负责污染物监测管理 ∧ 依照本法和有关环境保护法律法规 两项均成立 → 第14条第2款要求成立。"
     scopeNote := "只核第14条第2款生态环境主管部门监测管理职责：“有关环境保护法律法规”的范围及监测管理内容由外部事实或有权解释核定；部门类型不另作主体门控。"
     externalFacts := ["是否由生态环境主管部门负责污染物监测管理", "是否依照本法和有关环境保护法律法规规定进行监测管理"] },
   fun f =>
     f.ecologyEnvironmentDepartmentsResponsibleForPollutantMonitoringManagement.and
       f.monitoringManagementAccordingToThisLawAndEnvironmentalProtectionLawsAndRegulations⟩

theorem art14_paragraph2_iff (f : Paragraph2Facts) :
    art14Paragraph2.expected f = .established ↔
      (f.ecologyEnvironmentDepartmentsResponsibleForPollutantMonitoringManagement = .established ∧
        f.monitoringManagementAccordingToThisLawAndEnvironmentalProtectionLawsAndRegulations = .established) := by
  unfold art14Paragraph2
  simp only [FactStatus.and_eq_established_iff]

theorem art14_paragraph2_negated_iff (f : Paragraph2Facts) :
    art14Paragraph2.expected f = .negated ↔
      (f.ecologyEnvironmentDepartmentsResponsibleForPollutantMonitoringManagement = .negated ∨
        f.monitoringManagementAccordingToThisLawAndEnvironmentalProtectionLawsAndRegulations = .negated) := by
  unfold art14Paragraph2
  simp only [FactStatus.and_eq_negated_iff]

theorem art14_paragraph2_edges :
    art14Paragraph2.expected ⟨.established, .established⟩ = .established ∧
    art14Paragraph2.expected ⟨.negated, .established⟩ = .negated ∧
    art14Paragraph2.expected ⟨.established, .negated⟩ = .negated ∧
    art14Paragraph2.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Paragraph3Facts where
  /-- 建立税务机关、生态环境主管部门和其他相关单位分工协作工作机制。 -/
  establishesDivisionOfLaborAndCooperationMechanism : FactStatus
  /-- 加强环境保护税征收管理。 -/
  strengthensEnvironmentalTaxCollectionAndAdministration : FactStatus
  /-- 保障税款及时足额入库。 -/
  ensuresTimelyAndFullRemittanceOfTaxRevenueToTreasury : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art14Paragraph3 :
    LegalModel (Paragraph3Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_049", "2025-10-28"⟩ 14 "3"
       "县级以上地方人民政府应当建立税务机关、生态环境主管部门和其他相关单位分工协作工作机制，加强环境保护税征收管理，保障税款及时足额入库。"
     methods := [.literal]
     conclusion := "第14条第3款三项任务全部成立的，第3款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第14条第3款三项任务：分工协作工作机制、加强征收管理及保障及时足额入库的认定由外部事实或有权解释核定；“县级以上地方人民政府”为责任主体，不另作主体类型门控。"
     externalFacts := ["是否建立税务机关、生态环境主管部门和其他相关单位分工协作工作机制", "是否加强环境保护税征收管理", "是否保障税款及时足额入库"] },
   fun f =>
     (f.establishesDivisionOfLaborAndCooperationMechanism.and
        f.strengthensEnvironmentalTaxCollectionAndAdministration).and
        f.ensuresTimelyAndFullRemittanceOfTaxRevenueToTreasury⟩

theorem art14_paragraph3_iff (f : Paragraph3Facts) :
    art14Paragraph3.expected f = .established ↔
      (f.establishesDivisionOfLaborAndCooperationMechanism = .established ∧
        f.strengthensEnvironmentalTaxCollectionAndAdministration = .established ∧
        f.ensuresTimelyAndFullRemittanceOfTaxRevenueToTreasury = .established) := by
  unfold art14Paragraph3
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art14_paragraph3_negated_iff (f : Paragraph3Facts) :
    art14Paragraph3.expected f = .negated ↔
      (f.establishesDivisionOfLaborAndCooperationMechanism = .negated ∨
        f.strengthensEnvironmentalTaxCollectionAndAdministration = .negated ∨
        f.ensuresTimelyAndFullRemittanceOfTaxRevenueToTreasury = .negated) := by
  unfold art14Paragraph3
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art14_paragraph3_edges :
    art14Paragraph3.expected ⟨.established, .established, .established⟩ = .established ∧
    art14Paragraph3.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art14Paragraph3.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art14Paragraph3.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art14Paragraph3.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art14Paragraph1.reading.source.provision.article.base,
        art14Paragraph1.reading.source.provision.paragraph),
     (art14Paragraph2.reading.source.provision.article.base,
        art14Paragraph2.reading.source.provision.paragraph),
     (art14Paragraph3.reading.source.provision.article.base,
        art14Paragraph3.reading.source.provision.paragraph)] =
      [(14, "1"), (14, "2"), (14, "3")] := rfl

end CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxAdministration
