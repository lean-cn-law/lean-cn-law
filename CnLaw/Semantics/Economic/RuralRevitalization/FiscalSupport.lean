import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国乡村振兴促进法》第五十八条：农业支持保护体系与财政投入保障

现行《中华人民共和国乡村振兴促进法》（`cn_05_060`，2021-04-29 通过，2021-06-01 施行）第五十八条分三款：

第一款：国家建立健全农业支持保护体系和实施乡村振兴战略财政投入保障制度。县级以上人民政府应当优先保障用于乡村振兴的财政投入，确保投入力度不断增强、总量持续增加、与乡村振兴目标任务相适应。

第二款：省、自治区、直辖市人民政府可以依法发行政府债券，用于现代农业设施建设和乡村建设。

第三款：各级人民政府应当完善涉农资金统筹整合长效机制，强化财政资金监督管理，全面实施预算绩效管理，提高财政资金使用效益。

本模块按款分别建模：第1款六项任务合取，第2款省级政府依法发行债券及用途两项合取，第3款四项任务合取。
本模块不认定立法缺陷；各项任务是否履行及权限条件，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.RuralRevitalization.FiscalSupport

open CnLaw CnLaw.Organization

@[legal_model] structure Paragraph1Facts where
  /-- 国家建立健全农业支持保护体系。 -/
  establishesAgriculturalSupportAndProtectionSystem : FactStatus
  /-- 国家建立健全实施乡村振兴战略财政投入保障制度。 -/
  establishesFiscalInvestmentGuaranteeSystemForRuralRevitalizationStrategy : FactStatus
  /-- 县级以上人民政府优先保障用于乡村振兴的财政投入。 -/
  prioritizesFiscalInvestmentForRuralRevitalization : FactStatus
  /-- 确保投入力度不断增强。 -/
  ensuresInvestmentIntensityContinuouslyIncreases : FactStatus
  /-- 确保总量持续增加。 -/
  ensuresTotalInvestmentContinuouslyIncreases : FactStatus
  /-- 确保与乡村振兴目标任务相适应。 -/
  ensuresInvestmentIsAdaptedToRuralRevitalizationObjectivesAndTasks : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art58Paragraph1 :
    LegalModel (Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_060", "2021-04-29"⟩ 58 "1"
       "国家建立健全农业支持保护体系和实施乡村振兴战略财政投入保障制度。县级以上人民政府应当优先保障用于乡村振兴的财政投入，确保投入力度不断增强、总量持续增加、与乡村振兴目标任务相适应。"
     methods := [.literal]
     conclusion := "第58条第1款六项任务全部成立的，第1款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第58条第1款六项任务：“建立健全”“优先保障”“不断增强”“持续增加”“相适应”的认定由外部事实或有权解释核定；国家与县级以上人民政府责任并列。"
     externalFacts := ["是否建立健全农业支持保护体系", "是否建立健全实施乡村振兴战略财政投入保障制度", "是否优先保障用于乡村振兴的财政投入", "是否确保投入力度不断增强", "是否确保总量持续增加", "是否确保与乡村振兴目标任务相适应"] },
   fun f =>
     ((f.establishesAgriculturalSupportAndProtectionSystem.and
        f.establishesFiscalInvestmentGuaranteeSystemForRuralRevitalizationStrategy).and
        (f.prioritizesFiscalInvestmentForRuralRevitalization.and
          f.ensuresInvestmentIntensityContinuouslyIncreases)).and
        (f.ensuresTotalInvestmentContinuouslyIncreases.and
          f.ensuresInvestmentIsAdaptedToRuralRevitalizationObjectivesAndTasks)⟩

theorem art58_paragraph1_iff (f : Paragraph1Facts) :
    art58Paragraph1.expected f = .established ↔
      (f.establishesAgriculturalSupportAndProtectionSystem = .established ∧
        f.establishesFiscalInvestmentGuaranteeSystemForRuralRevitalizationStrategy = .established ∧
        f.prioritizesFiscalInvestmentForRuralRevitalization = .established ∧
        f.ensuresInvestmentIntensityContinuouslyIncreases = .established ∧
        f.ensuresTotalInvestmentContinuouslyIncreases = .established ∧
        f.ensuresInvestmentIsAdaptedToRuralRevitalizationObjectivesAndTasks = .established) := by
  unfold art58Paragraph1
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art58_paragraph1_negated_iff (f : Paragraph1Facts) :
    art58Paragraph1.expected f = .negated ↔
      (f.establishesAgriculturalSupportAndProtectionSystem = .negated ∨
        f.establishesFiscalInvestmentGuaranteeSystemForRuralRevitalizationStrategy = .negated ∨
        f.prioritizesFiscalInvestmentForRuralRevitalization = .negated ∨
        f.ensuresInvestmentIntensityContinuouslyIncreases = .negated ∨
        f.ensuresTotalInvestmentContinuouslyIncreases = .negated ∨
        f.ensuresInvestmentIsAdaptedToRuralRevitalizationObjectivesAndTasks = .negated) := by
  unfold art58Paragraph1
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art58_paragraph1_edges :
    art58Paragraph1.expected ⟨.established, .established, .established, .established, .established, .established⟩ = .established ∧
    art58Paragraph1.expected ⟨.negated, .established, .established, .established, .established, .established⟩ = .negated ∧
    art58Paragraph1.expected ⟨.established, .negated, .established, .established, .established, .established⟩ = .negated ∧
    art58Paragraph1.expected ⟨.established, .established, .negated, .established, .established, .established⟩ = .negated ∧
    art58Paragraph1.expected ⟨.established, .established, .established, .negated, .established, .established⟩ = .negated ∧
    art58Paragraph1.expected ⟨.established, .established, .established, .established, .negated, .established⟩ = .negated ∧
    art58Paragraph1.expected ⟨.established, .established, .established, .established, .established, .negated⟩ = .negated ∧
    art58Paragraph1.expected ⟨.undetermined, .established, .established, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Paragraph2Facts where
  /-- 省、自治区、直辖市人民政府依法发行政府债券。 -/
  provincialGovernmentIssuesGovernmentBondsAccordingToLaw : FactStatus
  /-- 债券用于现代农业设施建设和乡村建设。 -/
  bondProceedsUsedForModernAgriculturalFacilitiesAndRuralConstruction : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art58Paragraph2 :
    LegalModel (Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_060", "2021-04-29"⟩ 58 "2"
       "省、自治区、直辖市人民政府可以依法发行政府债券，用于现代农业设施建设和乡村建设。"
     methods := [.literal]
     conclusion := "第58条第2款两项条件均成立的，第2款授权要求成立；任一项不成立的不成立。"
     scopeNote := "只核第58条第2款省级政府依法发行政府债券及其用途：“可以”为授权性规范；“依法”及“现代农业设施建设和乡村建设”的认定由外部事实或有权解释核定。"
     externalFacts := ["省级人民政府是否依法发行政府债券", "债券是否用于现代农业设施建设和乡村建设"] },
   fun f =>
     f.provincialGovernmentIssuesGovernmentBondsAccordingToLaw.and
       f.bondProceedsUsedForModernAgriculturalFacilitiesAndRuralConstruction⟩

theorem art58_paragraph2_iff (f : Paragraph2Facts) :
    art58Paragraph2.expected f = .established ↔
      (f.provincialGovernmentIssuesGovernmentBondsAccordingToLaw = .established ∧
        f.bondProceedsUsedForModernAgriculturalFacilitiesAndRuralConstruction = .established) := by
  unfold art58Paragraph2
  simp only [FactStatus.and_eq_established_iff]

theorem art58_paragraph2_negated_iff (f : Paragraph2Facts) :
    art58Paragraph2.expected f = .negated ↔
      (f.provincialGovernmentIssuesGovernmentBondsAccordingToLaw = .negated ∨
        f.bondProceedsUsedForModernAgriculturalFacilitiesAndRuralConstruction = .negated) := by
  unfold art58Paragraph2
  simp only [FactStatus.and_eq_negated_iff]

theorem art58_paragraph2_edges :
    art58Paragraph2.expected ⟨.established, .established⟩ = .established ∧
    art58Paragraph2.expected ⟨.negated, .established⟩ = .negated ∧
    art58Paragraph2.expected ⟨.established, .negated⟩ = .negated ∧
    art58Paragraph2.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Paragraph3Facts where
  /-- 完善涉农资金统筹整合长效机制。 -/
  improvesLongTermMechanismForCoordinatingAndIntegratingAgricultureRelatedFunds : FactStatus
  /-- 强化财政资金监督管理。 -/
  strengthensSupervisionAndManagementOfFiscalFunds : FactStatus
  /-- 全面实施预算绩效管理。 -/
  fullyImplementsBudgetPerformanceManagement : FactStatus
  /-- 提高财政资金使用效益。 -/
  improvesEfficiencyOfFiscalFundUse : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art58Paragraph3 :
    LegalModel (Paragraph3Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_060", "2021-04-29"⟩ 58 "3"
       "各级人民政府应当完善涉农资金统筹整合长效机制，强化财政资金监督管理，全面实施预算绩效管理，提高财政资金使用效益。"
     methods := [.literal]
     conclusion := "第58条第3款四项任务全部成立的，第3款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第58条第3款四项任务：涉农资金统筹整合长效机制、财政资金监督管理、预算绩效管理及资金使用效益的认定由外部事实或有权解释核定；“各级人民政府”为责任主体，不另作主体类型门控。"
     externalFacts := ["是否完善涉农资金统筹整合长效机制", "是否强化财政资金监督管理", "是否全面实施预算绩效管理", "是否提高财政资金使用效益"] },
   fun f =>
     (f.improvesLongTermMechanismForCoordinatingAndIntegratingAgricultureRelatedFunds.and
        f.strengthensSupervisionAndManagementOfFiscalFunds).and
        (f.fullyImplementsBudgetPerformanceManagement.and
          f.improvesEfficiencyOfFiscalFundUse)⟩

theorem art58_paragraph3_iff (f : Paragraph3Facts) :
    art58Paragraph3.expected f = .established ↔
      (f.improvesLongTermMechanismForCoordinatingAndIntegratingAgricultureRelatedFunds = .established ∧
        f.strengthensSupervisionAndManagementOfFiscalFunds = .established ∧
        f.fullyImplementsBudgetPerformanceManagement = .established ∧
        f.improvesEfficiencyOfFiscalFundUse = .established) := by
  unfold art58Paragraph3
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art58_paragraph3_negated_iff (f : Paragraph3Facts) :
    art58Paragraph3.expected f = .negated ↔
      (f.improvesLongTermMechanismForCoordinatingAndIntegratingAgricultureRelatedFunds = .negated ∨
        f.strengthensSupervisionAndManagementOfFiscalFunds = .negated ∨
        f.fullyImplementsBudgetPerformanceManagement = .negated ∨
        f.improvesEfficiencyOfFiscalFundUse = .negated) := by
  unfold art58Paragraph3
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art58_paragraph3_edges :
    art58Paragraph3.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art58Paragraph3.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art58Paragraph3.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art58Paragraph3.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art58Paragraph3.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art58Paragraph3.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art58Paragraph1.reading.source.provision.article.base,
        art58Paragraph1.reading.source.provision.paragraph),
     (art58Paragraph2.reading.source.provision.article.base,
        art58Paragraph2.reading.source.provision.paragraph),
     (art58Paragraph3.reading.source.provision.article.base,
        art58Paragraph3.reading.source.provision.paragraph)] =
      [(58, "1"), (58, "2"), (58, "3")] := rfl

end CnLaw.Semantics.Economic.RuralRevitalization.FiscalSupport
