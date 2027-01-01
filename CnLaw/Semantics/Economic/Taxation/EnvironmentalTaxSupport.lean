import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国环境保护税法》第二十四条：鼓励环保投入与自动监测设备支持

现行《中华人民共和国环境保护税法》（`cn_05_049`，2025-10-28 修正并施行）第二十四条：

各级人民政府应当鼓励纳税人加大环境保护建设投入，对纳税人用于污染物自动监测设备的投资予以资金和政策支持。

本模块核验第24条三项要求：鼓励纳税人加大环境保护建设投入、对纳税人用于污染物自动监测设备的投资予以资金支持、对同一投资予以政策支持。
本模块不认定立法缺陷；鼓励、建设投入及资金和政策支持的认定，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxSupport

open CnLaw CnLaw.Organization

@[legal_model] structure Art24Facts where
  /-- 鼓励纳税人加大环境保护建设投入。 -/
  encouragesTaxpayersToIncreaseInvestmentInEnvironmentalProtectionConstruction : FactStatus
  /-- 对纳税人用于污染物自动监测设备的投资予以资金支持。 -/
  providesFinancialSupportForTaxpayerInvestmentInPollutantAutomaticMonitoringEquipment : FactStatus
  /-- 对纳税人用于污染物自动监测设备的投资予以政策支持。 -/
  providesPolicySupportForTaxpayerInvestmentInPollutantAutomaticMonitoringEquipment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art24 :
    LegalModel (Art24Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_049", "2025-10-28"⟩ 24 "1"
       "各级人民政府应当鼓励纳税人加大环境保护建设投入，对纳税人用于污染物自动监测设备的投资予以资金和政策支持。"
     methods := [.literal]
     conclusion := "第24条三项要求全部成立的，第24条要求成立；任一项不成立的不成立。"
     scopeNote := "只核第24条三项要求：鼓励加大环境保护建设投入、对污染物自动监测设备投资予以资金支持和政策支持的认定由外部事实或有权解释核定；各级人民政府为责任主体，不另作主体类型门控。"
     externalFacts := ["是否鼓励纳税人加大环境保护建设投入", "是否对纳税人用于污染物自动监测设备的投资予以资金支持", "是否对纳税人用于污染物自动监测设备的投资予以政策支持"] },
   fun f =>
     (f.encouragesTaxpayersToIncreaseInvestmentInEnvironmentalProtectionConstruction.and
        f.providesFinancialSupportForTaxpayerInvestmentInPollutantAutomaticMonitoringEquipment).and
        f.providesPolicySupportForTaxpayerInvestmentInPollutantAutomaticMonitoringEquipment⟩

theorem art24_iff (f : Art24Facts) :
    art24.expected f = .established ↔
      (f.encouragesTaxpayersToIncreaseInvestmentInEnvironmentalProtectionConstruction = .established ∧
        f.providesFinancialSupportForTaxpayerInvestmentInPollutantAutomaticMonitoringEquipment = .established ∧
        f.providesPolicySupportForTaxpayerInvestmentInPollutantAutomaticMonitoringEquipment = .established) := by
  unfold art24
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art24_negated_iff (f : Art24Facts) :
    art24.expected f = .negated ↔
      (f.encouragesTaxpayersToIncreaseInvestmentInEnvironmentalProtectionConstruction = .negated ∨
        f.providesFinancialSupportForTaxpayerInvestmentInPollutantAutomaticMonitoringEquipment = .negated ∨
        f.providesPolicySupportForTaxpayerInvestmentInPollutantAutomaticMonitoringEquipment = .negated) := by
  unfold art24
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art24_edges :
    art24.expected ⟨.established, .established, .established⟩ = .established ∧
    art24.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art24.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art24.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art24.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    (art24.reading.source.provision.article.base,
      art24.reading.source.provision.paragraph) = (24, "1") := rfl

end CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxSupport
