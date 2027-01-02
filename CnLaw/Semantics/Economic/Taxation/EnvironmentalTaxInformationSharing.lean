import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国环境保护税法》第十五条：涉税信息共享与工作配合

现行《中华人民共和国环境保护税法》（`cn_05_049`，2025-10-28 修正并施行）第十五条分三款：

第一款：生态环境主管部门和税务机关应当建立涉税信息共享平台和工作配合机制。

第二款：生态环境主管部门应当将排污单位的排污许可、污染物排放数据、环境违法和受行政处罚情况等环境保护相关信息，定期交送税务机关。

第三款：税务机关应当将纳税人的纳税申报、税款入库、减免税额、欠缴税款以及风险疑点等环境保护税涉税信息，定期交送生态环境主管部门。

本模块按款分别建模：第1款建立共享平台与工作配合机制两项合取；第2款生态环境主管部门四类信息定期交送税务机关合取；第3款税务机关五类信息定期交送生态环境主管部门合取。
本模块不认定立法缺陷；共享平台、工作配合机制及信息范围的具体认定，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxInformationSharing

open CnLaw CnLaw.Organization

@[legal_model] structure Paragraph1Facts where
  /-- 建立涉税信息共享平台。 -/
  establishesTaxRelatedInformationSharingPlatform : FactStatus
  /-- 建立工作配合机制。 -/
  establishesWorkCooperationMechanism : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art15Paragraph1 :
    LegalModel (Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_049", "2025-10-28"⟩ 15 "1"
       "生态环境主管部门和税务机关应当建立涉税信息共享平台和工作配合机制。"
     methods := [.literal]
     conclusion := "建立涉税信息共享平台 ∧ 建立工作配合机制 两项均成立 → 第15条第1款要求成立。"
     scopeNote := "只核第15条第1款共享平台与工作配合机制：平台内容、配合机制运行及责任主体（生态环境主管部门和税务机关）不另作主体类型门控；具体认定由外部事实或有权解释核定。"
     externalFacts := ["是否建立涉税信息共享平台", "是否建立工作配合机制"] },
   fun f =>
     f.establishesTaxRelatedInformationSharingPlatform.and
       f.establishesWorkCooperationMechanism⟩

theorem art15_paragraph1_iff (f : Paragraph1Facts) :
    art15Paragraph1.expected f = .established ↔
      (f.establishesTaxRelatedInformationSharingPlatform = .established ∧
        f.establishesWorkCooperationMechanism = .established) := by
  unfold art15Paragraph1
  simp only [FactStatus.and_eq_established_iff]

theorem art15_paragraph1_negated_iff (f : Paragraph1Facts) :
    art15Paragraph1.expected f = .negated ↔
      (f.establishesTaxRelatedInformationSharingPlatform = .negated ∨
        f.establishesWorkCooperationMechanism = .negated) := by
  unfold art15Paragraph1
  simp only [FactStatus.and_eq_negated_iff]

theorem art15_paragraph1_edges :
    art15Paragraph1.expected ⟨.established, .established⟩ = .established ∧
    art15Paragraph1.expected ⟨.negated, .established⟩ = .negated ∧
    art15Paragraph1.expected ⟨.established, .negated⟩ = .negated ∧
    art15Paragraph1.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Paragraph2Facts where
  /-- 定期将排污许可信息交送税务机关。 -/
  regularlyTransfersPollutantDischargePermitsToTaxAuthorities : FactStatus
  /-- 定期将污染物排放数据交送税务机关。 -/
  regularlyTransfersPollutantEmissionDataToTaxAuthorities : FactStatus
  /-- 定期将环境违法信息交送税务机关。 -/
  regularlyTransfersEnvironmentalViolationInformationToTaxAuthorities : FactStatus
  /-- 定期将受行政处罚信息交送税务机关。 -/
  regularlyTransfersAdministrativePunishmentInformationToTaxAuthorities : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art15Paragraph2 :
    LegalModel (Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_049", "2025-10-28"⟩ 15 "2"
       "生态环境主管部门应当将排污单位的排污许可、污染物排放数据、环境违法和受行政处罚情况等环境保护相关信息，定期交送税务机关。"
     methods := [.literal]
     conclusion := "第15条第2款四类信息均定期交送税务机关的，第2款要求成立；任一类未定期交送的不成立。"
     scopeNote := "只核第15条第2款生态环境主管部门定期交送信息：排污许可、污染物排放数据、环境违法和受行政处罚情况及“等环境保护相关信息”的范围由外部事实或有权解释核定；“等”为不穷尽列举；“定期”频率待外部事实或有权解释核定。"
     externalFacts := ["是否定期将排污许可信息交送税务机关", "是否定期将污染物排放数据交送税务机关", "是否定期将环境违法信息交送税务机关", "是否定期将受行政处罚信息交送税务机关"] },
   fun f =>
     (f.regularlyTransfersPollutantDischargePermitsToTaxAuthorities.and
        f.regularlyTransfersPollutantEmissionDataToTaxAuthorities).and
        (f.regularlyTransfersEnvironmentalViolationInformationToTaxAuthorities.and
          f.regularlyTransfersAdministrativePunishmentInformationToTaxAuthorities)⟩

theorem art15_paragraph2_iff (f : Paragraph2Facts) :
    art15Paragraph2.expected f = .established ↔
      (f.regularlyTransfersPollutantDischargePermitsToTaxAuthorities = .established ∧
        f.regularlyTransfersPollutantEmissionDataToTaxAuthorities = .established ∧
        f.regularlyTransfersEnvironmentalViolationInformationToTaxAuthorities = .established ∧
        f.regularlyTransfersAdministrativePunishmentInformationToTaxAuthorities = .established) := by
  unfold art15Paragraph2
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art15_paragraph2_negated_iff (f : Paragraph2Facts) :
    art15Paragraph2.expected f = .negated ↔
      (f.regularlyTransfersPollutantDischargePermitsToTaxAuthorities = .negated ∨
        f.regularlyTransfersPollutantEmissionDataToTaxAuthorities = .negated ∨
        f.regularlyTransfersEnvironmentalViolationInformationToTaxAuthorities = .negated ∨
        f.regularlyTransfersAdministrativePunishmentInformationToTaxAuthorities = .negated) := by
  unfold art15Paragraph2
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art15_paragraph2_edges :
    art15Paragraph2.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art15Paragraph2.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art15Paragraph2.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art15Paragraph2.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art15Paragraph2.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art15Paragraph2.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Paragraph3Facts where
  /-- 定期将纳税申报信息交送生态环境主管部门。 -/
  regularlyTransfersTaxDeclarationsToEcologyEnvironmentDepartment : FactStatus
  /-- 定期将税款入库信息交送生态环境主管部门。 -/
  regularlyTransfersTaxRemittanceInformationToEcologyEnvironmentDepartment : FactStatus
  /-- 定期将减免税额信息交送生态环境主管部门。 -/
  regularlyTransfersTaxReductionAndExemptionInformationToEcologyEnvironmentDepartment : FactStatus
  /-- 定期将欠缴税款信息交送生态环境主管部门。 -/
  regularlyTransfersUnpaidTaxInformationToEcologyEnvironmentDepartment : FactStatus
  /-- 定期将风险疑点信息交送生态环境主管部门。 -/
  regularlyTransfersRiskSuspicionInformationToEcologyEnvironmentDepartment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art15Paragraph3 :
    LegalModel (Paragraph3Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_049", "2025-10-28"⟩ 15 "3"
       "税务机关应当将纳税人的纳税申报、税款入库、减免税额、欠缴税款以及风险疑点等环境保护税涉税信息，定期交送生态环境主管部门。"
     methods := [.literal]
     conclusion := "第15条第3款五类涉税信息均定期交送生态环境主管部门的，第3款要求成立；任一类未定期交送的不成立。"
     scopeNote := "只核第15条第3款税务机关定期交送信息：纳税申报、税款入库、减免税额、欠缴税款、风险疑点及“等环境保护税涉税信息”的范围由外部事实或有权解释核定；“等”为不穷尽列举；“定期”频率待外部事实或有权解释核定。"
     externalFacts := ["是否定期将纳税申报信息交送生态环境主管部门", "是否定期将税款入库信息交送生态环境主管部门", "是否定期将减免税额信息交送生态环境主管部门", "是否定期将欠缴税款信息交送生态环境主管部门", "是否定期将风险疑点信息交送生态环境主管部门"] },
   fun f =>
     ((f.regularlyTransfersTaxDeclarationsToEcologyEnvironmentDepartment.and
        f.regularlyTransfersTaxRemittanceInformationToEcologyEnvironmentDepartment).and
        (f.regularlyTransfersTaxReductionAndExemptionInformationToEcologyEnvironmentDepartment.and
          f.regularlyTransfersUnpaidTaxInformationToEcologyEnvironmentDepartment)).and
        f.regularlyTransfersRiskSuspicionInformationToEcologyEnvironmentDepartment⟩

theorem art15_paragraph3_iff (f : Paragraph3Facts) :
    art15Paragraph3.expected f = .established ↔
      (f.regularlyTransfersTaxDeclarationsToEcologyEnvironmentDepartment = .established ∧
        f.regularlyTransfersTaxRemittanceInformationToEcologyEnvironmentDepartment = .established ∧
        f.regularlyTransfersTaxReductionAndExemptionInformationToEcologyEnvironmentDepartment = .established ∧
        f.regularlyTransfersUnpaidTaxInformationToEcologyEnvironmentDepartment = .established ∧
        f.regularlyTransfersRiskSuspicionInformationToEcologyEnvironmentDepartment = .established) := by
  unfold art15Paragraph3
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art15_paragraph3_negated_iff (f : Paragraph3Facts) :
    art15Paragraph3.expected f = .negated ↔
      (f.regularlyTransfersTaxDeclarationsToEcologyEnvironmentDepartment = .negated ∨
        f.regularlyTransfersTaxRemittanceInformationToEcologyEnvironmentDepartment = .negated ∨
        f.regularlyTransfersTaxReductionAndExemptionInformationToEcologyEnvironmentDepartment = .negated ∨
        f.regularlyTransfersUnpaidTaxInformationToEcologyEnvironmentDepartment = .negated ∨
        f.regularlyTransfersRiskSuspicionInformationToEcologyEnvironmentDepartment = .negated) := by
  unfold art15Paragraph3
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art15_paragraph3_edges :
    art15Paragraph3.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art15Paragraph3.expected ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art15Paragraph3.expected ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art15Paragraph3.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art15Paragraph3.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art15Paragraph3.expected ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art15Paragraph3.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art15Paragraph1.reading.source.provision.article.base,
        art15Paragraph1.reading.source.provision.paragraph),
     (art15Paragraph2.reading.source.provision.article.base,
        art15Paragraph2.reading.source.provision.paragraph),
     (art15Paragraph3.reading.source.provision.article.base,
        art15Paragraph3.reading.source.provision.paragraph)] =
      [(15, "1"), (15, "2"), (15, "3")] := rfl

end CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxInformationSharing
