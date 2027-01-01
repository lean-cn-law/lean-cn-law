import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国外交特权与豁免条例》第十六条：外交代表免纳捐税及其例外

现行《中华人民共和国外交特权与豁免条例》（`cn_02_011`，1986-09-05 通过并施行）第十六条：

外交代表免纳捐税，但下列各项除外：

（一）通常计入商品价格或者服务价格内的捐税；

（二）有关遗产的各种捐税，但外交代表亡故，其在中国境内的动产不在此限；

（三）对来源于中国境内的私人收入所征的捐税；

（四）为其提供特定服务所收的费用。

本模块核验第16条免税原则及四项例外：外交代表免纳捐税，但所列四项依法不属于免税范围。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。
-/

namespace CnLaw.Semantics.Constitutional.DiplomaticPrivileges.DiplomaticAgentTaxExceptions

open CnLaw CnLaw.Organization

@[legal_model] structure ExemptionPrincipleFacts where
  /-- 外交代表免纳捐税（除第16条所列各项外）。 -/
  diplomaticAgentsExemptFromDutiesAndTaxes : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art16ExemptionPrinciple :
    LegalModel (ExemptionPrincipleFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_011", "1986-09-05"⟩ 16 "1"
       "外交代表免纳捐税，但下列各项除外：\n（一）通常计入商品价格或者服务价格内的捐税；\n（二）有关遗产的各种捐税，但外交代表亡故，其在中国境内的动产不在此限；\n（三）对来源于中国境内的私人收入所征的捐税；\n（四）为其提供特定服务所收的费用。"
     methods := [.literal]
     conclusion := "外交代表免纳捐税原则要求成立的，第16条免税原则成立；否则不成立。"
     scopeNote := "只核第16条免税原则：外交代表身份与免纳捐税范围的认定由外部事实或有权解释核定。"
     externalFacts := ["外交代表是否免纳捐税。"] },
   fun f => f.diplomaticAgentsExemptFromDutiesAndTaxes⟩

theorem art16_exemption_principle_iff (f : ExemptionPrincipleFacts) :
    art16ExemptionPrinciple.expected f = .established ↔
      f.diplomaticAgentsExemptFromDutiesAndTaxes = .established := by
  unfold art16ExemptionPrinciple
  rfl

theorem art16_exemption_principle_negated_iff (f : ExemptionPrincipleFacts) :
    art16ExemptionPrinciple.expected f = .negated ↔
      f.diplomaticAgentsExemptFromDutiesAndTaxes = .negated := by
  unfold art16ExemptionPrinciple
  rfl

theorem art16_exemption_principle_edges :
    art16ExemptionPrinciple.expected ⟨.established⟩ = .established ∧
    art16ExemptionPrinciple.expected ⟨.negated⟩ = .negated ∧
    art16ExemptionPrinciple.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure GoodsServicesTaxExceptionFacts where
  /-- 通常计入商品价格或者服务价格内的捐税属于除外范围。 -/
  taxesIncludedInGoodsOrServicesPriceExcluded : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art16GoodsServicesTaxException :
    LegalModel (GoodsServicesTaxExceptionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_011", "1986-09-05"⟩ 16 "1"
       "外交代表免纳捐税，但下列各项除外：\n（一）通常计入商品价格或者服务价格内的捐税；\n（二）有关遗产的各种捐税，但外交代表亡故，其在中国境内的动产不在此限；\n（三）对来源于中国境内的私人收入所征的捐税；\n（四）为其提供特定服务所收的费用。"
     methods := [.literal]
     conclusion := "通常计入商品价格或者服务价格内的捐税属于免税除外范围的，第16条第(一)项要求成立；否则不成立。"
     scopeNote := "只核第16条第(一)项：通常计入商品或服务价格内捐税的认定由外部事实或有权解释核定。"
     externalFacts := ["捐税是否通常计入商品价格或者服务价格内。"] },
   fun f => f.taxesIncludedInGoodsOrServicesPriceExcluded⟩

theorem art16_goods_services_tax_exception_iff (f : GoodsServicesTaxExceptionFacts) :
    art16GoodsServicesTaxException.expected f = .established ↔
      f.taxesIncludedInGoodsOrServicesPriceExcluded = .established := by
  unfold art16GoodsServicesTaxException
  rfl

theorem art16_goods_services_tax_exception_negated_iff (f : GoodsServicesTaxExceptionFacts) :
    art16GoodsServicesTaxException.expected f = .negated ↔
      f.taxesIncludedInGoodsOrServicesPriceExcluded = .negated := by
  unfold art16GoodsServicesTaxException
  rfl

theorem art16_goods_services_tax_exception_edges :
    art16GoodsServicesTaxException.expected ⟨.established⟩ = .established ∧
    art16GoodsServicesTaxException.expected ⟨.negated⟩ = .negated ∧
    art16GoodsServicesTaxException.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure EstateTaxExceptionFacts where
  /-- 有关遗产的各种捐税属于除外范围（外交代表亡故其在中国境内动产不在此限）。 -/
  estateTaxesExcludedExceptPRCMovablePropertyOnDeath : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art16EstateTaxException :
    LegalModel (EstateTaxExceptionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_011", "1986-09-05"⟩ 16 "1"
       "外交代表免纳捐税，但下列各项除外：\n（一）通常计入商品价格或者服务价格内的捐税；\n（二）有关遗产的各种捐税，但外交代表亡故，其在中国境内的动产不在此限；\n（三）对来源于中国境内的私人收入所征的捐税；\n（四）为其提供特定服务所收的费用。"
     methods := [.literal]
     conclusion := "有关遗产的各种捐税属于除外范围（外交代表亡故其在中国境内动产不在此限）的，第16条第(二)项要求成立；否则不成立。"
     scopeNote := "只核第16条第(二)项：遗产捐税及外交代表亡故时境内动产的认定由外部事实或有权解释核定。"
     externalFacts := ["是否有关遗产的各种捐税属于除外范围，外交代表亡故时其在中国境内的动产是否不在此限。"] },
   fun f => f.estateTaxesExcludedExceptPRCMovablePropertyOnDeath⟩

theorem art16_estate_tax_exception_iff (f : EstateTaxExceptionFacts) :
    art16EstateTaxException.expected f = .established ↔
      f.estateTaxesExcludedExceptPRCMovablePropertyOnDeath = .established := by
  unfold art16EstateTaxException
  rfl

theorem art16_estate_tax_exception_negated_iff (f : EstateTaxExceptionFacts) :
    art16EstateTaxException.expected f = .negated ↔
      f.estateTaxesExcludedExceptPRCMovablePropertyOnDeath = .negated := by
  unfold art16EstateTaxException
  rfl

theorem art16_estate_tax_exception_edges :
    art16EstateTaxException.expected ⟨.established⟩ = .established ∧
    art16EstateTaxException.expected ⟨.negated⟩ = .negated ∧
    art16EstateTaxException.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure PrivateIncomeTaxExceptionFacts where
  /-- 对来源于中国境内的私人收入所征的捐税属于除外范围。 -/
  taxesOnPrivateIncomeFromPRCExcluded : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art16PrivateIncomeTaxException :
    LegalModel (PrivateIncomeTaxExceptionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_011", "1986-09-05"⟩ 16 "1"
       "外交代表免纳捐税，但下列各项除外：\n（一）通常计入商品价格或者服务价格内的捐税；\n（二）有关遗产的各种捐税，但外交代表亡故，其在中国境内的动产不在此限；\n（三）对来源于中国境内的私人收入所征的捐税；\n（四）为其提供特定服务所收的费用。"
     methods := [.literal]
     conclusion := "对来源于中国境内的私人收入所征捐税属于除外范围的，第16条第(三)项要求成立；否则不成立。"
     scopeNote := "只核第16条第(三)项：来源于中国境内私人收入及所征捐税的认定由外部事实或有权解释核定。"
     externalFacts := ["是否对来源于中国境内的私人收入所征的捐税属于除外范围。"] },
   fun f => f.taxesOnPrivateIncomeFromPRCExcluded⟩

theorem art16_private_income_tax_exception_iff (f : PrivateIncomeTaxExceptionFacts) :
    art16PrivateIncomeTaxException.expected f = .established ↔
      f.taxesOnPrivateIncomeFromPRCExcluded = .established := by
  unfold art16PrivateIncomeTaxException
  rfl

theorem art16_private_income_tax_exception_negated_iff (f : PrivateIncomeTaxExceptionFacts) :
    art16PrivateIncomeTaxException.expected f = .negated ↔
      f.taxesOnPrivateIncomeFromPRCExcluded = .negated := by
  unfold art16PrivateIncomeTaxException
  rfl

theorem art16_private_income_tax_exception_edges :
    art16PrivateIncomeTaxException.expected ⟨.established⟩ = .established ∧
    art16PrivateIncomeTaxException.expected ⟨.negated⟩ = .negated ∧
    art16PrivateIncomeTaxException.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure SpecificServiceFeeExceptionFacts where
  /-- 为其提供特定服务所收的费用属于除外范围。 -/
  feesForSpecificServicesExcluded : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art16SpecificServiceFeeException :
    LegalModel (SpecificServiceFeeExceptionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_011", "1986-09-05"⟩ 16 "1"
       "外交代表免纳捐税，但下列各项除外：\n（一）通常计入商品价格或者服务价格内的捐税；\n（二）有关遗产的各种捐税，但外交代表亡故，其在中国境内的动产不在此限；\n（三）对来源于中国境内的私人收入所征的捐税；\n（四）为其提供特定服务所收的费用。"
     methods := [.literal]
     conclusion := "为其提供特定服务所收费用属于除外范围的，第16条第(四)项要求成立；否则不成立。"
     scopeNote := "只核第16条第(四)项：特定服务及其所收费用的认定由外部事实或有权解释核定。"
     externalFacts := ["是否为其提供特定服务所收的费用属于除外范围。"] },
   fun f => f.feesForSpecificServicesExcluded⟩

theorem art16_specific_service_fee_exception_iff (f : SpecificServiceFeeExceptionFacts) :
    art16SpecificServiceFeeException.expected f = .established ↔
      f.feesForSpecificServicesExcluded = .established := by
  unfold art16SpecificServiceFeeException
  rfl

theorem art16_specific_service_fee_exception_negated_iff (f : SpecificServiceFeeExceptionFacts) :
    art16SpecificServiceFeeException.expected f = .negated ↔
      f.feesForSpecificServicesExcluded = .negated := by
  unfold art16SpecificServiceFeeException
  rfl

theorem art16_specific_service_fee_exception_edges :
    art16SpecificServiceFeeException.expected ⟨.established⟩ = .established ∧
    art16SpecificServiceFeeException.expected ⟨.negated⟩ = .negated ∧
    art16SpecificServiceFeeException.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art16ExemptionPrinciple.reading.source.provision.article.base,
        art16ExemptionPrinciple.reading.source.provision.paragraph),
     (art16GoodsServicesTaxException.reading.source.provision.article.base,
        art16GoodsServicesTaxException.reading.source.provision.paragraph),
     (art16EstateTaxException.reading.source.provision.article.base,
        art16EstateTaxException.reading.source.provision.paragraph),
     (art16PrivateIncomeTaxException.reading.source.provision.article.base,
        art16PrivateIncomeTaxException.reading.source.provision.paragraph),
     (art16SpecificServiceFeeException.reading.source.provision.article.base,
        art16SpecificServiceFeeException.reading.source.provision.paragraph)] =
      [(16, "1"), (16, "1"), (16, "1"), (16, "1"), (16, "1")] := rfl

end CnLaw.Semantics.Constitutional.DiplomaticPrivileges.DiplomaticAgentTaxExceptions
