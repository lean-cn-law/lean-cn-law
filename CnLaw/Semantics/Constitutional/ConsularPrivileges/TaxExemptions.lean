import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国领事特权与豁免条例》第五条：领馆馆舍和馆长寓所及公务规费免纳捐税

现行《中华人民共和国领事特权与豁免条例》（`cn_02_019`，1990-10-30 通过并施行）第五条：

领馆馆舍和馆长寓所免纳捐税，但为其提供特定服务所收的费用不在此限。

领馆办理公务所收规费和手续费免纳捐税。

本模块分款及分句核验第5条：
- 第1款免税原则：领馆馆舍和馆长寓所免纳捐税 → 免税原则要求成立。
- 第1款但书：为其提供特定服务所收费用不属于免税范围 → 但书要求成立。
- 第2款：领馆办理公务所收规费和手续费免纳捐税 → 第2款要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.ConsularPrivileges.TaxExemptions

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_019", "1990-10-30", 5, "1"⟩
  quotation := "领馆馆舍和馆长寓所免纳捐税，但为其提供特定服务所收的费用不在此限。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_019", "1990-10-30", 5, "2"⟩
  quotation := "领馆办理公务所收规费和手续费免纳捐税。"

@[legal_model] structure PremisesExemptionFacts where
  /-- 领馆馆舍和馆长寓所免纳捐税。 -/
  premisesAndResidenceExemptFromDutiesAndTaxes : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art5PremisesExemption :
    LegalModel (PremisesExemptionFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "领馆馆舍和馆长寓所免纳捐税的，第5条第1款免税原则要求成立；否则不成立。"
     scopeNote := "只核第5条第1款免税原则：领馆馆舍和馆长寓所范围与免纳捐税税种的认定由外部事实或有权解释核定。"
     externalFacts := ["领馆馆舍和馆长寓所是否免纳捐税。"] },
   fun f => f.premisesAndResidenceExemptFromDutiesAndTaxes⟩

theorem art5_premises_exemption_iff (f : PremisesExemptionFacts) :
    art5PremisesExemption.expected f = .established ↔
      f.premisesAndResidenceExemptFromDutiesAndTaxes = .established := by
  unfold art5PremisesExemption
  rfl

theorem art5_premises_exemption_negated_iff (f : PremisesExemptionFacts) :
    art5PremisesExemption.expected f = .negated ↔
      f.premisesAndResidenceExemptFromDutiesAndTaxes = .negated := by
  unfold art5PremisesExemption
  rfl

theorem art5_premises_exemption_edges :
    art5PremisesExemption.expected ⟨.established⟩ = .established ∧
    art5PremisesExemption.expected ⟨.negated⟩ = .negated ∧
    art5PremisesExemption.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure ServiceFeeExceptionFacts where
  /-- 为其提供特定服务所收的费用不属于免税范围。 -/
  specificServiceFeesExcludedFromExemption : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art5ServiceFeeException :
    LegalModel (ServiceFeeExceptionFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "为其提供特定服务所收费用不属于免税范围的，第5条第1款但书要求成立；否则不成立。"
     scopeNote := "只核第5条第1款但书：特定服务及所收费用的认定由外部事实或有权解释核定。"
     externalFacts := ["为其提供特定服务所收的费用是否不属于免税范围。"] },
   fun f => f.specificServiceFeesExcludedFromExemption⟩

theorem art5_service_fee_exception_iff (f : ServiceFeeExceptionFacts) :
    art5ServiceFeeException.expected f = .established ↔
      f.specificServiceFeesExcludedFromExemption = .established := by
  unfold art5ServiceFeeException
  rfl

theorem art5_service_fee_exception_negated_iff (f : ServiceFeeExceptionFacts) :
    art5ServiceFeeException.expected f = .negated ↔
      f.specificServiceFeesExcludedFromExemption = .negated := by
  unfold art5ServiceFeeException
  rfl

theorem art5_service_fee_exception_edges :
    art5ServiceFeeException.expected ⟨.established⟩ = .established ∧
    art5ServiceFeeException.expected ⟨.negated⟩ = .negated ∧
    art5ServiceFeeException.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure OfficialFeesExemptionFacts where
  /-- 领馆办理公务所收规费和手续费免纳捐税。 -/
  officialFeesAndChargesExemptFromDutiesAndTaxes : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art5OfficialFeesExemption :
    LegalModel (OfficialFeesExemptionFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "领馆办理公务所收规费和手续费免纳捐税的，第5条第2款要求成立；否则不成立。"
     scopeNote := "只核第5条第2款：规费和手续费范围及免纳捐税的认定由外部事实或有权解释核定。"
     externalFacts := ["领馆办理公务所收规费和手续费是否免纳捐税。"] },
   fun f => f.officialFeesAndChargesExemptFromDutiesAndTaxes⟩

theorem art5_official_fees_exemption_iff (f : OfficialFeesExemptionFacts) :
    art5OfficialFeesExemption.expected f = .established ↔
      f.officialFeesAndChargesExemptFromDutiesAndTaxes = .established := by
  unfold art5OfficialFeesExemption
  rfl

theorem art5_official_fees_exemption_negated_iff (f : OfficialFeesExemptionFacts) :
    art5OfficialFeesExemption.expected f = .negated ↔
      f.officialFeesAndChargesExemptFromDutiesAndTaxes = .negated := by
  unfold art5OfficialFeesExemption
  rfl

theorem art5_official_fees_exemption_edges :
    art5OfficialFeesExemption.expected ⟨.established⟩ = .established ∧
    art5OfficialFeesExemption.expected ⟨.negated⟩ = .negated ∧
    art5OfficialFeesExemption.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art5PremisesExemption.reading.source.provision.article.base,
        art5PremisesExemption.reading.source.provision.paragraph),
     (art5ServiceFeeException.reading.source.provision.article.base,
        art5ServiceFeeException.reading.source.provision.paragraph),
     (art5OfficialFeesExemption.reading.source.provision.article.base,
        art5OfficialFeesExemption.reading.source.provision.paragraph)] =
      [(5, "1"), (5, "1"), (5, "2")] := rfl

end CnLaw.Semantics.Constitutional.ConsularPrivileges.TaxExemptions
