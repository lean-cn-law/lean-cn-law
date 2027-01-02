import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国领事特权与豁免条例》第十七条：领事官员及行政技术人员免纳捐税、例外与服务人员工资

现行《中华人民共和国领事特权与豁免条例》（`cn_02_019`，1990-10-30 通过并施行）第十七条：

领事官员和领馆行政技术人员免纳捐税，但下列各项除外：

（一）通常计入商品价格或者服务价格内的捐税；

（二）对在中国境内私有不动产所征的捐税，但用作领馆馆舍的不在此限；

（三）有关遗产的各种捐税，但领事官员亡故，其在中国境内的动产的有关遗产的各种捐税免纳；

（四）对来源于中国境内的私人收入所征的捐税；

（五）为其提供特定服务所收的费用。

领馆服务人员在领馆服务所得工资，免纳捐税。

本模块核验第17条免税原则、五项例外及第2款服务人员工资免税。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。
-/

namespace CnLaw.Semantics.Constitutional.ConsularPrivileges.TaxExemptionsAndExceptions

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_019", "1990-10-30", 17, "1"⟩
  quotation := "领事官员和领馆行政技术人员免纳捐税，但下列各项除外：\n（一）通常计入商品价格或者服务价格内的捐税；\n（二）对在中国境内私有不动产所征的捐税，但用作领馆馆舍的不在此限；\n（三）有关遗产的各种捐税，但领事官员亡故，其在中国境内的动产的有关遗产的各种捐税免纳；\n（四）对来源于中国境内的私人收入所征的捐税；\n（五）为其提供特定服务所收的费用。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_019", "1990-10-30", 17, "2"⟩
  quotation := "领馆服务人员在领馆服务所得工资，免纳捐税。"

@[legal_model] structure PrincipleFacts where
  /-- 领事官员和领馆行政技术人员免纳捐税（除第17条所列各项外）。 -/
  officersAndAdminTechnicalStaffExemptFromDutiesAndTaxes : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17ExemptionPrinciple :
    LegalModel (PrincipleFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "领事官员和领馆行政技术人员免纳捐税原则成立时，第17条第1款免税原则成立；否则不成立。"
     scopeNote := "只核第17条第1款免税原则：人员类别与免税范围的认定由外部事实或有权解释核定。"
     externalFacts := ["领事官员和领馆行政技术人员是否免纳捐税。"] },
   fun f => f.officersAndAdminTechnicalStaffExemptFromDutiesAndTaxes⟩

theorem art17_exemption_principle_iff (f : PrincipleFacts) :
    art17ExemptionPrinciple.expected f = .established ↔
      f.officersAndAdminTechnicalStaffExemptFromDutiesAndTaxes = .established := by
  unfold art17ExemptionPrinciple
  rfl

theorem art17_exemption_principle_negated_iff (f : PrincipleFacts) :
    art17ExemptionPrinciple.expected f = .negated ↔
      f.officersAndAdminTechnicalStaffExemptFromDutiesAndTaxes = .negated := by
  unfold art17ExemptionPrinciple
  rfl

theorem art17_exemption_principle_edges :
    art17ExemptionPrinciple.expected ⟨.established⟩ = .established ∧
    art17ExemptionPrinciple.expected ⟨.negated⟩ = .negated ∧
    art17ExemptionPrinciple.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure Item1Facts where
  /-- 通常计入商品价格或者服务价格内的捐税属于除外范围。 -/
  goodsServicesPriceTaxesExcluded : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17Item1 :
    LegalModel (Item1Facts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "通常计入商品或服务价格内捐税属于除外范围的，第17条第(一)项要求成立；否则不成立。"
     scopeNote := "只核第17条第(一)项：商品或服务价格内含捐税的认定由外部事实或有权解释核定。"
     externalFacts := ["捐税是否通常计入商品价格或者服务价格内。"] },
   fun f => f.goodsServicesPriceTaxesExcluded⟩

theorem art17_item1_iff (f : Item1Facts) :
    art17Item1.expected f = .established ↔ f.goodsServicesPriceTaxesExcluded = .established := by
  unfold art17Item1
  rfl

theorem art17_item1_negated_iff (f : Item1Facts) :
    art17Item1.expected f = .negated ↔ f.goodsServicesPriceTaxesExcluded = .negated := by
  unfold art17Item1
  rfl

theorem art17_item1_edges :
    art17Item1.expected ⟨.established⟩ = .established ∧
    art17Item1.expected ⟨.negated⟩ = .negated ∧
    art17Item1.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure Item2Facts where
  /-- 对在中国境内私有不动产所征的捐税属于除外范围（用作领馆馆舍的不在此限）。 -/
  privateRealPropertyTaxesExcludedExceptConsularPremises : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17Item2 :
    LegalModel (Item2Facts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "对在中国境内私有不动产所征捐税属于除外范围（用作领馆馆舍不在此限）的，第17条第(二)项要求成立；否则不成立。"
     scopeNote := "只核第17条第(二)项：私有不动产及用作领馆馆舍的认定由外部事实或有权解释核定。"
     externalFacts := ["对在中国境内私有不动产所征捐税是否属于除外范围，是否用作领馆馆舍。"] },
   fun f => f.privateRealPropertyTaxesExcludedExceptConsularPremises⟩

theorem art17_item2_iff (f : Item2Facts) :
    art17Item2.expected f = .established ↔
      f.privateRealPropertyTaxesExcludedExceptConsularPremises = .established := by
  unfold art17Item2
  rfl

theorem art17_item2_negated_iff (f : Item2Facts) :
    art17Item2.expected f = .negated ↔
      f.privateRealPropertyTaxesExcludedExceptConsularPremises = .negated := by
  unfold art17Item2
  rfl

theorem art17_item2_edges :
    art17Item2.expected ⟨.established⟩ = .established ∧
    art17Item2.expected ⟨.negated⟩ = .negated ∧
    art17Item2.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure Item3Facts where
  /-- 有关遗产的各种捐税属于除外范围（领事官员亡故时境内动产遗产捐税免纳）。 -/
  estateTaxesExcludedExceptMovablePropertyOnConsularOfficerDeath : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17Item3 :
    LegalModel (Item3Facts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "有关遗产的各种捐税属于除外范围（但领事官员亡故时其境内动产遗产捐税免纳）的，第17条第(三)项要求成立；否则不成立。"
     scopeNote := "只核第17条第(三)项：遗产捐税及领事官员亡故时境内动产的认定由外部事实或有权解释核定。"
     externalFacts := ["有关遗产的各种捐税是否属于除外范围，领事官员亡故时其在中国境内的动产的遗产捐税是否免纳。"] },
   fun f => f.estateTaxesExcludedExceptMovablePropertyOnConsularOfficerDeath⟩

theorem art17_item3_iff (f : Item3Facts) :
    art17Item3.expected f = .established ↔
      f.estateTaxesExcludedExceptMovablePropertyOnConsularOfficerDeath = .established := by
  unfold art17Item3
  rfl

theorem art17_item3_negated_iff (f : Item3Facts) :
    art17Item3.expected f = .negated ↔
      f.estateTaxesExcludedExceptMovablePropertyOnConsularOfficerDeath = .negated := by
  unfold art17Item3
  rfl

theorem art17_item3_edges :
    art17Item3.expected ⟨.established⟩ = .established ∧
    art17Item3.expected ⟨.negated⟩ = .negated ∧
    art17Item3.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure Item4Facts where
  /-- 对来源于中国境内的私人收入所征的捐税属于除外范围。 -/
  privateIncomeTaxesExcluded : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17Item4 :
    LegalModel (Item4Facts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "对来源于中国境内的私人收入所征捐税属于除外范围的，第17条第(四)项要求成立；否则不成立。"
     scopeNote := "只核第17条第(四)项：来源于中国境内私人收入的认定由外部事实或有权解释核定。"
     externalFacts := ["是否对来源于中国境内的私人收入所征的捐税属于除外范围。"] },
   fun f => f.privateIncomeTaxesExcluded⟩

theorem art17_item4_iff (f : Item4Facts) :
    art17Item4.expected f = .established ↔ f.privateIncomeTaxesExcluded = .established := by
  unfold art17Item4
  rfl

theorem art17_item4_negated_iff (f : Item4Facts) :
    art17Item4.expected f = .negated ↔ f.privateIncomeTaxesExcluded = .negated := by
  unfold art17Item4
  rfl

theorem art17_item4_edges :
    art17Item4.expected ⟨.established⟩ = .established ∧
    art17Item4.expected ⟨.negated⟩ = .negated ∧
    art17Item4.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure Item5Facts where
  /-- 为其提供特定服务所收的费用属于除外范围。 -/
  specificServiceFeesExcluded : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17Item5 :
    LegalModel (Item5Facts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "为其提供特定服务所收费用属于除外范围的，第17条第(五)项要求成立；否则不成立。"
     scopeNote := "只核第17条第(五)项：特定服务及所收费用的认定由外部事实或有权解释核定。"
     externalFacts := ["是否为其提供特定服务所收的费用属于除外范围。"] },
   fun f => f.specificServiceFeesExcluded⟩

theorem art17_item5_iff (f : Item5Facts) :
    art17Item5.expected f = .established ↔ f.specificServiceFeesExcluded = .established := by
  unfold art17Item5
  rfl

theorem art17_item5_negated_iff (f : Item5Facts) :
    art17Item5.expected f = .negated ↔ f.specificServiceFeesExcluded = .negated := by
  unfold art17Item5
  rfl

theorem art17_item5_edges :
    art17Item5.expected ⟨.established⟩ = .established ∧
    art17Item5.expected ⟨.negated⟩ = .negated ∧
    art17Item5.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure ServiceStaffWagesFacts where
  /-- 领馆服务人员在领馆服务所得工资免纳捐税。 -/
  serviceStaffWagesExemptFromTax : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17ServiceStaffWages :
    LegalModel (ServiceStaffWagesFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "领馆服务人员在领馆服务所得工资免纳捐税的，第17条第2款要求成立；否则不成立。"
     scopeNote := "只核第17条第2款：领馆服务人员身份及服务所得工资的认定由外部事实或有权解释核定。"
     externalFacts := ["领馆服务人员在领馆服务所得工资是否免纳捐税。"] },
   fun f => f.serviceStaffWagesExemptFromTax⟩

theorem art17_service_staff_wages_iff (f : ServiceStaffWagesFacts) :
    art17ServiceStaffWages.expected f = .established ↔
      f.serviceStaffWagesExemptFromTax = .established := by
  unfold art17ServiceStaffWages
  rfl

theorem art17_service_staff_wages_negated_iff (f : ServiceStaffWagesFacts) :
    art17ServiceStaffWages.expected f = .negated ↔
      f.serviceStaffWagesExemptFromTax = .negated := by
  unfold art17ServiceStaffWages
  rfl

theorem art17_service_staff_wages_edges :
    art17ServiceStaffWages.expected ⟨.established⟩ = .established ∧
    art17ServiceStaffWages.expected ⟨.negated⟩ = .negated ∧
    art17ServiceStaffWages.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art17ExemptionPrinciple.reading.source.provision.article.base,
        art17ExemptionPrinciple.reading.source.provision.paragraph),
     (art17Item1.reading.source.provision.article.base, art17Item1.reading.source.provision.paragraph),
     (art17Item2.reading.source.provision.article.base, art17Item2.reading.source.provision.paragraph),
     (art17Item3.reading.source.provision.article.base, art17Item3.reading.source.provision.paragraph),
     (art17Item4.reading.source.provision.article.base, art17Item4.reading.source.provision.paragraph),
     (art17Item5.reading.source.provision.article.base, art17Item5.reading.source.provision.paragraph),
     (art17ServiceStaffWages.reading.source.provision.article.base,
        art17ServiceStaffWages.reading.source.provision.paragraph)] =
      [(17, "1"), (17, "1"), (17, "1"), (17, "1"), (17, "1"), (17, "1"), (17, "2")] := rfl

end CnLaw.Semantics.Constitutional.ConsularPrivileges.TaxExemptionsAndExceptions
