import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国保险法》第三十一条：保险利益的人员范围与合同无效

现行《中华人民共和国保险法》（`cn_03_010`，2015-04-24 修正并施行）第三十一条：

投保人对下列人员具有保险利益：

（一）本人；

（二）配偶、子女、父母；

（三）前项以外与投保人有抚养、赡养或者扶养关系的家庭其他成员、近亲属；

（四）与投保人有劳动关系的劳动者。

除前款规定外，被保险人同意投保人为其订立合同的，视为投保人对被保险人具有保险利益。

订立合同时，投保人对被保险人不具有保险利益的，合同无效。

本模块分款核验第31条：
- 第1款：属于第(一)至(四)项之一 → 投保人具有保险利益。
- 第2款：非前款人员 ∧ 被保险人同意投保人为其订立合同 → 视为具有保险利益。
- 第3款：订立合同时 ∧ 投保人对被保险人不具有保险利益 → 合同无效。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CivilCommercial.Insurance.InsuranceInterest

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 31, "1"⟩
  quotation := "投保人对下列人员具有保险利益：\n（一）本人；\n（二）配偶、子女、父母；\n（三）前项以外与投保人有抚养、赡养或者扶养关系的家庭其他成员、近亲属；\n（四）与投保人有劳动关系的劳动者。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 31, "2"⟩
  quotation := "除前款规定外，被保险人同意投保人为其订立合同的，视为投保人对被保险人具有保险利益。"

@[legal_source] def paragraph3Text : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 31, "3"⟩
  quotation := "订立合同时，投保人对被保险人不具有保险利益的，合同无效。"

@[legal_model] structure StatutoryInsuranceInterestFacts where
  /-- 第(一)项：本人。 -/
  isSelf : FactStatus
  /-- 第(二)项：配偶、子女、父母。 -/
  isSpouseChildOrParent : FactStatus
  /-- 第(三)项：前项以外与投保人有抚养、赡养或者扶养关系的家庭其他成员、近亲属。 -/
  isSupportedFamilyMemberOrCloseRelative : FactStatus
  /-- 第(四)项：与投保人有劳动关系的劳动者。 -/
  isEmployeeWithLaborRelationship : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art31StatutoryInsuranceInterest :
    LegalModel (StatutoryInsuranceInterestFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "属于第(一)至(四)项所列人员之一的，投保人对该人员具有保险利益，第31条第1款要求成立；四项均不属于的不成立。"
     scopeNote := "只核第31条第1款列举范围：各项身份关系的认定由外部事实或有权解释核定。"
     externalFacts := ["被保险人是否属于本人、配偶子女父母、有抚养赡养扶养关系的家庭其他成员或近亲属、与投保人有劳动关系的劳动者之一。"] },
   fun f =>
     ((f.isSelf.or f.isSpouseChildOrParent).or
        f.isSupportedFamilyMemberOrCloseRelative).or
        f.isEmployeeWithLaborRelationship⟩

theorem art31_statutory_insurance_interest_iff (f : StatutoryInsuranceInterestFacts) :
    art31StatutoryInsuranceInterest.expected f = .established ↔
      (f.isSelf = .established ∨
        f.isSpouseChildOrParent = .established ∨
        f.isSupportedFamilyMemberOrCloseRelative = .established ∨
        f.isEmployeeWithLaborRelationship = .established) := by
  unfold art31StatutoryInsuranceInterest
  simp only [FactStatus.or_eq_established_iff]
  grind

theorem art31_statutory_insurance_interest_negated_iff (f : StatutoryInsuranceInterestFacts) :
    art31StatutoryInsuranceInterest.expected f = .negated ↔
      (f.isSelf = .negated ∧
        f.isSpouseChildOrParent = .negated ∧
        f.isSupportedFamilyMemberOrCloseRelative = .negated ∧
        f.isEmployeeWithLaborRelationship = .negated) := by
  unfold art31StatutoryInsuranceInterest
  simp only [FactStatus.or_eq_negated_iff]
  grind

theorem art31_statutory_insurance_interest_edges :
    art31StatutoryInsuranceInterest.expected ⟨.established, .negated, .negated, .negated⟩ = .established ∧
    art31StatutoryInsuranceInterest.expected ⟨.negated, .established, .negated, .negated⟩ = .established ∧
    art31StatutoryInsuranceInterest.expected ⟨.negated, .negated, .established, .negated⟩ = .established ∧
    art31StatutoryInsuranceInterest.expected ⟨.negated, .negated, .negated, .established⟩ = .established ∧
    art31StatutoryInsuranceInterest.expected ⟨.negated, .negated, .negated, .negated⟩ = .negated ∧
    art31StatutoryInsuranceInterest.expected ⟨.undetermined, .negated, .negated, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure DeemedInsuranceInterestFacts where
  /-- 被保险人属于前款规定以外的人员。 -/
  outsidePrecedingParagraphPersons : FactStatus
  /-- 被保险人同意投保人为其订立合同。 -/
  insuredConsentsToPolicyholderContract : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art31DeemedInsuranceInterest :
    LegalModel (DeemedInsuranceInterestFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "被保险人属于前款人员之外 ∧ 被保险人同意投保人为其订立合同的，视为投保人对被保险人具有保险利益，第31条第2款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第31条第2款两要件：前款范围外与被保险人同意的认定由外部事实或有权解释核定。"
     externalFacts := ["被保险人是否属于前款规定以外的人员，被保险人是否同意投保人为其订立合同。"] },
   fun f =>
     f.outsidePrecedingParagraphPersons.and f.insuredConsentsToPolicyholderContract⟩

theorem art31_deemed_insurance_interest_iff (f : DeemedInsuranceInterestFacts) :
    art31DeemedInsuranceInterest.expected f = .established ↔
      (f.outsidePrecedingParagraphPersons = .established ∧
        f.insuredConsentsToPolicyholderContract = .established) := by
  unfold art31DeemedInsuranceInterest
  simp only [FactStatus.and_eq_established_iff]

theorem art31_deemed_insurance_interest_negated_iff (f : DeemedInsuranceInterestFacts) :
    art31DeemedInsuranceInterest.expected f = .negated ↔
      (f.outsidePrecedingParagraphPersons = .negated ∨
        f.insuredConsentsToPolicyholderContract = .negated) := by
  unfold art31DeemedInsuranceInterest
  simp only [FactStatus.and_eq_negated_iff]

theorem art31_deemed_insurance_interest_edges :
    art31DeemedInsuranceInterest.expected ⟨.established, .established⟩ = .established ∧
    art31DeemedInsuranceInterest.expected ⟨.negated, .established⟩ = .negated ∧
    art31DeemedInsuranceInterest.expected ⟨.established, .negated⟩ = .negated ∧
    art31DeemedInsuranceInterest.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure ContractVoidForLackOfInterestFacts where
  /-- 订立合同时。 -/
  atConclusionOfContract : FactStatus
  /-- 投保人对被保险人不具有保险利益。 -/
  policyholderLacksInsuranceInterest : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art31ContractVoidForLackOfInterest :
    LegalModel (ContractVoidForLackOfInterestFacts → FactStatus) :=
  ⟨{ source := paragraph3Text, methods := [.literal]
     conclusion := "订立合同时 ∧ 投保人对被保险人不具有保险利益的，合同无效，第31条第3款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第31条第3款两要件：订立合同时点与保险利益有无的认定由外部事实或有权解释核定。"
     externalFacts := ["是否在订立合同时，投保人对被保险人是否不具有保险利益。"] },
   fun f =>
     f.atConclusionOfContract.and f.policyholderLacksInsuranceInterest⟩

theorem art31_contract_void_for_lack_of_interest_iff (f : ContractVoidForLackOfInterestFacts) :
    art31ContractVoidForLackOfInterest.expected f = .established ↔
      (f.atConclusionOfContract = .established ∧
        f.policyholderLacksInsuranceInterest = .established) := by
  unfold art31ContractVoidForLackOfInterest
  simp only [FactStatus.and_eq_established_iff]

theorem art31_contract_void_for_lack_of_interest_negated_iff (f : ContractVoidForLackOfInterestFacts) :
    art31ContractVoidForLackOfInterest.expected f = .negated ↔
      (f.atConclusionOfContract = .negated ∨
        f.policyholderLacksInsuranceInterest = .negated) := by
  unfold art31ContractVoidForLackOfInterest
  simp only [FactStatus.and_eq_negated_iff]

theorem art31_contract_void_for_lack_of_interest_edges :
    art31ContractVoidForLackOfInterest.expected ⟨.established, .established⟩ = .established ∧
    art31ContractVoidForLackOfInterest.expected ⟨.negated, .established⟩ = .negated ∧
    art31ContractVoidForLackOfInterest.expected ⟨.established, .negated⟩ = .negated ∧
    art31ContractVoidForLackOfInterest.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art31StatutoryInsuranceInterest.reading.source.provision.article.base,
        art31StatutoryInsuranceInterest.reading.source.provision.paragraph),
     (art31DeemedInsuranceInterest.reading.source.provision.article.base,
        art31DeemedInsuranceInterest.reading.source.provision.paragraph),
     (art31ContractVoidForLackOfInterest.reading.source.provision.article.base,
        art31ContractVoidForLackOfInterest.reading.source.provision.paragraph)] =
      [(31, "1"), (31, "2"), (31, "3")] := rfl

end CnLaw.Semantics.CivilCommercial.Insurance.InsuranceInterest
