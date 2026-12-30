import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第九十二条：公民私人所有的财产的范围

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第九十二条：

本法所称公民私人所有的财产，是指下列财产：

（一）公民的合法收入、储蓄、房屋和其他生活资料；

（二）依法归个人、家庭所有的生产资料；

（三）个体户和私营企业的合法财产；

（四）依法归个人所有的股份、股票、债券和其他财产。

本模块核验第92条公民私人所有财产的四类范围：属于第（一）至（四）项财产之一的，属于公民私人所有的财产。
具体财产归属的事实判断、第91条公共财产范围与涉案财产性质的认定不在本模型（第91条另有模块）。

本模块不认定立法缺陷。“合法收入、储蓄、房屋和其他生活资料”“依法归个人、家庭所有的生产资料”“个体户和私营企业的合法财产”
“依法归个人所有的股份、股票、债券和其他财产”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalPrivatePropertyScope

open CnLaw CnLaw.Organization

/-! ## 第92条：公民私人所有财产的范围 -/

@[legal_model] structure PrivatePropertyScopeFacts where
  /-- （一）公民的合法收入、储蓄、房屋和其他生活资料。 -/
  lawfulIncomeSavingsHousingAndLivingMaterials : FactStatus
  /-- （二）依法归个人、家庭所有的生产资料。 -/
  meansOfProductionLawfullyOwnedByIndividualOrHousehold : FactStatus
  /-- （三）个体户和私营企业的合法财产。 -/
  lawfulPropertyOfSelfEmployedAndPrivateEnterprises : FactStatus
  /-- （四）依法归个人所有的股份、股票、债券和其他财产。 -/
  sharesStocksBondsAndOtherPropertyLawfullyOwned : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art92PrivateProperty :
    LegalModel (PrivatePropertyScopeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 92 "1"
       "本法所称公民私人所有的财产，是指下列财产：（一）公民的合法收入、储蓄、房屋和其他生活资料；（二）依法归个人、家庭所有的生产资料；（三）个体户和私营企业的合法财产；（四）依法归个人所有的股份、股票、债券和其他财产。"
     methods := [.literal]
     conclusion := "属于第92条第（一）至（四）项财产之一的，属于公民私人所有的财产；四项均不成立的，不属于。"
     scopeNote := "只核第92条公民私人所有财产的四类范围：“合法收入、储蓄、房屋和其他生活资料”“依法归个人、家庭所有的生产资料”“个体户和私营企业的合法财产”“依法归个人所有的股份、股票、债券和其他财产”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否属于第（一）至（四）项所列财产之一。"] },
   fun f =>
     ((f.lawfulIncomeSavingsHousingAndLivingMaterials.or
       f.meansOfProductionLawfullyOwnedByIndividualOrHousehold).or
       f.lawfulPropertyOfSelfEmployedAndPrivateEnterprises).or
       f.sharesStocksBondsAndOtherPropertyLawfullyOwned⟩

theorem art92_private_property_iff (f : PrivatePropertyScopeFacts) :
    art92PrivateProperty.expected f = .established ↔
      (f.lawfulIncomeSavingsHousingAndLivingMaterials = .established ∨
        f.meansOfProductionLawfullyOwnedByIndividualOrHousehold = .established ∨
        f.lawfulPropertyOfSelfEmployedAndPrivateEnterprises = .established ∨
        f.sharesStocksBondsAndOtherPropertyLawfullyOwned = .established) := by
  unfold art92PrivateProperty
  simp only [FactStatus.or_eq_established_iff]
  grind

theorem art92_private_property_negated_iff (f : PrivatePropertyScopeFacts) :
    art92PrivateProperty.expected f = .negated ↔
      (f.lawfulIncomeSavingsHousingAndLivingMaterials = .negated ∧
        f.meansOfProductionLawfullyOwnedByIndividualOrHousehold = .negated ∧
        f.lawfulPropertyOfSelfEmployedAndPrivateEnterprises = .negated ∧
        f.sharesStocksBondsAndOtherPropertyLawfullyOwned = .negated) := by
  unfold art92PrivateProperty
  simp only [FactStatus.or_eq_negated_iff]
  grind

theorem art92_private_property_edges :
    art92PrivateProperty.expected ⟨.established, .negated, .negated, .negated⟩ = .established ∧
    art92PrivateProperty.expected ⟨.negated, .established, .negated, .negated⟩ = .established ∧
    art92PrivateProperty.expected ⟨.negated, .negated, .established, .negated⟩ = .established ∧
    art92PrivateProperty.expected ⟨.negated, .negated, .negated, .established⟩ = .established ∧
    art92PrivateProperty.expected ⟨.negated, .negated, .negated, .negated⟩ = .negated ∧
    art92PrivateProperty.expected ⟨.undetermined, .negated, .negated, .negated⟩ = .undetermined ∧
    art92PrivateProperty.expected ⟨.negated, .negated, .negated, .established⟩ = .established := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art92PrivateProperty.reading.source.provision.article.base,
        art92PrivateProperty.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(92, "1")] := rfl

end CnLaw.Semantics.CriminalPrivatePropertyScope
