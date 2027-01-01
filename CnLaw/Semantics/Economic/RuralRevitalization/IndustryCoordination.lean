import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国乡村振兴促进法》第五十六条：城乡产业协同发展与联农带农

现行《中华人民共和国乡村振兴促进法》（`cn_05_060`，2021-04-29 通过，2021-06-01 施行）第五十六条：

县级以上人民政府应当采取措施促进城乡产业协同发展，在保障农民主体地位的基础上健全联农带农激励机制，实现乡村经济多元化和农业全产业链发展。

本模块核验第56条三项并列要求：促进城乡产业协同发展、在保障农民主体地位的基础上健全联农带农激励机制、实现乡村经济多元化和农业全产业链发展。
本模块不认定立法缺陷；各项要求是否履行，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.RuralRevitalization.IndustryCoordination

open CnLaw CnLaw.Organization

@[legal_model] structure Art56Facts where
  /-- 采取措施促进城乡产业协同发展。 -/
  takesMeasuresToPromoteCoordinatedUrbanRuralIndustrialDevelopment : FactStatus
  /-- 在保障农民主体地位的基础上健全联农带农激励机制。 -/
  establishesFarmerLinkingIncentiveMechanismOnBasisOfSafeguardingFarmersPrincipalStatus : FactStatus
  /-- 实现乡村经济多元化和农业全产业链发展。 -/
  achievesDiversifiedRuralEconomyAndWholeAgriculturalIndustryChainDevelopment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art56 :
    LegalModel (Art56Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_060", "2021-04-29"⟩ 56 "1"
       "县级以上人民政府应当采取措施促进城乡产业协同发展，在保障农民主体地位的基础上健全联农带农激励机制，实现乡村经济多元化和农业全产业链发展。"
     methods := [.literal]
     conclusion := "第56条三项要求全部成立的，第56条要求成立；任一项不成立的不成立。"
     scopeNote := "只核第56条三项要求：城乡产业协同发展、在保障农民主体地位基础上健全联农带农激励机制、乡村经济多元化和农业全产业链发展的认定由外部事实或有权解释核定；“县级以上人民政府”为责任主体，不另作主体类型门控。"
     externalFacts := ["是否采取措施促进城乡产业协同发展", "是否在保障农民主体地位的基础上健全联农带农激励机制", "是否实现乡村经济多元化和农业全产业链发展"] },
   fun f =>
     f.takesMeasuresToPromoteCoordinatedUrbanRuralIndustrialDevelopment.and
       (f.establishesFarmerLinkingIncentiveMechanismOnBasisOfSafeguardingFarmersPrincipalStatus.and
         f.achievesDiversifiedRuralEconomyAndWholeAgriculturalIndustryChainDevelopment)⟩

theorem art56_iff (f : Art56Facts) :
    art56.expected f = .established ↔
      (f.takesMeasuresToPromoteCoordinatedUrbanRuralIndustrialDevelopment = .established ∧
        f.establishesFarmerLinkingIncentiveMechanismOnBasisOfSafeguardingFarmersPrincipalStatus = .established ∧
        f.achievesDiversifiedRuralEconomyAndWholeAgriculturalIndustryChainDevelopment = .established) := by
  unfold art56
  simp only [FactStatus.and_eq_established_iff]

theorem art56_negated_iff (f : Art56Facts) :
    art56.expected f = .negated ↔
      (f.takesMeasuresToPromoteCoordinatedUrbanRuralIndustrialDevelopment = .negated ∨
        f.establishesFarmerLinkingIncentiveMechanismOnBasisOfSafeguardingFarmersPrincipalStatus = .negated ∨
        f.achievesDiversifiedRuralEconomyAndWholeAgriculturalIndustryChainDevelopment = .negated) := by
  unfold art56
  simp only [FactStatus.and_eq_negated_iff]

theorem art56_edges :
    art56.expected ⟨.established, .established, .established⟩ = .established ∧
    art56.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art56.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art56.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art56.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    (art56.reading.source.provision.article.base,
      art56.reading.source.provision.paragraph) = (56, "1") := rfl

end CnLaw.Semantics.Economic.RuralRevitalization.IndustryCoordination
