import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国乡村振兴促进法》第六十条：新型农业补贴政策体系

现行《中华人民共和国乡村振兴促进法》（`cn_05_060`，2021-04-29 通过，2021-06-01 施行）第六十条：

国家按照增加总量、优化存量、提高效能的原则，构建以高质量绿色发展为导向的新型农业补贴政策体系。

本模块核验第60条三项原则（增加总量、优化存量、提高效能）与构建高质量绿色发展导向的新型农业补贴政策体系四项合取。
本模块不认定立法缺陷；各项要求是否履行，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.RuralRevitalization.AgriculturalSubsidies

open CnLaw CnLaw.Organization

@[legal_model] structure Art60Facts where
  /-- 按照增加总量的原则。 -/
  adheresToPrincipleOfIncreasingTotalAmount : FactStatus
  /-- 按照优化存量的原则。 -/
  adheresToPrincipleOfOptimizingExistingStock : FactStatus
  /-- 按照提高效能的原则。 -/
  adheresToPrincipleOfImprovingEfficiency : FactStatus
  /-- 构建以高质量绿色发展为导向的新型农业补贴政策体系。 -/
  buildsNewAgriculturalSubsidyPolicySystemOrientedByHighQualityGreenDevelopment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art60 :
    LegalModel (Art60Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_060", "2021-04-29"⟩ 60 "1"
       "国家按照增加总量、优化存量、提高效能的原则，构建以高质量绿色发展为导向的新型农业补贴政策体系。"
     methods := [.literal]
     conclusion := "第60条三项原则及构建新型农业补贴政策体系全部成立的，第60条要求成立；任一项不成立的不成立。"
     scopeNote := "只核第60条三项原则与构建政策体系：“增加总量、优化存量、提高效能”“高质量绿色发展”及“新型农业补贴政策体系”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否按照增加总量原则", "是否按照优化存量原则", "是否按照提高效能原则", "是否构建以高质量绿色发展为导向的新型农业补贴政策体系"] },
   fun f =>
     (f.adheresToPrincipleOfIncreasingTotalAmount.and
        f.adheresToPrincipleOfOptimizingExistingStock).and
        (f.adheresToPrincipleOfImprovingEfficiency.and
          f.buildsNewAgriculturalSubsidyPolicySystemOrientedByHighQualityGreenDevelopment)⟩

theorem art60_iff (f : Art60Facts) :
    art60.expected f = .established ↔
      (f.adheresToPrincipleOfIncreasingTotalAmount = .established ∧
        f.adheresToPrincipleOfOptimizingExistingStock = .established ∧
        f.adheresToPrincipleOfImprovingEfficiency = .established ∧
        f.buildsNewAgriculturalSubsidyPolicySystemOrientedByHighQualityGreenDevelopment = .established) := by
  unfold art60
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art60_negated_iff (f : Art60Facts) :
    art60.expected f = .negated ↔
      (f.adheresToPrincipleOfIncreasingTotalAmount = .negated ∨
        f.adheresToPrincipleOfOptimizingExistingStock = .negated ∨
        f.adheresToPrincipleOfImprovingEfficiency = .negated ∨
        f.buildsNewAgriculturalSubsidyPolicySystemOrientedByHighQualityGreenDevelopment = .negated) := by
  unfold art60
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art60_edges :
    art60.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art60.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art60.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art60.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art60.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art60.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    (art60.reading.source.provision.article.base,
      art60.reading.source.provision.paragraph) = (60, "1") := rfl

end CnLaw.Semantics.Economic.RuralRevitalization.AgriculturalSubsidies
