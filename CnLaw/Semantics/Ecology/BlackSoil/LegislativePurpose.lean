import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国黑土地保护法》第一条：立法目的

现行《中华人民共和国黑土地保护法》（`cn_07_021`，2022-06-24 通过，2022-08-01 施行）第一条：

为了保护黑土地资源，稳步恢复提升黑土地基础地力，促进资源可持续利用，维护生态平衡，保障国家粮食安全，制定本法。

本模块核验第1条五项立法目的：保护黑土地资源、稳步恢复提升基础地力、促进资源可持续利用、维护生态平衡、保障国家粮食安全。
本模块不认定立法缺陷；立法目的是否实现，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.BlackSoil.LegislativePurpose

open CnLaw CnLaw.Organization

@[legal_model] structure Art1Facts where
  /-- 保护黑土地资源。 -/
  protectsBlackSoilResources : FactStatus
  /-- 稳步恢复提升黑土地基础地力。 -/
  steadilyRestoresAndImprovesBlackSoilBasicFertility : FactStatus
  /-- 促进资源可持续利用。 -/
  promotesSustainableResourceUtilization : FactStatus
  /-- 维护生态平衡。 -/
  maintainsEcologicalBalance : FactStatus
  /-- 保障国家粮食安全。 -/
  safeguardsNationalFoodSecurity : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1 :
    LegalModel (Art1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_021", "2022-06-24"⟩ 1 "1"
       "为了保护黑土地资源，稳步恢复提升黑土地基础地力，促进资源可持续利用，维护生态平衡，保障国家粮食安全，制定本法。"
     methods := [.literal]
     conclusion := "第1条五项立法目的均成立的，第1条目的要求成立；任一项不成立的不成立。"
     scopeNote := "只核第1条五项立法目的：黑土地资源、基础地力、可持续利用、生态平衡及粮食安全实现情况的认定由外部事实或有权解释核定；本条规定立法目的，不直接设定具体权利义务。"
     externalFacts := ["是否保护黑土地资源", "是否稳步恢复提升黑土地基础地力", "是否促进资源可持续利用", "是否维护生态平衡", "是否保障国家粮食安全"] },
   fun f =>
     ((f.protectsBlackSoilResources.and
        f.steadilyRestoresAndImprovesBlackSoilBasicFertility).and
        (f.promotesSustainableResourceUtilization.and
          f.maintainsEcologicalBalance)).and
        f.safeguardsNationalFoodSecurity⟩

theorem art1_iff (f : Art1Facts) :
    art1.expected f = .established ↔
      (f.protectsBlackSoilResources = .established ∧
        f.steadilyRestoresAndImprovesBlackSoilBasicFertility = .established ∧
        f.promotesSustainableResourceUtilization = .established ∧
        f.maintainsEcologicalBalance = .established ∧
        f.safeguardsNationalFoodSecurity = .established) := by
  unfold art1
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art1_negated_iff (f : Art1Facts) :
    art1.expected f = .negated ↔
      (f.protectsBlackSoilResources = .negated ∨
        f.steadilyRestoresAndImprovesBlackSoilBasicFertility = .negated ∨
        f.promotesSustainableResourceUtilization = .negated ∨
        f.maintainsEcologicalBalance = .negated ∨
        f.safeguardsNationalFoodSecurity = .negated) := by
  unfold art1
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art1_edges :
    art1.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art1.expected ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art1.expected ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art1.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art1.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art1.expected ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art1.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    (art1.reading.source.provision.article.base,
      art1.reading.source.provision.paragraph) = (1, "1") := rfl

end CnLaw.Semantics.BlackSoil.LegislativePurpose
