import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国专利法》第一条：立法目的

现行《中华人民共和国专利法》（`cn_03_003`，2020-10-17 修正，2021-06-01 施行）第一条：

为了保护专利权人的合法权益，鼓励发明创造，推动发明创造的应用，提高创新能力，促进科学技术进步和经济社会发展，制定本法。

本模块核验第1条六项立法目的：保护专利权人合法权益、鼓励发明创造、推动发明创造应用、提高创新能力、促进科学技术进步、促进经济社会发展。
本模块不认定立法缺陷；立法目的是否实现，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentLegislativePurpose

open CnLaw CnLaw.Organization

@[legal_model] structure Art1Facts where
  /-- 保护专利权人的合法权益。 -/
  protectsLegitimateRightsAndInterestsOfPatentees : FactStatus
  /-- 鼓励发明创造。 -/
  encouragesInventionsAndCreations : FactStatus
  /-- 推动发明创造的应用。 -/
  promotesApplicationOfInventionsAndCreations : FactStatus
  /-- 提高创新能力。 -/
  improvesInnovationCapacity : FactStatus
  /-- 促进科学技术进步。 -/
  promotesScientificAndTechnologicalProgress : FactStatus
  /-- 促进经济社会发展。 -/
  promotesEconomicAndSocialDevelopment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1 :
    LegalModel (Art1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_003", "2020-10-17"⟩ 1 "1"
       "为了保护专利权人的合法权益，鼓励发明创造，推动发明创造的应用，提高创新能力，促进科学技术进步和经济社会发展，制定本法。"
     methods := [.literal]
     conclusion := "第1条六项立法目的均成立的，第1条目的要求成立；任一项不成立的不成立。"
     scopeNote := "只核第1条六项立法目的：专利权人合法权益、发明创造、创新能力及科技进步和经济社会发展实现情况的认定由外部事实或有权解释核定；本条规定立法目的，不直接设定具体权利义务。"
     externalFacts := ["是否保护专利权人的合法权益", "是否鼓励发明创造", "是否推动发明创造的应用", "是否提高创新能力", "是否促进科学技术进步", "是否促进经济社会发展"] },
   fun f =>
     (((f.protectsLegitimateRightsAndInterestsOfPatentees.and
        f.encouragesInventionsAndCreations).and
        (f.promotesApplicationOfInventionsAndCreations.and
          f.improvesInnovationCapacity)).and
        (f.promotesScientificAndTechnologicalProgress.and
          f.promotesEconomicAndSocialDevelopment))⟩

theorem art1_iff (f : Art1Facts) :
    art1.expected f = .established ↔
      (f.protectsLegitimateRightsAndInterestsOfPatentees = .established ∧
        f.encouragesInventionsAndCreations = .established ∧
        f.promotesApplicationOfInventionsAndCreations = .established ∧
        f.improvesInnovationCapacity = .established ∧
        f.promotesScientificAndTechnologicalProgress = .established ∧
        f.promotesEconomicAndSocialDevelopment = .established) := by
  unfold art1
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art1_negated_iff (f : Art1Facts) :
    art1.expected f = .negated ↔
      (f.protectsLegitimateRightsAndInterestsOfPatentees = .negated ∨
        f.encouragesInventionsAndCreations = .negated ∨
        f.promotesApplicationOfInventionsAndCreations = .negated ∨
        f.improvesInnovationCapacity = .negated ∨
        f.promotesScientificAndTechnologicalProgress = .negated ∨
        f.promotesEconomicAndSocialDevelopment = .negated) := by
  unfold art1
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art1_edges :
    art1.expected ⟨.established, .established, .established, .established, .established, .established⟩ = .established ∧
    art1.expected ⟨.negated, .established, .established, .established, .established, .established⟩ = .negated ∧
    art1.expected ⟨.established, .negated, .established, .established, .established, .established⟩ = .negated ∧
    art1.expected ⟨.established, .established, .negated, .established, .established, .established⟩ = .negated ∧
    art1.expected ⟨.established, .established, .established, .negated, .established, .established⟩ = .negated ∧
    art1.expected ⟨.established, .established, .established, .established, .negated, .established⟩ = .negated ∧
    art1.expected ⟨.established, .established, .established, .established, .established, .negated⟩ = .negated ∧
    art1.expected ⟨.undetermined, .established, .established, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    (art1.reading.source.provision.article.base,
      art1.reading.source.provision.paragraph) = (1, "1") := rfl

end CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentLegislativePurpose
