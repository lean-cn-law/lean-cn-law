import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国计量法》第十一条：计量检定原则

现行《中华人民共和国计量法》（`cn_05_005`，2018-10-26 第五次修正施行）第十一条：

计量检定工作应当按照经济合理的原则，就地就近进行。

本模块核验第11条：计量检定工作 ∧ 按照经济合理原则 ∧ 就地就近进行 → 第11条要求成立。
原则与就地就近的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.Metrology.VerificationPrinciples

open CnLaw CnLaw.Organization

@[legal_model] structure VerificationPrinciplesFacts where
  /-- 计量检定工作。 -/
  metrologyVerificationWork : FactStatus
  /-- 按照经济合理的原则。 -/
  followsEconomicReasonablenessPrinciple : FactStatus
  /-- 就地就近进行。 -/
  conductedOnSiteAndNearby : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art11VerificationPrinciples :
    LegalModel (VerificationPrinciplesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_005", "2018-10-26"⟩ 11 "1"
       "计量检定工作应当按照经济合理的原则，就地就近进行。"
     methods := [.literal]
     conclusion := "计量检定工作 ∧ 按照经济合理原则 ∧ 就地就近进行的，第11条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第11条三要件：检定工作、经济合理原则与就地就近进行的认定由外部事实或有权解释核定。"
     externalFacts := ["是否计量检定工作，是否按照经济合理的原则，是否就地就近进行。"] },
   fun f =>
     (f.metrologyVerificationWork.and
        f.followsEconomicReasonablenessPrinciple).and
        f.conductedOnSiteAndNearby⟩

theorem art11_verification_principles_iff (f : VerificationPrinciplesFacts) :
    art11VerificationPrinciples.expected f = .established ↔
      (f.metrologyVerificationWork = .established ∧
        f.followsEconomicReasonablenessPrinciple = .established ∧
        f.conductedOnSiteAndNearby = .established) := by
  unfold art11VerificationPrinciples
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art11_verification_principles_negated_iff (f : VerificationPrinciplesFacts) :
    art11VerificationPrinciples.expected f = .negated ↔
      (f.metrologyVerificationWork = .negated ∨
        f.followsEconomicReasonablenessPrinciple = .negated ∨
        f.conductedOnSiteAndNearby = .negated) := by
  unfold art11VerificationPrinciples
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art11_verification_principles_edges :
    art11VerificationPrinciples.expected ⟨.established, .established, .established⟩ = .established ∧
    art11VerificationPrinciples.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art11VerificationPrinciples.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art11VerificationPrinciples.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art11VerificationPrinciples.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art11VerificationPrinciples.reading.source.provision.article.base,
        art11VerificationPrinciples.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(11, "1")] := rfl

end CnLaw.Semantics.Economic.Metrology.VerificationPrinciples
