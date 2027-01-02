import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国环境保护税法》第一条：立法目的

现行《中华人民共和国环境保护税法》（`cn_05_049`，2025-10-28 修正并施行）第一条：

为了保护和改善环境，减少污染物排放，推进生态文明建设，制定本法。

本模块核验第1条三项立法目的：保护和改善环境、减少污染物排放、推进生态文明建设。
本模块不认定立法缺陷；立法目的是否实现，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPurpose

open CnLaw CnLaw.Organization

@[legal_model] structure Art1Facts where
  /-- 保护和改善环境。 -/
  protectsAndImprovesEnvironment : FactStatus
  /-- 减少污染物排放。 -/
  reducesPollutantEmissions : FactStatus
  /-- 推进生态文明建设。 -/
  promotesEcologicalCivilizationConstruction : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1 :
    LegalModel (Art1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_049", "2025-10-28"⟩ 1 "1"
       "为了保护和改善环境，减少污染物排放，推进生态文明建设，制定本法。"
     methods := [.literal]
     conclusion := "保护和改善环境 ∧ 减少污染物排放 ∧ 推进生态文明建设 三项立法目的均成立的，第1条目的要求成立；任一项不成立的不成立。"
     scopeNote := "只核第1条三项立法目的：环境保护、污染物减排及生态文明建设实现情况的认定由外部事实或有权解释核定；本条规定立法目的，不直接设定具体权利义务。"
     externalFacts := ["是否有助于保护和改善环境", "是否有助于减少污染物排放", "是否有助于推进生态文明建设"] },
   fun f =>
     (f.protectsAndImprovesEnvironment.and
        f.reducesPollutantEmissions).and
        f.promotesEcologicalCivilizationConstruction⟩

theorem art1_iff (f : Art1Facts) :
    art1.expected f = .established ↔
      (f.protectsAndImprovesEnvironment = .established ∧
        f.reducesPollutantEmissions = .established ∧
        f.promotesEcologicalCivilizationConstruction = .established) := by
  unfold art1
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art1_negated_iff (f : Art1Facts) :
    art1.expected f = .negated ↔
      (f.protectsAndImprovesEnvironment = .negated ∨
        f.reducesPollutantEmissions = .negated ∨
        f.promotesEcologicalCivilizationConstruction = .negated) := by
  unfold art1
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art1_edges :
    art1.expected ⟨.established, .established, .established⟩ = .established ∧
    art1.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art1.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art1.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art1.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    (art1.reading.source.provision.article.base,
      art1.reading.source.provision.paragraph) = (1, "1") := rfl

end CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPurpose
