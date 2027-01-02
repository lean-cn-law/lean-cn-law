import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国红十字会法》第一条：立法目的

现行《中华人民共和国红十字会法》（`cn_06_009`，2017-02-24 修订，2017-05-08 施行）第一条：

为了保护人的生命和健康，维护人的尊严，发扬人道主义精神，促进和平进步事业，保障和规范红十字会依法履行职责，制定本法。

本模块核验第1条：保护人的生命和健康 ∧ 维护人的尊严 ∧ 发扬人道主义精神 ∧ 促进和平进步事业 ∧ 保障和规范红十字会依法履行职责 → 第1条要求成立。
上述目的的实现及具体认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Social.RedCrossSociety.Purpose

open CnLaw CnLaw.Organization

@[legal_model] structure PurposeFacts where
  /-- 保护人的生命和健康。 -/
  protectsLifeAndHealth : FactStatus
  /-- 维护人的尊严。 -/
  safeguardsHumanDignity : FactStatus
  /-- 发扬人道主义精神。 -/
  promotesHumanitarianSpirit : FactStatus
  /-- 促进和平进步事业。 -/
  promotesPeaceAndProgress : FactStatus
  /-- 保障和规范红十字会依法履行职责。 -/
  safeguardsAndRegulatesRedCrossDutiesPerLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1Purpose :
    LegalModel (PurposeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_009", "2017-02-24"⟩ 1 "1"
       "为了保护人的生命和健康，维护人的尊严，发扬人道主义精神，促进和平进步事业，保障和规范红十字会依法履行职责，制定本法。"
     methods := [.literal]
     conclusion := "保护人的生命和健康 ∧ 维护人的尊严 ∧ 发扬人道主义精神 ∧ 促进和平进步事业 ∧ 保障和规范红十字会依法履行职责的，第1条要求成立；五项目的之一不成立的不成立。"
     scopeNote := "只核第1条五项目的：生命健康、尊严、人道主义、和平进步及红十字会职责保障规范的认定由外部事实或有权解释核定。"
     externalFacts := ["是否保护人的生命和健康，是否维护人的尊严，是否发扬人道主义精神，是否促进和平进步事业，是否保障和规范红十字会依法履行职责。"] },
   fun f =>
     (((f.protectsLifeAndHealth.and f.safeguardsHumanDignity).and
        f.promotesHumanitarianSpirit).and
        f.promotesPeaceAndProgress).and
        f.safeguardsAndRegulatesRedCrossDutiesPerLaw⟩

theorem art1_purpose_iff (f : PurposeFacts) :
    art1Purpose.expected f = .established ↔
      (f.protectsLifeAndHealth = .established ∧
        f.safeguardsHumanDignity = .established ∧
        f.promotesHumanitarianSpirit = .established ∧
        f.promotesPeaceAndProgress = .established ∧
        f.safeguardsAndRegulatesRedCrossDutiesPerLaw = .established) := by
  unfold art1Purpose
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art1_purpose_negated_iff (f : PurposeFacts) :
    art1Purpose.expected f = .negated ↔
      (f.protectsLifeAndHealth = .negated ∨
        f.safeguardsHumanDignity = .negated ∨
        f.promotesHumanitarianSpirit = .negated ∨
        f.promotesPeaceAndProgress = .negated ∨
        f.safeguardsAndRegulatesRedCrossDutiesPerLaw = .negated) := by
  unfold art1Purpose
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art1_purpose_edges :
    art1Purpose.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art1Purpose.expected ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art1Purpose.expected ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art1Purpose.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art1Purpose.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art1Purpose.expected ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art1Purpose.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art1Purpose.reading.source.provision.article.base,
        art1Purpose.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(1, "1")] := rfl

end CnLaw.Semantics.Social.RedCrossSociety.Purpose
