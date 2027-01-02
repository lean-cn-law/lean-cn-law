import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Procedural.PeopleMediation.Organization

/-!
# 《中华人民共和国人民调解法》第二十一条：调解原则与及时就地调解

现行《中华人民共和国人民调解法》（`cn_09_009`，2010-08-28 通过，2011-01-01 施行）第二十一条：

人民调解员调解民间纠纷，应当坚持原则，明法析理，主持公道。

调解民间纠纷，应当及时、就地进行，防止矛盾激化。

本模块分款核验第21条：
- 第1款：坚持原则 ∧ 明法析理 ∧ 主持公道 → 第1款要求成立。
- 第2款：及时 ∧ 就地 ∧ 防止矛盾激化 → 第2款要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Procedural.PeopleMediation.MediationPrinciplesAndTimeliness

open CnLaw CnLaw.Organization

@[legal_model] structure PrinciplesFacts where
  /-- 坚持原则。 -/
  adheresToPrinciples : FactStatus
  /-- 明法析理。 -/
  explainsLawAndReasoning : FactStatus
  /-- 主持公道。 -/
  upholdsFairness : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art21Principles :
    LegalModel (PrinciplesFacts → FactStatus) :=
  ⟨{ source := CnLaw.Semantics.PeopleMediation.mediationFamily.source .enacted2010 21 "1"
       "人民调解员调解民间纠纷，应当坚持原则，明法析理，主持公道。"
     methods := [.literal]
     conclusion := "坚持原则 ∧ 明法析理 ∧ 主持公道的，第21条第1款要求成立；三项之一不成立的不成立。"
     scopeNote := "只核第21条第1款三要件：坚持原则、明法析理及主持公道的认定由外部事实或有权解释核定。"
     externalFacts := ["调解员是否坚持原则，是否明法析理，是否主持公道。"] },
   fun f =>
     (f.adheresToPrinciples.and f.explainsLawAndReasoning).and
        f.upholdsFairness⟩

theorem art21_principles_iff (f : PrinciplesFacts) :
    art21Principles.expected f = .established ↔
      (f.adheresToPrinciples = .established ∧
        f.explainsLawAndReasoning = .established ∧
        f.upholdsFairness = .established) := by
  unfold art21Principles
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art21_principles_negated_iff (f : PrinciplesFacts) :
    art21Principles.expected f = .negated ↔
      (f.adheresToPrinciples = .negated ∨
        f.explainsLawAndReasoning = .negated ∨
        f.upholdsFairness = .negated) := by
  unfold art21Principles
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art21_principles_edges :
    art21Principles.expected ⟨.established, .established, .established⟩ = .established ∧
    art21Principles.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art21Principles.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art21Principles.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art21Principles.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure TimelinessFacts where
  /-- 及时进行。 -/
  conductedTimely : FactStatus
  /-- 就地进行。 -/
  conductedOnSite : FactStatus
  /-- 防止矛盾激化。 -/
  preventsEscalationOfConflicts : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art21Timeliness :
    LegalModel (TimelinessFacts → FactStatus) :=
  ⟨{ source := CnLaw.Semantics.PeopleMediation.mediationFamily.source .enacted2010 21 "2"
       "调解民间纠纷，应当及时、就地进行，防止矛盾激化。"
     methods := [.literal]
     conclusion := "及时 ∧ 就地 ∧ 防止矛盾激化的，第21条第2款要求成立；三项之一不成立的不成立。"
     scopeNote := "只核第21条第2款三要件：及时、就地及防止矛盾激化的认定由外部事实或有权解释核定。"
     externalFacts := ["调解民间纠纷是否及时，是否就地，是否防止矛盾激化。"] },
   fun f =>
     (f.conductedTimely.and f.conductedOnSite).and
        f.preventsEscalationOfConflicts⟩

theorem art21_timeliness_iff (f : TimelinessFacts) :
    art21Timeliness.expected f = .established ↔
      (f.conductedTimely = .established ∧
        f.conductedOnSite = .established ∧
        f.preventsEscalationOfConflicts = .established) := by
  unfold art21Timeliness
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art21_timeliness_negated_iff (f : TimelinessFacts) :
    art21Timeliness.expected f = .negated ↔
      (f.conductedTimely = .negated ∨
        f.conductedOnSite = .negated ∨
        f.preventsEscalationOfConflicts = .negated) := by
  unfold art21Timeliness
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art21_timeliness_edges :
    art21Timeliness.expected ⟨.established, .established, .established⟩ = .established ∧
    art21Timeliness.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art21Timeliness.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art21Timeliness.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art21Timeliness.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art21Principles.reading.source.provision.article.base,
        art21Principles.reading.source.provision.paragraph),
     (art21Timeliness.reading.source.provision.article.base,
        art21Timeliness.reading.source.provision.paragraph)] =
      [(21, "1"), (21, "2")] := rfl

end CnLaw.Semantics.Procedural.PeopleMediation.MediationPrinciplesAndTimeliness
