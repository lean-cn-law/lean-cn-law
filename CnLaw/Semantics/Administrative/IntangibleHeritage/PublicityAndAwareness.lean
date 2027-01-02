import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国非物质文化遗产法》第八条：保护宣传与社会意识

现行《中华人民共和国非物质文化遗产法》（`cn_04_056`，2011-02-25 通过，2011-06-01 施行）第八条：

县级以上人民政府应当加强对非物质文化遗产保护工作的宣传，提高全社会保护非物质文化遗产的意识。

本模块核验第8条：县级以上人民政府 ∧ 加强保护工作宣传 ∧ 提高全社会保护意识 → 第8条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.IntangibleHeritage.PublicityAndAwareness

open CnLaw CnLaw.Organization

@[legal_model] structure PublicityAndAwarenessFacts where
  /-- 县级以上人民政府。 -/
  countyOrAboveGovernment : FactStatus
  /-- 加强对非物质文化遗产保护工作的宣传。 -/
  strengthensPublicityForProtectionWork : FactStatus
  /-- 提高全社会保护非物质文化遗产的意识。 -/
  raisesSocietyAwarenessOfProtection : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art8PublicityAndAwareness :
    LegalModel (PublicityAndAwarenessFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_056", "2011-02-25"⟩ 8 "1"
       "县级以上人民政府应当加强对非物质文化遗产保护工作的宣传，提高全社会保护非物质文化遗产的意识。"
     methods := [.literal]
     conclusion := "县级以上人民政府 ∧ 加强保护工作宣传 ∧ 提高全社会保护意识的，第8条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第8条三要件：政府层级、宣传工作与全社会意识的认定由外部事实或有权解释核定。"
     externalFacts := ["是否为县级以上人民政府，是否加强非物质文化遗产保护工作的宣传，是否提高全社会保护非物质文化遗产的意识。"] },
   fun f =>
     (f.countyOrAboveGovernment.and
        f.strengthensPublicityForProtectionWork).and
        f.raisesSocietyAwarenessOfProtection⟩

theorem art8_publicity_and_awareness_iff (f : PublicityAndAwarenessFacts) :
    art8PublicityAndAwareness.expected f = .established ↔
      (f.countyOrAboveGovernment = .established ∧
        f.strengthensPublicityForProtectionWork = .established ∧
        f.raisesSocietyAwarenessOfProtection = .established) := by
  unfold art8PublicityAndAwareness
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art8_publicity_and_awareness_negated_iff (f : PublicityAndAwarenessFacts) :
    art8PublicityAndAwareness.expected f = .negated ↔
      (f.countyOrAboveGovernment = .negated ∨
        f.strengthensPublicityForProtectionWork = .negated ∨
        f.raisesSocietyAwarenessOfProtection = .negated) := by
  unfold art8PublicityAndAwareness
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art8_publicity_and_awareness_edges :
    art8PublicityAndAwareness.expected ⟨.established, .established, .established⟩ = .established ∧
    art8PublicityAndAwareness.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art8PublicityAndAwareness.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art8PublicityAndAwareness.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art8PublicityAndAwareness.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art8PublicityAndAwareness.reading.source.provision.article.base,
        art8PublicityAndAwareness.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(8, "1")] := rfl

end CnLaw.Semantics.Administrative.IntangibleHeritage.PublicityAndAwareness
