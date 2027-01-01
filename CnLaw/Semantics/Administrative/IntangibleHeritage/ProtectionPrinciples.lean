import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国非物质文化遗产法》第四条：保护原则与导向

现行《中华人民共和国非物质文化遗产法》（`cn_04_056`，2011-02-25 通过，2011-06-01 施行）第四条：

保护非物质文化遗产，应当注重其真实性、整体性和传承性，有利于增强中华民族的文化认同，有利于维护国家统一和民族团结，有利于促进社会和谐和可持续发展。

本模块核验第4条：注重真实性、整体性和传承性 ∧ 有利于增强中华民族文化认同 ∧ 有利于维护国家统一和民族团结 ∧ 有利于促进社会和谐和可持续发展 → 第4条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.IntangibleHeritage.ProtectionPrinciples

open CnLaw CnLaw.Organization

@[legal_model] structure ProtectionPrinciplesFacts where
  /-- 注重真实性、整体性和传承性。 -/
  paysAttentionToAuthenticityIntegrityAndTransmissibility : FactStatus
  /-- 有利于增强中华民族的文化认同。 -/
  benefitsCulturalIdentity : FactStatus
  /-- 有利于维护国家统一和民族团结。 -/
  benefitsNationalUnityAndEthnicSolidarity : FactStatus
  /-- 有利于促进社会和谐和可持续发展。 -/
  benefitsSocialHarmonyAndSustainableDevelopment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art4ProtectionPrinciples :
    LegalModel (ProtectionPrinciplesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_056", "2011-02-25"⟩ 4 "1"
       "保护非物质文化遗产，应当注重其真实性、整体性和传承性，有利于增强中华民族的文化认同，有利于维护国家统一和民族团结，有利于促进社会和谐和可持续发展。"
     methods := [.literal]
     conclusion := "注重真实性、整体性和传承性 ∧ 有利于增强文化认同 ∧ 有利于维护国家统一和民族团结 ∧ 有利于促进社会和谐和可持续发展的，第4条要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第4条四要件：真实性整体性传承性、文化认同、国家统一民族团结及社会和谐可持续发展的认定由外部事实或有权解释核定。"
     externalFacts := ["是否注重真实性、整体性和传承性，是否有利于增强中华民族文化认同，是否有利于维护国家统一和民族团结，是否有利于促进社会和谐和可持续发展。"] },
   fun f =>
     ((f.paysAttentionToAuthenticityIntegrityAndTransmissibility.and
        f.benefitsCulturalIdentity).and
        f.benefitsNationalUnityAndEthnicSolidarity).and
        f.benefitsSocialHarmonyAndSustainableDevelopment⟩

theorem art4_protection_principles_iff (f : ProtectionPrinciplesFacts) :
    art4ProtectionPrinciples.expected f = .established ↔
      (f.paysAttentionToAuthenticityIntegrityAndTransmissibility = .established ∧
        f.benefitsCulturalIdentity = .established ∧
        f.benefitsNationalUnityAndEthnicSolidarity = .established ∧
        f.benefitsSocialHarmonyAndSustainableDevelopment = .established) := by
  unfold art4ProtectionPrinciples
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art4_protection_principles_negated_iff (f : ProtectionPrinciplesFacts) :
    art4ProtectionPrinciples.expected f = .negated ↔
      (f.paysAttentionToAuthenticityIntegrityAndTransmissibility = .negated ∨
        f.benefitsCulturalIdentity = .negated ∨
        f.benefitsNationalUnityAndEthnicSolidarity = .negated ∨
        f.benefitsSocialHarmonyAndSustainableDevelopment = .negated) := by
  unfold art4ProtectionPrinciples
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art4_protection_principles_edges :
    art4ProtectionPrinciples.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art4ProtectionPrinciples.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art4ProtectionPrinciples.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art4ProtectionPrinciples.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art4ProtectionPrinciples.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art4ProtectionPrinciples.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art4ProtectionPrinciples.reading.source.provision.article.base,
        art4ProtectionPrinciples.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(4, "1")] := rfl

end CnLaw.Semantics.Administrative.IntangibleHeritage.ProtectionPrinciples
