import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第六十八条：自治性体育组织

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第六十八条：

国家鼓励发展青少年体育俱乐部、社区健身组织等各类自治性体育组织。

本模块核验第68条：国家鼓励发展青少年体育俱乐部 ∧ 鼓励发展社区健身组织 ∧ 鼓励发展其他各类自治性体育组织 → 第68条要求成立。
各类组织的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.AutonomousSportsOrganizations

open CnLaw CnLaw.Organization

@[legal_model] structure AutonomousSportsOrganizationsFacts where
  /-- 国家鼓励发展青少年体育俱乐部。 -/
  encouragesYouthSportsClubs : FactStatus
  /-- 国家鼓励发展社区健身组织。 -/
  encouragesCommunityFitnessOrganizations : FactStatus
  /-- 国家鼓励发展其他各类自治性体育组织。 -/
  encouragesOtherAutonomousSportsOrganizations : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art68AutonomousSportsOrganizations :
    LegalModel (AutonomousSportsOrganizationsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 68 "1"
       "国家鼓励发展青少年体育俱乐部、社区健身组织等各类自治性体育组织。"
     methods := [.literal]
     conclusion := "鼓励发展青少年体育俱乐部 ∧ 鼓励发展社区健身组织 ∧ 鼓励发展其他各类自治性体育组织的，第68条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第68条三要件：青少年体育俱乐部、社区健身组织及其他自治性体育组织的认定由外部事实或有权解释核定；“等”为开放式列举。"
     externalFacts := ["是否鼓励发展青少年体育俱乐部，是否鼓励发展社区健身组织，是否鼓励发展其他各类自治性体育组织。"] },
   fun f =>
     (f.encouragesYouthSportsClubs.and
        f.encouragesCommunityFitnessOrganizations).and
        f.encouragesOtherAutonomousSportsOrganizations⟩

theorem art68_autonomous_sports_organizations_iff (f : AutonomousSportsOrganizationsFacts) :
    art68AutonomousSportsOrganizations.expected f = .established ↔
      (f.encouragesYouthSportsClubs = .established ∧
        f.encouragesCommunityFitnessOrganizations = .established ∧
        f.encouragesOtherAutonomousSportsOrganizations = .established) := by
  unfold art68AutonomousSportsOrganizations
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art68_autonomous_sports_organizations_negated_iff (f : AutonomousSportsOrganizationsFacts) :
    art68AutonomousSportsOrganizations.expected f = .negated ↔
      (f.encouragesYouthSportsClubs = .negated ∨
        f.encouragesCommunityFitnessOrganizations = .negated ∨
        f.encouragesOtherAutonomousSportsOrganizations = .negated) := by
  unfold art68AutonomousSportsOrganizations
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art68_autonomous_sports_organizations_edges :
    art68AutonomousSportsOrganizations.expected ⟨.established, .established, .established⟩ = .established ∧
    art68AutonomousSportsOrganizations.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art68AutonomousSportsOrganizations.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art68AutonomousSportsOrganizations.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art68AutonomousSportsOrganizations.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art68AutonomousSportsOrganizations.reading.source.provision.article.base,
        art68AutonomousSportsOrganizations.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(68, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.AutonomousSportsOrganizations
