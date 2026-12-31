import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国献血法》第三条：地方各级人民政府的领导职责

现行《中华人民共和国献血法》（`cn_04_032`，1997-12-29 通过，1998-10-01 施行）第三条：

地方各级人民政府领导本行政区域内的献血工作，统一规划并负责组织、协调有关部门共同做好献血工作。

本模块核验第3条：地方各级人民政府领导本行政区域内的献血工作 ∧ 统一规划 ∧ 负责组织、协调有关部门共同做好献血工作 → 第3条要求成立。
上述职责的具体履行，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.BloodDonation.LocalGovernmentLeadership

open CnLaw CnLaw.Organization

@[legal_model] structure LocalGovernmentLeadershipFacts where
  /-- 地方各级人民政府领导本行政区域内的献血工作。 -/
  leadsBloodDonationWorkWithinJurisdiction : FactStatus
  /-- 统一规划。 -/
  makesUnifiedPlanning : FactStatus
  /-- 负责组织、协调有关部门共同做好献血工作。 -/
  organizesAndCoordinatesRelevantDepartments : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art3LocalGovernmentLeadership :
    LegalModel (LocalGovernmentLeadershipFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_032", "1997-12-29"⟩ 3 "1"
       "地方各级人民政府领导本行政区域内的献血工作，统一规划并负责组织、协调有关部门共同做好献血工作。"
     methods := [.literal]
     conclusion := "地方各级人民政府领导本行政区域内的献血工作 ∧ 统一规划 ∧ 负责组织、协调有关部门共同做好献血工作的，第3条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第3条三要件：领导、统一规划与组织协调的认定由外部事实或有权解释核定。"
     externalFacts := ["地方各级人民政府是否领导本行政区域内的献血工作，是否统一规划，是否负责组织、协调有关部门共同做好献血工作。"] },
   fun f =>
     (f.leadsBloodDonationWorkWithinJurisdiction.and f.makesUnifiedPlanning).and
       f.organizesAndCoordinatesRelevantDepartments⟩

theorem art3_local_government_leadership_iff (f : LocalGovernmentLeadershipFacts) :
    art3LocalGovernmentLeadership.expected f = .established ↔
      (f.leadsBloodDonationWorkWithinJurisdiction = .established ∧
        f.makesUnifiedPlanning = .established ∧
        f.organizesAndCoordinatesRelevantDepartments = .established) := by
  unfold art3LocalGovernmentLeadership
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art3_local_government_leadership_negated_iff (f : LocalGovernmentLeadershipFacts) :
    art3LocalGovernmentLeadership.expected f = .negated ↔
      (f.leadsBloodDonationWorkWithinJurisdiction = .negated ∨
        f.makesUnifiedPlanning = .negated ∨
        f.organizesAndCoordinatesRelevantDepartments = .negated) := by
  unfold art3LocalGovernmentLeadership
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art3_local_government_leadership_edges :
    art3LocalGovernmentLeadership.expected ⟨.established, .established, .established⟩ = .established ∧
    art3LocalGovernmentLeadership.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art3LocalGovernmentLeadership.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art3LocalGovernmentLeadership.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art3LocalGovernmentLeadership.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art3LocalGovernmentLeadership.reading.source.provision.article.base,
        art3LocalGovernmentLeadership.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(3, "1")] := rfl

end CnLaw.Semantics.Administrative.BloodDonation.LocalGovernmentLeadership
