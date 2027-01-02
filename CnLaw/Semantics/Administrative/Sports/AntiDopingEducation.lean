import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第五十八条：反兴奋剂宣传教育

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第五十八条：

县级以上人民政府体育行政部门组织开展反兴奋剂宣传、教育工作，提高体育活动参与者和公众的反兴奋剂意识。

本模块核验第58条：县级以上人民政府体育行政部门组织开展反兴奋剂宣传、教育工作 ∧ 提高体育活动参与者和公众的反兴奋剂意识 → 第58条要求成立。
宣传教育与意识的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.AntiDopingEducation

open CnLaw CnLaw.Organization

@[legal_model] structure AntiDopingEducationFacts where
  /-- 县级以上人民政府体育行政部门组织开展反兴奋剂宣传、教育工作。 -/
  countyLevelOrAboveSportsDepartmentsOrganizePublicityAndEducation : FactStatus
  /-- 提高体育活动参与者和公众的反兴奋剂意识。 -/
  raisesAntiDopingAwarenessOfParticipantsAndPublic : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art58AntiDopingEducation :
    LegalModel (AntiDopingEducationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 58 "1"
       "县级以上人民政府体育行政部门组织开展反兴奋剂宣传、教育工作，提高体育活动参与者和公众的反兴奋剂意识。"
     methods := [.literal]
     conclusion := "县级以上人民政府体育行政部门组织开展反兴奋剂宣传、教育工作 ∧ 提高体育活动参与者和公众的反兴奋剂意识的，第58条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第58条两要件：宣传教育工作与反兴奋剂意识提高的认定由外部事实或有权解释核定。"
     externalFacts := ["是否县级以上人民政府体育行政部门组织开展反兴奋剂宣传、教育工作，是否提高体育活动参与者和公众的反兴奋剂意识。"] },
   fun f =>
     f.countyLevelOrAboveSportsDepartmentsOrganizePublicityAndEducation.and
       f.raisesAntiDopingAwarenessOfParticipantsAndPublic⟩

theorem art58_anti_doping_education_iff (f : AntiDopingEducationFacts) :
    art58AntiDopingEducation.expected f = .established ↔
      (f.countyLevelOrAboveSportsDepartmentsOrganizePublicityAndEducation = .established ∧
        f.raisesAntiDopingAwarenessOfParticipantsAndPublic = .established) := by
  unfold art58AntiDopingEducation
  simp only [FactStatus.and_eq_established_iff]

theorem art58_anti_doping_education_negated_iff (f : AntiDopingEducationFacts) :
    art58AntiDopingEducation.expected f = .negated ↔
      (f.countyLevelOrAboveSportsDepartmentsOrganizePublicityAndEducation = .negated ∨
        f.raisesAntiDopingAwarenessOfParticipantsAndPublic = .negated) := by
  unfold art58AntiDopingEducation
  simp only [FactStatus.and_eq_negated_iff]

theorem art58_anti_doping_education_edges :
    art58AntiDopingEducation.expected ⟨.established, .established⟩ = .established ∧
    art58AntiDopingEducation.expected ⟨.negated, .established⟩ = .negated ∧
    art58AntiDopingEducation.expected ⟨.established, .negated⟩ = .negated ∧
    art58AntiDopingEducation.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art58AntiDopingEducation.reading.source.provision.article.base,
        art58AntiDopingEducation.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(58, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.AntiDopingEducation
