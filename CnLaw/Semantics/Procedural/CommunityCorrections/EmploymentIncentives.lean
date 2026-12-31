import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第四十一条：就业岗位、职业技能培训与优惠政策

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第四十一条：

国家鼓励企业事业单位、社会组织为社区矫正对象提供就业岗位和职业技能培训。招用符合条件的社区矫正对象的企业，按照规定享受国家优惠政策。

本模块核验第41条的两组要件：
鼓励提供岗位培训：国家鼓励企业事业单位、社会组织 ∧ 为社区矫正对象提供就业岗位和职业技能培训 → 第41条第一款要求成立；
优惠政策：招用符合条件的社区矫正对象的企业 ∧ 按照规定享受国家优惠政策 → 第41条第二款要求成立。
“企业事业单位、社会组织”“就业岗位和职业技能培训”“符合条件的社区矫正对象”“按照规定”“国家优惠政策”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.EmploymentIncentives

open CnLaw CnLaw.Organization

/-! ## 一、第41条第一句：鼓励提供就业岗位和职业技能培训 -/

@[legal_model] structure EmploymentEncouragementFacts where
  /-- 国家鼓励企业事业单位、社会组织。 -/
  stateEncouragesEmployers : FactStatus
  /-- 为社区矫正对象提供就业岗位和职业技能培训。 -/
  providesJobsAndVocationalTraining : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art41EmploymentEncouragement :
    LegalModel (EmploymentEncouragementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 41 "1"
       "国家鼓励企业事业单位、社会组织为社区矫正对象提供就业岗位和职业技能培训。"
     methods := [.literal]
     conclusion := "国家鼓励企业事业单位、社会组织 ∧ 为社区矫正对象提供就业岗位和职业技能培训的，第41条第一款要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第41条第一款鼓励提供就业岗位和培训的二要件：“企业事业单位、社会组织”“就业岗位和职业技能培训”的认定由外部事实或有权解释核定。"
     externalFacts := ["国家是否鼓励企业事业单位、社会组织，是否提供就业岗位和职业技能培训。"] },
   fun f =>
     f.stateEncouragesEmployers.and f.providesJobsAndVocationalTraining⟩

theorem art41_employment_encouragement_iff (f : EmploymentEncouragementFacts) :
    art41EmploymentEncouragement.expected f = .established ↔
      (f.stateEncouragesEmployers = .established ∧
        f.providesJobsAndVocationalTraining = .established) := by
  unfold art41EmploymentEncouragement
  simp only [FactStatus.and_eq_established_iff]

theorem art41_employment_encouragement_negated_iff (f : EmploymentEncouragementFacts) :
    art41EmploymentEncouragement.expected f = .negated ↔
      (f.stateEncouragesEmployers = .negated ∨
        f.providesJobsAndVocationalTraining = .negated) := by
  unfold art41EmploymentEncouragement
  simp only [FactStatus.and_eq_negated_iff]

theorem art41_employment_encouragement_edges :
    art41EmploymentEncouragement.expected ⟨.established, .established⟩ = .established ∧
    art41EmploymentEncouragement.expected ⟨.negated, .established⟩ = .negated ∧
    art41EmploymentEncouragement.expected ⟨.established, .negated⟩ = .negated ∧
    art41EmploymentEncouragement.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第41条第二句：招用符合条件对象的企业享受优惠政策 -/

@[legal_model] structure PreferentialPolicyFacts where
  /-- 招用符合条件的社区矫正对象的企业。 -/
  enterpriseRecruitsEligibleSubject : FactStatus
  /-- 按照规定享受国家优惠政策。 -/
  enjoysStatePreferentialPolicy : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art41PreferentialPolicy :
    LegalModel (PreferentialPolicyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 41 "1"
       "招用符合条件的社区矫正对象的企业，按照规定享受国家优惠政策。"
     methods := [.literal]
     conclusion := "招用符合条件的社区矫正对象的企业 ∧ 按照规定享受国家优惠政策的，第41条第二款要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第41条第二款企业优惠政策的二要件：“符合条件的社区矫正对象”“按照规定”“国家优惠政策”的认定由外部事实或有权解释核定。"
     externalFacts := ["企业是否招用符合条件的社区矫正对象，是否按照规定享受国家优惠政策。"] },
   fun f =>
     f.enterpriseRecruitsEligibleSubject.and f.enjoysStatePreferentialPolicy⟩

theorem art41_preferential_policy_iff (f : PreferentialPolicyFacts) :
    art41PreferentialPolicy.expected f = .established ↔
      (f.enterpriseRecruitsEligibleSubject = .established ∧
        f.enjoysStatePreferentialPolicy = .established) := by
  unfold art41PreferentialPolicy
  simp only [FactStatus.and_eq_established_iff]

theorem art41_preferential_policy_negated_iff (f : PreferentialPolicyFacts) :
    art41PreferentialPolicy.expected f = .negated ↔
      (f.enterpriseRecruitsEligibleSubject = .negated ∨
        f.enjoysStatePreferentialPolicy = .negated) := by
  unfold art41PreferentialPolicy
  simp only [FactStatus.and_eq_negated_iff]

theorem art41_preferential_policy_edges :
    art41PreferentialPolicy.expected ⟨.established, .established⟩ = .established ∧
    art41PreferentialPolicy.expected ⟨.negated, .established⟩ = .negated ∧
    art41PreferentialPolicy.expected ⟨.established, .negated⟩ = .negated ∧
    art41PreferentialPolicy.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art41EmploymentEncouragement.reading.source.provision.article.base,
        art41EmploymentEncouragement.reading.source.provision.paragraph),
      (art41PreferentialPolicy.reading.source.provision.article.base,
        art41PreferentialPolicy.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(41, "1"), (41, "1")] := rfl

end CnLaw.Semantics.CommunityCorrections.EmploymentIncentives
