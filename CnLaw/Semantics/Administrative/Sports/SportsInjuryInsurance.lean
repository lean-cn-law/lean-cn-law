import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第三十三条：学生体育活动意外伤害保险与安全风险防控

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第三十三条：

国家建立健全学生体育活动意外伤害保险机制。

教育行政部门和学校应当做好学校体育活动安全管理和运动伤害风险防控。

本模块核验第33条：国家建立健全学生体育活动意外伤害保险机制 ∧ 教育行政部门和学校做好学校体育活动安全管理和运动伤害风险防控 → 第33条要求成立。
保险机制与安全管理、风险防控的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.SportsInjuryInsurance

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 33, "1"⟩
  quotation := "国家建立健全学生体育活动意外伤害保险机制。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 33, "2"⟩
  quotation := "教育行政部门和学校应当做好学校体育活动安全管理和运动伤害风险防控。"

@[legal_model] structure SportsInjuryInsuranceFacts where
  /-- 国家建立健全学生体育活动意外伤害保险机制。 -/
  establishesStudentSportsAccidentInjuryInsuranceMechanism : FactStatus
  /-- 教育行政部门和学校做好学校体育活动安全管理和运动伤害风险防控。 -/
  departmentsAndSchoolsEnsureSafetyAndPreventInjuryRisks : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art33SportsInjuryInsurance :
    LegalModel (SportsInjuryInsuranceFacts → FactStatus) :=
  ⟨{ source := paragraph1Text
     methods := [.literal]
     supporting := [⟨paragraph2Text, .relatedProvision, "第二款规定教育行政部门和学校应当做好安全管理和运动伤害风险防控。"⟩]
     conclusion := "国家建立健全学生体育活动意外伤害保险机制 ∧ 教育行政部门和学校做好学校体育活动安全管理和运动伤害风险防控的，第33条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第33条两要件：意外伤害保险机制及安全管理、风险防控的认定由外部事实或有权解释核定。"
     externalFacts := ["是否国家建立健全学生体育活动意外伤害保险机制，是否教育行政部门和学校做好学校体育活动安全管理和运动伤害风险防控。"] },
   fun f =>
     f.establishesStudentSportsAccidentInjuryInsuranceMechanism.and
       f.departmentsAndSchoolsEnsureSafetyAndPreventInjuryRisks⟩

theorem art33_sports_injury_insurance_iff (f : SportsInjuryInsuranceFacts) :
    art33SportsInjuryInsurance.expected f = .established ↔
      (f.establishesStudentSportsAccidentInjuryInsuranceMechanism = .established ∧
        f.departmentsAndSchoolsEnsureSafetyAndPreventInjuryRisks = .established) := by
  unfold art33SportsInjuryInsurance
  simp only [FactStatus.and_eq_established_iff]

theorem art33_sports_injury_insurance_negated_iff (f : SportsInjuryInsuranceFacts) :
    art33SportsInjuryInsurance.expected f = .negated ↔
      (f.establishesStudentSportsAccidentInjuryInsuranceMechanism = .negated ∨
        f.departmentsAndSchoolsEnsureSafetyAndPreventInjuryRisks = .negated) := by
  unfold art33SportsInjuryInsurance
  simp only [FactStatus.and_eq_negated_iff]

theorem art33_sports_injury_insurance_edges :
    art33SportsInjuryInsurance.expected ⟨.established, .established⟩ = .established ∧
    art33SportsInjuryInsurance.expected ⟨.negated, .established⟩ = .negated ∧
    art33SportsInjuryInsurance.expected ⟨.established, .negated⟩ = .negated ∧
    art33SportsInjuryInsurance.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_auxiliary "pins supporting provision article and paragraph"]
theorem art33_supporting_provision :
    paragraph2Text.provision.article.base = 33 ∧
      paragraph2Text.provision.paragraph = "2" := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art33SportsInjuryInsurance.reading.source.provision.article.base,
        art33SportsInjuryInsurance.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(33, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.SportsInjuryInsurance
