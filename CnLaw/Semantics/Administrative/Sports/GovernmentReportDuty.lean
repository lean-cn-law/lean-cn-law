import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第一百零八条：地方人民政府报告义务

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第一百零八条：

县级以上地方人民政府每届任期内至少向本级人民代表大会或者其常务委员会报告一次全民健身、青少年和学校体育工作。

本模块核验第108条：县级以上地方人民政府向本级人民代表大会或者其常务委员会报告 ∧ 每届任期内至少一次报告全民健身、青少年和学校体育工作 → 第108条要求成立。
报告对象、频次与事项的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.GovernmentReportDuty

open CnLaw CnLaw.Organization

@[legal_model] structure GovernmentReportDutyFacts where
  /-- 县级以上地方人民政府向本级人民代表大会或者其常务委员会报告。 -/
  reportsToSameLevelPeopleCongressOrStandingCommittee : FactStatus
  /-- 每届任期内至少一次报告全民健身、青少年和学校体育工作。 -/
  reportsAtLeastOncePerTermOnFitnessYouthAndSchoolSports : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art108GovernmentReportDuty :
    LegalModel (GovernmentReportDutyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 108 "1"
       "县级以上地方人民政府每届任期内至少向本级人民代表大会或者其常务委员会报告一次全民健身、青少年和学校体育工作。"
     methods := [.literal]
     conclusion := "县级以上地方人民政府向本级人民代表大会或者其常务委员会报告 ∧ 每届任期内至少一次报告全民健身、青少年和学校体育工作的，第108条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第108条两要件：报告对象、每届任期至少一次频次与报告事项的认定由外部事实或有权解释核定。"
     externalFacts := ["是否县级以上地方人民政府向本级人大或其常委会报告，是否每届任期内至少一次报告全民健身、青少年和学校体育工作。"] },
   fun f =>
     f.reportsToSameLevelPeopleCongressOrStandingCommittee.and
       f.reportsAtLeastOncePerTermOnFitnessYouthAndSchoolSports⟩

theorem art108_government_report_duty_iff (f : GovernmentReportDutyFacts) :
    art108GovernmentReportDuty.expected f = .established ↔
      (f.reportsToSameLevelPeopleCongressOrStandingCommittee = .established ∧
        f.reportsAtLeastOncePerTermOnFitnessYouthAndSchoolSports = .established) := by
  unfold art108GovernmentReportDuty
  simp only [FactStatus.and_eq_established_iff]

theorem art108_government_report_duty_negated_iff (f : GovernmentReportDutyFacts) :
    art108GovernmentReportDuty.expected f = .negated ↔
      (f.reportsToSameLevelPeopleCongressOrStandingCommittee = .negated ∨
        f.reportsAtLeastOncePerTermOnFitnessYouthAndSchoolSports = .negated) := by
  unfold art108GovernmentReportDuty
  simp only [FactStatus.and_eq_negated_iff]

theorem art108_government_report_duty_edges :
    art108GovernmentReportDuty.expected ⟨.established, .established⟩ = .established ∧
    art108GovernmentReportDuty.expected ⟨.negated, .established⟩ = .negated ∧
    art108GovernmentReportDuty.expected ⟨.established, .negated⟩ = .negated ∧
    art108GovernmentReportDuty.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art108GovernmentReportDuty.reading.source.provision.article.base,
        art108GovernmentReportDuty.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(108, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.GovernmentReportDuty
