import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第五十一条：死亡报告与通知

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第五十一条：

社区矫正对象在社区矫正期间死亡的，其监护人、家庭成员应当及时向社区矫正机构报告。社区矫正机构应当及时通知社区矫正决定机关、所在地的人民检察院、公安机关。

本模块核验第51条的两组要件：
报告：社区矫正对象在社区矫正期间死亡 ∧ 监护人、家庭成员及时向社区矫正机构报告 → 第51条第一句要求成立；
通知：社区矫正对象在社区矫正期间死亡 ∧ 社区矫正机构及时通知社区矫正决定机关、所在地的人民检察院、公安机关 → 第51条第二句要求成立。
“在社区矫正期间死亡”“及时”“社区矫正决定机关、所在地的人民检察院、公安机关”的认定，不在本模型。

本模块不认定立法缺陷。上述概念及“及时”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.DeathReport

open CnLaw CnLaw.Organization

/-! ## 一、第51条第一句：监护人、家庭成员及时报告 -/

@[legal_model] structure DeathReportFacts where
  /-- 社区矫正对象在社区矫正期间死亡。 -/
  subjectDiesDuringCorrection : FactStatus
  /-- 其监护人、家庭成员及时向社区矫正机构报告。 -/
  guardianOrFamilyTimelyReports : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art51DeathReport :
    LegalModel (DeathReportFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 51 "1"
       "社区矫正对象在社区矫正期间死亡的，其监护人、家庭成员应当及时向社区矫正机构报告。"
     methods := [.literal]
     conclusion := "在社区矫正期间死亡 ∧ 监护人、家庭成员及时向社区矫正机构报告的，第51条第一句要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第51条第一句死亡报告的二要件：“在社区矫正期间死亡”“及时”的认定由外部事实或有权解释核定。"
     externalFacts := ["社区矫正对象是否在社区矫正期间死亡，其监护人、家庭成员是否及时向社区矫正机构报告。"] },
   fun f =>
     f.subjectDiesDuringCorrection.and f.guardianOrFamilyTimelyReports⟩

theorem art51_death_report_iff (f : DeathReportFacts) :
    art51DeathReport.expected f = .established ↔
      (f.subjectDiesDuringCorrection = .established ∧
        f.guardianOrFamilyTimelyReports = .established) := by
  unfold art51DeathReport
  simp only [FactStatus.and_eq_established_iff]

theorem art51_death_report_negated_iff (f : DeathReportFacts) :
    art51DeathReport.expected f = .negated ↔
      (f.subjectDiesDuringCorrection = .negated ∨
        f.guardianOrFamilyTimelyReports = .negated) := by
  unfold art51DeathReport
  simp only [FactStatus.and_eq_negated_iff]

theorem art51_death_report_edges :
    art51DeathReport.expected ⟨.established, .established⟩ = .established ∧
    art51DeathReport.expected ⟨.negated, .established⟩ = .negated ∧
    art51DeathReport.expected ⟨.established, .negated⟩ = .negated ∧
    art51DeathReport.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第51条第二句：社区矫正机构及时通知 -/

@[legal_model] structure DeathNotificationFacts where
  /-- 社区矫正对象在社区矫正期间死亡。 -/
  subjectDiesDuringCorrection : FactStatus
  /-- 社区矫正机构及时通知社区矫正决定机关、所在地的人民检察院、公安机关。 -/
  institutionTimelyNotifiesAuthorities : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art51DeathNotification :
    LegalModel (DeathNotificationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 51 "1"
       "社区矫正机构应当及时通知社区矫正决定机关、所在地的人民检察院、公安机关。"
     methods := [.literal]
     conclusion := "在社区矫正期间死亡 ∧ 社区矫正机构及时通知社区矫正决定机关、所在地的人民检察院、公安机关的，第51条第二句要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第51条第二句通知义务的二要件：“及时”“社区矫正决定机关、所在地的人民检察院、公安机关”的认定由外部事实或有权解释核定。"
     externalFacts := ["社区矫正对象是否在社区矫正期间死亡，社区矫正机构是否及时通知社区矫正决定机关、所在地的人民检察院、公安机关。"] },
   fun f =>
     f.subjectDiesDuringCorrection.and f.institutionTimelyNotifiesAuthorities⟩

theorem art51_death_notification_iff (f : DeathNotificationFacts) :
    art51DeathNotification.expected f = .established ↔
      (f.subjectDiesDuringCorrection = .established ∧
        f.institutionTimelyNotifiesAuthorities = .established) := by
  unfold art51DeathNotification
  simp only [FactStatus.and_eq_established_iff]

theorem art51_death_notification_negated_iff (f : DeathNotificationFacts) :
    art51DeathNotification.expected f = .negated ↔
      (f.subjectDiesDuringCorrection = .negated ∨
        f.institutionTimelyNotifiesAuthorities = .negated) := by
  unfold art51DeathNotification
  simp only [FactStatus.and_eq_negated_iff]

theorem art51_death_notification_edges :
    art51DeathNotification.expected ⟨.established, .established⟩ = .established ∧
    art51DeathNotification.expected ⟨.negated, .established⟩ = .negated ∧
    art51DeathNotification.expected ⟨.established, .negated⟩ = .negated ∧
    art51DeathNotification.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art51DeathReport.reading.source.provision.article.base,
        art51DeathReport.reading.source.provision.paragraph),
      (art51DeathNotification.reading.source.provision.article.base,
        art51DeathNotification.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(51, "1"), (51, "1")] := rfl

end CnLaw.Semantics.CommunityCorrections.DeathReport
