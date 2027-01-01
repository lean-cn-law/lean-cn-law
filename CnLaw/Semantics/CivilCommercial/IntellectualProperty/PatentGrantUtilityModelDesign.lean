import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国专利法》第四十条：实用新型和外观设计专利申请的初步审查授权与生效

现行《中华人民共和国专利法》（`cn_03_003`，2020-10-17 修正，2021-06-01 施行）第四十条：

实用新型和外观设计专利申请经初步审查没有发现驳回理由的，由国务院专利行政部门作出授予实用新型专利权或者外观设计专利权的决定，发给相应的专利证书，同时予以登记和公告。实用新型专利权和外观设计专利权自公告之日起生效。

本模块采用强克莱尼条件规范模型（`condition.not.or consequence`）核验第40条：实用新型和外观设计专利申请经初步审查未发现驳回理由的，国务院专利行政部门应作出授权决定、发给相应证书、登记公告，权利自公告之日起生效。
本模块不认定立法缺陷；初步审查结果、决定、证书、登记公告及生效时点，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentGrantUtilityModelDesign

open CnLaw CnLaw.Organization

@[legal_model] structure Art40Facts where
  /-- 实用新型和外观设计专利申请经初步审查没有发现驳回理由。 -/
  utilityModelOrDesignApplicationPreliminaryExaminationFindsNoRejectionGrounds : FactStatus
  /-- 国务院专利行政部门作出授予实用新型专利权或者外观设计专利权的决定。 -/
  stateCouncilDepartmentMakesDecisionGrantingUtilityModelOrDesignPatentRight : FactStatus
  /-- 发给相应的专利证书。 -/
  issuesCorrespondingPatentCertificate : FactStatus
  /-- 同时予以登记和公告。 -/
  registersAndAnnouncesPatent : FactStatus
  /-- 实用新型专利权和外观设计专利权自公告之日起生效。 -/
  patentRightTakesEffectFromAnnouncementDate : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art40 :
    LegalModel (Art40Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_003", "2020-10-17"⟩ 40 "1"
       "实用新型和外观设计专利申请经初步审查没有发现驳回理由的，由国务院专利行政部门作出授予实用新型专利权或者外观设计专利权的决定，发给相应的专利证书，同时予以登记和公告。实用新型专利权和外观设计专利权自公告之日起生效。"
     methods := [.literal]
     conclusion := "初步审查无驳回理由的，须作出授权决定 ∧ 发给相应专利证书 ∧ 登记和公告 ∧ 权利自公告之日起生效；条件不成立视为未触发。"
     scopeNote := "只核第40条实用新型和外观设计专利初步审查授权程序：初步审查无驳回理由、授权决定、相应证书、登记公告及公告日起生效的认定由外部事实或有权解释核定；国务院专利行政部门为决定主体，不另作主体类型门控。"
     externalFacts := ["实用新型和外观设计专利申请经初步审查是否没有发现驳回理由", "是否作出授予实用新型专利权或者外观设计专利权的决定", "是否发给相应的专利证书", "是否同时予以登记和公告", "实用新型专利权和外观设计专利权是否自公告之日起生效"] },
   fun f =>
     f.utilityModelOrDesignApplicationPreliminaryExaminationFindsNoRejectionGrounds.not.or
       (f.stateCouncilDepartmentMakesDecisionGrantingUtilityModelOrDesignPatentRight.and
         (f.issuesCorrespondingPatentCertificate.and
           (f.registersAndAnnouncesPatent.and
             f.patentRightTakesEffectFromAnnouncementDate)))⟩

theorem art40_iff (f : Art40Facts) :
    art40.expected f = .established ↔
      (f.utilityModelOrDesignApplicationPreliminaryExaminationFindsNoRejectionGrounds = .negated ∨
        (f.stateCouncilDepartmentMakesDecisionGrantingUtilityModelOrDesignPatentRight = .established ∧
          f.issuesCorrespondingPatentCertificate = .established ∧
          f.registersAndAnnouncesPatent = .established ∧
          f.patentRightTakesEffectFromAnnouncementDate = .established)) := by
  unfold art40
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_established_iff]

theorem art40_negated_iff (f : Art40Facts) :
    art40.expected f = .negated ↔
      (f.utilityModelOrDesignApplicationPreliminaryExaminationFindsNoRejectionGrounds = .established ∧
        (f.stateCouncilDepartmentMakesDecisionGrantingUtilityModelOrDesignPatentRight = .negated ∨
          f.issuesCorrespondingPatentCertificate = .negated ∨
          f.registersAndAnnouncesPatent = .negated ∨
          f.patentRightTakesEffectFromAnnouncementDate = .negated)) := by
  unfold art40
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_negated_iff]

theorem art40_edges :
    art40.expected ⟨.negated, .negated, .negated, .negated, .negated⟩ = .established ∧
    art40.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art40.expected ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art40.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art40.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art40.expected ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art40.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .established ∧
    art40.expected ⟨.undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    (art40.reading.source.provision.article.base,
      art40.reading.source.provision.paragraph) = (40, "1") := rfl

end CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentGrantUtilityModelDesign
