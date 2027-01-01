import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国专利法》第三十九条：发明专利申请的授权决定、登记公告与生效

现行《中华人民共和国专利法》（`cn_03_003`，2020-10-17 修正，2021-06-01 施行）第三十九条：

发明专利申请经实质审查没有发现驳回理由的，由国务院专利行政部门作出授予发明专利权的决定，发给发明专利证书，同时予以登记和公告。发明专利权自公告之日起生效。

本模块采用强克莱尼条件规范模型（`condition.not.or consequence`）核验第39条：发明专利申请经实质审查未发现驳回理由的，国务院专利行政部门应作出授权决定、发给证书、登记公告，发明专利权自公告之日起生效。
本模块不认定立法缺陷；实质审查结果、决定、证书、登记公告及生效时点，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentGrantInvention

open CnLaw CnLaw.Organization

@[legal_model] structure Art39Facts where
  /-- 发明专利申请经实质审查没有发现驳回理由。 -/
  inventionApplicationSubstantiveExaminationFindsNoRejectionGrounds : FactStatus
  /-- 国务院专利行政部门作出授予发明专利权的决定。 -/
  stateCouncilDepartmentMakesDecisionGrantingInventionPatentRight : FactStatus
  /-- 发给发明专利证书。 -/
  issuesInventionPatentCertificate : FactStatus
  /-- 同时予以登记和公告。 -/
  registersAndAnnouncesInventionPatent : FactStatus
  /-- 发明专利权自公告之日起生效。 -/
  inventionPatentRightTakesEffectFromAnnouncementDate : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art39 :
    LegalModel (Art39Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_003", "2020-10-17"⟩ 39 "1"
       "发明专利申请经实质审查没有发现驳回理由的，由国务院专利行政部门作出授予发明专利权的决定，发给发明专利证书，同时予以登记和公告。发明专利权自公告之日起生效。"
     methods := [.literal]
     conclusion := "实质审查无驳回理由的，须作出授权决定 ∧ 发给发明专利证书 ∧ 登记和公告 ∧ 发明专利权自公告之日起生效；条件不成立视为未触发。"
     scopeNote := "只核第39条发明专利申请授权程序：实质审查无驳回理由、授权决定、证书、登记公告及公告日起生效的认定由外部事实或有权解释核定；国务院专利行政部门为决定主体，不另作主体类型门控。"
     externalFacts := ["发明专利申请经实质审查是否没有发现驳回理由", "是否作出授予发明专利权的决定", "是否发给发明专利证书", "是否同时予以登记和公告", "发明专利权是否自公告之日起生效"] },
   fun f =>
     f.inventionApplicationSubstantiveExaminationFindsNoRejectionGrounds.not.or
       (f.stateCouncilDepartmentMakesDecisionGrantingInventionPatentRight.and
         (f.issuesInventionPatentCertificate.and
           (f.registersAndAnnouncesInventionPatent.and
             f.inventionPatentRightTakesEffectFromAnnouncementDate)))⟩

theorem art39_iff (f : Art39Facts) :
    art39.expected f = .established ↔
      (f.inventionApplicationSubstantiveExaminationFindsNoRejectionGrounds = .negated ∨
        (f.stateCouncilDepartmentMakesDecisionGrantingInventionPatentRight = .established ∧
          f.issuesInventionPatentCertificate = .established ∧
          f.registersAndAnnouncesInventionPatent = .established ∧
          f.inventionPatentRightTakesEffectFromAnnouncementDate = .established)) := by
  unfold art39
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_established_iff]

theorem art39_negated_iff (f : Art39Facts) :
    art39.expected f = .negated ↔
      (f.inventionApplicationSubstantiveExaminationFindsNoRejectionGrounds = .established ∧
        (f.stateCouncilDepartmentMakesDecisionGrantingInventionPatentRight = .negated ∨
          f.issuesInventionPatentCertificate = .negated ∨
          f.registersAndAnnouncesInventionPatent = .negated ∨
          f.inventionPatentRightTakesEffectFromAnnouncementDate = .negated)) := by
  unfold art39
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_negated_iff]

theorem art39_edges :
    art39.expected ⟨.negated, .negated, .negated, .negated, .negated⟩ = .established ∧
    art39.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art39.expected ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art39.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art39.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art39.expected ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art39.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .established ∧
    art39.expected ⟨.undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    (art39.reading.source.provision.article.base,
      art39.reading.source.provision.paragraph) = (39, "1") := rfl

end CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentGrantInvention
