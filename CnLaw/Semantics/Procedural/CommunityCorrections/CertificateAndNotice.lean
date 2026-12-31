import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第四十四条：解除社区矫正证明书与通知

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第四十四条：

社区矫正对象矫正期满或者被赦免的，社区矫正机构应当向社区矫正对象发放解除社区矫正证明书，并通知社区矫正决定机关、所在地的人民检察院、公安机关。

本模块核验第44条的两组要件：
发放证明：矫正期满或者被赦免 ∧ 向社区矫正对象发放解除社区矫正证明书 → 第44条发放证明要求成立；
通知事项：矫正期满或者被赦免 ∧ 通知社区矫正决定机关、所在地的人民检察院、公安机关 → 第44条通知要求成立。
“矫正期满或者被赦免”“解除社区矫正证明书”“社区矫正决定机关、所在地的人民检察院、公安机关”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.CertificateAndNotice

open CnLaw CnLaw.Organization

/-! ## 一、第44条：发放解除社区矫正证明书 -/

@[legal_model] structure CertificateIssuanceFacts where
  /-- 社区矫正对象矫正期满或者被赦免。 -/
  expiresOrPardoned : FactStatus
  /-- 向社区矫正对象发放解除社区矫正证明书。 -/
  issuesCertificateOfRelease : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art44CertificateIssuance :
    LegalModel (CertificateIssuanceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 44 "1"
       "社区矫正对象矫正期满或者被赦免的，社区矫正机构应当向社区矫正对象发放解除社区矫正证明书"
     methods := [.literal]
     conclusion := "矫正期满或者被赦免 ∧ 向社区矫正对象发放解除社区矫正证明书的，第44条发放证明要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第44条“向社区矫正对象发放解除社区矫正证明书”的二要件：“矫正期满或者被赦免”“解除社区矫正证明书”的认定由外部事实或有权解释核定。"
     externalFacts := ["社区矫正对象是否矫正期满或者被赦免，是否向社区矫正对象发放解除社区矫正证明书。"] },
   fun f => f.expiresOrPardoned.and f.issuesCertificateOfRelease⟩

theorem art44_certificate_issuance_iff (f : CertificateIssuanceFacts) :
    art44CertificateIssuance.expected f = .established ↔
      (f.expiresOrPardoned = .established ∧
        f.issuesCertificateOfRelease = .established) := by
  unfold art44CertificateIssuance
  simp only [FactStatus.and_eq_established_iff]

theorem art44_certificate_issuance_negated_iff (f : CertificateIssuanceFacts) :
    art44CertificateIssuance.expected f = .negated ↔
      (f.expiresOrPardoned = .negated ∨
        f.issuesCertificateOfRelease = .negated) := by
  unfold art44CertificateIssuance
  simp only [FactStatus.and_eq_negated_iff]

theorem art44_certificate_issuance_edges :
    art44CertificateIssuance.expected ⟨.established, .established⟩ = .established ∧
    art44CertificateIssuance.expected ⟨.negated, .established⟩ = .negated ∧
    art44CertificateIssuance.expected ⟨.established, .negated⟩ = .negated ∧
    art44CertificateIssuance.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第44条：通知决定机关、检察院、公安机关 -/

@[legal_model] structure ReleaseNotificationFacts where
  /-- 社区矫正对象矫正期满或者被赦免。 -/
  expiresOrPardoned : FactStatus
  /-- 通知社区矫正决定机关、所在地的人民检察院、公安机关。 -/
  notifiesAuthorities : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art44ReleaseNotification :
    LegalModel (ReleaseNotificationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 44 "1"
       "并通知社区矫正决定机关、所在地的人民检察院、公安机关。"
     methods := [.literal]
     conclusion := "矫正期满或者被赦免 ∧ 通知社区矫正决定机关、所在地的人民检察院、公安机关的，第44条通知要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第44条“通知社区矫正决定机关、所在地的人民检察院、公安机关”的二要件：“社区矫正决定机关、所在地的人民检察院、公安机关”的认定由外部事实或有权解释核定。"
     externalFacts := ["社区矫正对象是否矫正期满或者被赦免，是否通知社区矫正决定机关、所在地的人民检察院、公安机关。"] },
   fun f => f.expiresOrPardoned.and f.notifiesAuthorities⟩

theorem art44_release_notification_iff (f : ReleaseNotificationFacts) :
    art44ReleaseNotification.expected f = .established ↔
      (f.expiresOrPardoned = .established ∧
        f.notifiesAuthorities = .established) := by
  unfold art44ReleaseNotification
  simp only [FactStatus.and_eq_established_iff]

theorem art44_release_notification_negated_iff (f : ReleaseNotificationFacts) :
    art44ReleaseNotification.expected f = .negated ↔
      (f.expiresOrPardoned = .negated ∨
        f.notifiesAuthorities = .negated) := by
  unfold art44ReleaseNotification
  simp only [FactStatus.and_eq_negated_iff]

theorem art44_release_notification_edges :
    art44ReleaseNotification.expected ⟨.established, .established⟩ = .established ∧
    art44ReleaseNotification.expected ⟨.negated, .established⟩ = .negated ∧
    art44ReleaseNotification.expected ⟨.established, .negated⟩ = .negated ∧
    art44ReleaseNotification.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art44CertificateIssuance.reading.source.provision.article.base,
        art44CertificateIssuance.reading.source.provision.paragraph),
      (art44ReleaseNotification.reading.source.provision.article.base,
        art44ReleaseNotification.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(44, "1"), (44, "1")] := rfl

end CnLaw.Semantics.CommunityCorrections.CertificateAndNotice
