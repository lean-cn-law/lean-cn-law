import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第三十一条：对正在实施的违法行为的制止与通知公安机关

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第三十一条：

社区矫正机构发现社区矫正对象正在实施违反监督管理规定的行为或者违反人民法院禁止令等违法行为的，应当立即制止；制止无效的，应当立即通知公安机关到场处置。

本模块核验第31条的两句要求：
立即制止：发现社区矫正对象正在实施违反监督管理规定的行为或者违反人民法院禁止令等违法行为 ∧ 立即制止 → 第31条第一句要求成立；
通知公安机关：制止无效 ∧ 立即通知公安机关到场处置 → 第31条第二句要求成立。
“违反监督管理规定的行为”“违反人民法院禁止令等违法行为”“立即制止”“制止无效”“到场处置”的认定，不在本模型。

本模块不认定立法缺陷。上述概念及“立即”的时间认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.StopAndNotify

open CnLaw CnLaw.Organization

/-! ## 一、第31条第一句：发现违法行为立即制止 -/

@[legal_model] structure StopViolationFacts where
  /-- 发现社区矫正对象正在实施违反监督管理规定的行为或者违反人民法院禁止令等违法行为。 -/
  discoversOngoingViolation : FactStatus
  /-- 立即制止。 -/
  immediatelyStops : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art31StopViolation :
    LegalModel (StopViolationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 31 "1"
       "社区矫正机构发现社区矫正对象正在实施违反监督管理规定的行为或者违反人民法院禁止令等违法行为的，应当立即制止"
     methods := [.literal]
     conclusion := "发现正在实施违反监督管理规定的行为或者违反人民法院禁止令等违法行为 ∧ 立即制止的，第31条第一句要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第31条第一句发现违法行为立即制止的二要件：“违反监督管理规定的行为或者违反人民法院禁止令等违法行为”“立即”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否发现社区矫正对象正在实施违反监督管理规定的行为或者违反人民法院禁止令等违法行为，是否立即制止。"] },
   fun f => f.discoversOngoingViolation.and f.immediatelyStops⟩

theorem art31_stop_violation_iff (f : StopViolationFacts) :
    art31StopViolation.expected f = .established ↔
      (f.discoversOngoingViolation = .established ∧
        f.immediatelyStops = .established) := by
  unfold art31StopViolation
  simp only [FactStatus.and_eq_established_iff]

theorem art31_stop_violation_negated_iff (f : StopViolationFacts) :
    art31StopViolation.expected f = .negated ↔
      (f.discoversOngoingViolation = .negated ∨
        f.immediatelyStops = .negated) := by
  unfold art31StopViolation
  simp only [FactStatus.and_eq_negated_iff]

theorem art31_stop_violation_edges :
    art31StopViolation.expected ⟨.established, .established⟩ = .established ∧
    art31StopViolation.expected ⟨.negated, .established⟩ = .negated ∧
    art31StopViolation.expected ⟨.established, .negated⟩ = .negated ∧
    art31StopViolation.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第31条第二句：制止无效立即通知公安机关 -/

@[legal_model] structure NotifyPoliceFacts where
  /-- 制止无效。 -/
  stoppingIneffective : FactStatus
  /-- 立即通知公安机关到场处置。 -/
  immediatelyNotifiesPublicSecurityOrgan : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art31NotifyPolice :
    LegalModel (NotifyPoliceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 31 "1"
       "制止无效的，应当立即通知公安机关到场处置。"
     methods := [.literal]
     conclusion := "制止无效 ∧ 立即通知公安机关到场处置的，第31条第二句要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第31条第二句制止无效时通知公安机关的二要件：“制止无效”“到场处置”“立即”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否制止无效，是否立即通知公安机关到场处置。"] },
   fun f =>
     f.stoppingIneffective.and f.immediatelyNotifiesPublicSecurityOrgan⟩

theorem art31_notify_police_iff (f : NotifyPoliceFacts) :
    art31NotifyPolice.expected f = .established ↔
      (f.stoppingIneffective = .established ∧
        f.immediatelyNotifiesPublicSecurityOrgan = .established) := by
  unfold art31NotifyPolice
  simp only [FactStatus.and_eq_established_iff]

theorem art31_notify_police_negated_iff (f : NotifyPoliceFacts) :
    art31NotifyPolice.expected f = .negated ↔
      (f.stoppingIneffective = .negated ∨
        f.immediatelyNotifiesPublicSecurityOrgan = .negated) := by
  unfold art31NotifyPolice
  simp only [FactStatus.and_eq_negated_iff]

theorem art31_notify_police_edges :
    art31NotifyPolice.expected ⟨.established, .established⟩ = .established ∧
    art31NotifyPolice.expected ⟨.negated, .established⟩ = .negated ∧
    art31NotifyPolice.expected ⟨.established, .negated⟩ = .negated ∧
    art31NotifyPolice.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art31StopViolation.reading.source.provision.article.base,
        art31StopViolation.reading.source.provision.paragraph),
      (art31NotifyPolice.reading.source.provision.article.base,
        art31NotifyPolice.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(31, "1"), (31, "1")] := rfl

end CnLaw.Semantics.CommunityCorrections.StopAndNotify
