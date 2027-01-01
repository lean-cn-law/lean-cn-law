import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Procedural.PeopleMediation.Organization

/-!
# 《中华人民共和国人民调解法》第三十一条：调解协议法律约束力与履行监督

现行《中华人民共和国人民调解法》（`cn_09_009`，2010-08-28 通过，2011-01-01 施行）第三十一条：

经人民调解委员会调解达成的调解协议，具有法律约束力，当事人应当按照约定履行。

人民调解委员会应当对调解协议的履行情况进行监督，督促当事人履行约定的义务。

本模块分款核验第31条：
- 第1款：调解协议具有法律约束力 ∧ 当事人按照约定履行 → 第1款要求成立。
- 第2款：人民调解委员会监督调解协议履行情况 ∧ 督促当事人履行约定义务 → 第2款要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Procedural.PeopleMediation.AgreementBindingForceAndSupervision

open CnLaw CnLaw.Organization

@[legal_model] structure BindingForceFacts where
  /-- 经人民调解委员会调解达成的调解协议具有法律约束力。 -/
  mediationAgreementHasLegalBindingForce : FactStatus
  /-- 当事人按照约定履行。 -/
  partiesPerformAsAgreed : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art31BindingForce :
    LegalModel (BindingForceFacts → FactStatus) :=
  ⟨{ source := CnLaw.Semantics.PeopleMediation.mediationFamily.source .enacted2010 31 "1"
       "经人民调解委员会调解达成的调解协议，具有法律约束力，当事人应当按照约定履行。"
     methods := [.literal]
     conclusion := "经人民调解委员会调解达成的调解协议具有法律约束力 ∧ 当事人按照约定履行的，第31条第1款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第31条第1款两要件：调解协议法律约束力与按约履行的认定由外部事实或有权解释核定。"
     externalFacts := ["经人民调解委员会调解达成的调解协议是否具有法律约束力，当事人是否按照约定履行。"] },
   fun f =>
     f.mediationAgreementHasLegalBindingForce.and f.partiesPerformAsAgreed⟩

theorem art31_binding_force_iff (f : BindingForceFacts) :
    art31BindingForce.expected f = .established ↔
      (f.mediationAgreementHasLegalBindingForce = .established ∧
        f.partiesPerformAsAgreed = .established) := by
  unfold art31BindingForce
  simp only [FactStatus.and_eq_established_iff]

theorem art31_binding_force_negated_iff (f : BindingForceFacts) :
    art31BindingForce.expected f = .negated ↔
      (f.mediationAgreementHasLegalBindingForce = .negated ∨
        f.partiesPerformAsAgreed = .negated) := by
  unfold art31BindingForce
  simp only [FactStatus.and_eq_negated_iff]

theorem art31_binding_force_edges :
    art31BindingForce.expected ⟨.established, .established⟩ = .established ∧
    art31BindingForce.expected ⟨.negated, .established⟩ = .negated ∧
    art31BindingForce.expected ⟨.established, .negated⟩ = .negated ∧
    art31BindingForce.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure SupervisionFacts where
  /-- 人民调解委员会对调解协议的履行情况进行监督。 -/
  committeeSupervisesPerformanceOfAgreement : FactStatus
  /-- 督促当事人履行约定的义务。 -/
  committeeUrgesPartiesToPerformAgreedObligations : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art31Supervision :
    LegalModel (SupervisionFacts → FactStatus) :=
  ⟨{ source := CnLaw.Semantics.PeopleMediation.mediationFamily.source .enacted2010 31 "2"
       "人民调解委员会应当对调解协议的履行情况进行监督，督促当事人履行约定的义务。"
     methods := [.literal]
     conclusion := "人民调解委员会监督调解协议履行情况 ∧ 督促当事人履行约定义务的，第31条第2款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第31条第2款两要件：履行监督与督促履行的认定由外部事实或有权解释核定。"
     externalFacts := ["人民调解委员会是否对调解协议履行情况进行监督，是否督促当事人履行约定义务。"] },
   fun f =>
     f.committeeSupervisesPerformanceOfAgreement.and
       f.committeeUrgesPartiesToPerformAgreedObligations⟩

theorem art31_supervision_iff (f : SupervisionFacts) :
    art31Supervision.expected f = .established ↔
      (f.committeeSupervisesPerformanceOfAgreement = .established ∧
        f.committeeUrgesPartiesToPerformAgreedObligations = .established) := by
  unfold art31Supervision
  simp only [FactStatus.and_eq_established_iff]

theorem art31_supervision_negated_iff (f : SupervisionFacts) :
    art31Supervision.expected f = .negated ↔
      (f.committeeSupervisesPerformanceOfAgreement = .negated ∨
        f.committeeUrgesPartiesToPerformAgreedObligations = .negated) := by
  unfold art31Supervision
  simp only [FactStatus.and_eq_negated_iff]

theorem art31_supervision_edges :
    art31Supervision.expected ⟨.established, .established⟩ = .established ∧
    art31Supervision.expected ⟨.negated, .established⟩ = .negated ∧
    art31Supervision.expected ⟨.established, .negated⟩ = .negated ∧
    art31Supervision.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art31BindingForce.reading.source.provision.article.base,
        art31BindingForce.reading.source.provision.paragraph),
     (art31Supervision.reading.source.provision.article.base,
        art31Supervision.reading.source.provision.paragraph)] =
      [(31, "1"), (31, "2")] := rfl

end CnLaw.Semantics.Procedural.PeopleMediation.AgreementBindingForceAndSupervision
