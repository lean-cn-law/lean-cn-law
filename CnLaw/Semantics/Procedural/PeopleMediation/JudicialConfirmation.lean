import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Procedural.PeopleMediation.Organization

/-!
# 《中华人民共和国人民调解法》第三十三条：司法确认、强制执行申请与确认无效后的救济

现行《中华人民共和国人民调解法》（`cn_09_009`，2010-08-28 通过，2011-01-01 施行）第三十三条：

经人民调解委员会调解达成调解协议后，双方当事人认为有必要的，可以自调解协议生效之日起三十日内共同向人民法院申请司法确认，人民法院应当及时对调解协议进行审查，依法确认调解协议的效力。

人民法院依法确认调解协议有效，一方当事人拒绝履行或者未全部履行的，对方当事人可以向人民法院申请强制执行。

人民法院依法确认调解协议无效的，当事人可以通过人民调解方式变更原调解协议或者达成新的调解协议，也可以向人民法院提起诉讼。

本模块分款核验第33条：
- 第1款前段：双方认为必要 ∧ 自协议生效之日起三十日内 ∧ 共同向人民法院申请司法确认 → 申请要求成立（精确 `Nat` 日数 ≤ 30）。
- 第1款后段：人民法院及时审查并依法确认调解协议效力 → 要求成立。
- 第2款：人民法院确认协议有效 ∧ 一方拒绝履行或未全部履行 → 对方可以向人民法院申请强制执行。
- 第3款：人民法院确认协议无效 → 当事人可通过人民调解变更或达成新协议，也可提起诉讼。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Procedural.PeopleMediation.JudicialConfirmation

open CnLaw CnLaw.Organization

@[legal_model] structure ConfirmationApplicationFacts where
  /-- 双方当事人认为有必要申请司法确认。 -/
  bothPartiesDeemConfirmationNecessary : FactStatus
  /-- 自调解协议生效之日起经过的天数。 -/
  daysSinceAgreementEffective : Nat
  /-- 双方共同向人民法院提出司法确认申请。 -/
  jointApplicationForJudicialConfirmation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art33ConfirmationApplication :
    LegalModel (ConfirmationApplicationFacts → FactStatus) :=
  ⟨{ source := CnLaw.Semantics.PeopleMediation.mediationFamily.source .enacted2010 33 "1"
       "经人民调解委员会调解达成调解协议后，双方当事人认为有必要的，可以自调解协议生效之日起三十日内共同向人民法院申请司法确认，人民法院应当及时对调解协议进行审查，依法确认调解协议的效力。"
     methods := [.literal]
     conclusion := "双方认为必要 ∧ 自协议生效之日起三十日内（天数 ≤ 30）∧ 共同向人民法院申请司法确认的，第33条第1款前段申请要求成立；否则不成立。"
     scopeNote := "只核第33条第1款前段：双方必要判断、共同申请及三十日日数的认定由外部事实或有权解释核定；“可以”为授权性规范；三十日用精确 Nat 日数 ≤ 30 建模。"
     externalFacts := ["双方当事人是否认为有必要，是否自调解协议生效之日起三十日内，是否共同向人民法院申请司法确认。"] },
   fun f =>
     (f.bothPartiesDeemConfirmationNecessary.and
        (FactStatus.ofBool (decide (f.daysSinceAgreementEffective ≤ 30)))).and
        f.jointApplicationForJudicialConfirmation⟩

theorem art33_confirmation_application_iff (f : ConfirmationApplicationFacts) :
    art33ConfirmationApplication.expected f = .established ↔
      (f.bothPartiesDeemConfirmationNecessary = .established ∧
        f.daysSinceAgreementEffective ≤ 30 ∧
        f.jointApplicationForJudicialConfirmation = .established) := by
  unfold art33ConfirmationApplication
  by_cases h : f.daysSinceAgreementEffective ≤ 30 <;>
    simp [FactStatus.and_eq_established_iff, FactStatus.ofBool, h]

theorem art33_confirmation_application_negated_iff (f : ConfirmationApplicationFacts) :
    art33ConfirmationApplication.expected f = .negated ↔
      (f.bothPartiesDeemConfirmationNecessary = .negated ∨
        ¬ (f.daysSinceAgreementEffective ≤ 30) ∨
        f.jointApplicationForJudicialConfirmation = .negated) := by
  unfold art33ConfirmationApplication
  by_cases h : f.daysSinceAgreementEffective ≤ 30 <;>
    simp [FactStatus.and_eq_negated_iff, FactStatus.ofBool, h]

theorem art33_confirmation_application_edges :
    art33ConfirmationApplication.expected ⟨.established, 30, .established⟩ = .established ∧
    art33ConfirmationApplication.expected ⟨.established, 31, .established⟩ = .negated ∧
    art33ConfirmationApplication.expected ⟨.negated, 30, .established⟩ = .negated ∧
    art33ConfirmationApplication.expected ⟨.established, 30, .negated⟩ = .negated ∧
    art33ConfirmationApplication.expected ⟨.undetermined, 30, .established⟩ = .undetermined := by
  decide

@[legal_model] structure CourtReviewFacts where
  /-- 人民法院及时对调解协议进行审查并依法确认调解协议的效力。 -/
  courtTimelyReviewsAndConfirmsEffectivenessAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art33CourtReview :
    LegalModel (CourtReviewFacts → FactStatus) :=
  ⟨{ source := CnLaw.Semantics.PeopleMediation.mediationFamily.source .enacted2010 33 "1"
       "经人民调解委员会调解达成调解协议后，双方当事人认为有必要的，可以自调解协议生效之日起三十日内共同向人民法院申请司法确认，人民法院应当及时对调解协议进行审查，依法确认调解协议的效力。"
     methods := [.literal]
     conclusion := "人民法院及时对调解协议进行审查并依法确认调解协议效力的，第33条第1款后段要求成立；否则不成立。"
     scopeNote := "只核第33条第1款后段：及时审查及依法确认效力的认定由外部事实或有权解释核定。"
     externalFacts := ["人民法院是否及时对调解协议进行审查，是否依法确认调解协议的效力。"] },
   fun f => f.courtTimelyReviewsAndConfirmsEffectivenessAccordingToLaw⟩

theorem art33_court_review_iff (f : CourtReviewFacts) :
    art33CourtReview.expected f = .established ↔
      f.courtTimelyReviewsAndConfirmsEffectivenessAccordingToLaw = .established := by
  unfold art33CourtReview
  rfl

theorem art33_court_review_negated_iff (f : CourtReviewFacts) :
    art33CourtReview.expected f = .negated ↔
      f.courtTimelyReviewsAndConfirmsEffectivenessAccordingToLaw = .negated := by
  unfold art33CourtReview
  rfl

theorem art33_court_review_edges :
    art33CourtReview.expected ⟨.established⟩ = .established ∧
    art33CourtReview.expected ⟨.negated⟩ = .negated ∧
    art33CourtReview.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure EnforcementFacts where
  /-- 人民法院依法确认调解协议有效。 -/
  courtConfirmedAgreementValid : FactStatus
  /-- 一方当事人拒绝履行或者未全部履行。 -/
  onePartyRefusesOrFailsToFullyPerform : FactStatus
  /-- 对方当事人可以向人民法院申请强制执行。 -/
  otherPartyMayApplyForCompulsoryEnforcement : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art33EnforcementApplication :
    LegalModel (EnforcementFacts → FactStatus) :=
  ⟨{ source := CnLaw.Semantics.PeopleMediation.mediationFamily.source .enacted2010 33 "2"
       "人民法院依法确认调解协议有效，一方当事人拒绝履行或者未全部履行的，对方当事人可以向人民法院申请强制执行。"
     methods := [.literal]
     conclusion := "未确认协议有效 ∨ 无拒绝或未全部履行情形 ∨ 对方可以向人民法院申请强制执行的，第33条第2款要求成立；确认有效且一方拒绝或未全部履行而对方不得申请执行的不成立。"
     scopeNote := "只核第33条第2款条件式：确认有效、拒绝或未全部履行及申请强制执行权的认定由外部事实或有权解释核定。"
     externalFacts := ["人民法院是否依法确认调解协议有效，一方是否拒绝履行或未全部履行，对方是否可以向人民法院申请强制执行。"] },
   fun f =>
     (f.courtConfirmedAgreementValid.and
        f.onePartyRefusesOrFailsToFullyPerform).not.or
        f.otherPartyMayApplyForCompulsoryEnforcement⟩

theorem art33_enforcement_application_iff (f : EnforcementFacts) :
    art33EnforcementApplication.expected f = .established ↔
      (f.courtConfirmedAgreementValid = .negated ∨
        f.onePartyRefusesOrFailsToFullyPerform = .negated ∨
        f.otherPartyMayApplyForCompulsoryEnforcement = .established) := by
  unfold art33EnforcementApplication
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]
  grind

theorem art33_enforcement_application_negated_iff (f : EnforcementFacts) :
    art33EnforcementApplication.expected f = .negated ↔
      (f.courtConfirmedAgreementValid = .established ∧
        f.onePartyRefusesOrFailsToFullyPerform = .established ∧
        f.otherPartyMayApplyForCompulsoryEnforcement = .negated) := by
  unfold art33EnforcementApplication
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]
  grind

theorem art33_enforcement_application_edges :
    art33EnforcementApplication.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art33EnforcementApplication.expected ⟨.established, .established, .established⟩ = .established ∧
    art33EnforcementApplication.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art33EnforcementApplication.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art33EnforcementApplication.expected ⟨.undetermined, .established, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure InvalidityRemediesFacts where
  /-- 人民法院依法确认调解协议无效。 -/
  courtConfirmedAgreementInvalid : FactStatus
  /-- 当事人可通过人民调解变更原协议或达成新协议，也可向人民法院提起诉讼。 -/
  partiesMayModifyOrMakeNewAgreementOrSue : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art33InvalidityRemedies :
    LegalModel (InvalidityRemediesFacts → FactStatus) :=
  ⟨{ source := CnLaw.Semantics.PeopleMediation.mediationFamily.source .enacted2010 33 "3"
       "人民法院依法确认调解协议无效的，当事人可以通过人民调解方式变更原调解协议或者达成新的调解协议，也可以向人民法院提起诉讼。"
     methods := [.literal]
     conclusion := "未确认协议无效 ∨ 当事人可通过人民调解变更或达成新协议或向人民法院提起诉讼的，第33条第3款要求成立；确认无效而无上述救济途径的不成立。"
     scopeNote := "只核第33条第3款条件式：确认无效及人民调解变更、新协议、起诉救济之认定由外部事实或有权解释核定。"
     externalFacts := ["人民法院是否依法确认调解协议无效，当事人是否可通过人民调解变更原协议或达成新协议，也可向人民法院提起诉讼。"] },
   fun f =>
     f.courtConfirmedAgreementInvalid.not.or f.partiesMayModifyOrMakeNewAgreementOrSue⟩

theorem art33_invalidity_remedies_iff (f : InvalidityRemediesFacts) :
    art33InvalidityRemedies.expected f = .established ↔
      (f.courtConfirmedAgreementInvalid = .negated ∨
        f.partiesMayModifyOrMakeNewAgreementOrSue = .established) := by
  unfold art33InvalidityRemedies
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art33_invalidity_remedies_negated_iff (f : InvalidityRemediesFacts) :
    art33InvalidityRemedies.expected f = .negated ↔
      (f.courtConfirmedAgreementInvalid = .established ∧
        f.partiesMayModifyOrMakeNewAgreementOrSue = .negated) := by
  unfold art33InvalidityRemedies
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art33_invalidity_remedies_edges :
    art33InvalidityRemedies.expected ⟨.negated, .negated⟩ = .established ∧
    art33InvalidityRemedies.expected ⟨.established, .established⟩ = .established ∧
    art33InvalidityRemedies.expected ⟨.established, .negated⟩ = .negated ∧
    art33InvalidityRemedies.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art33ConfirmationApplication.reading.source.provision.article.base,
        art33ConfirmationApplication.reading.source.provision.paragraph),
     (art33CourtReview.reading.source.provision.article.base,
        art33CourtReview.reading.source.provision.paragraph),
     (art33EnforcementApplication.reading.source.provision.article.base,
        art33EnforcementApplication.reading.source.provision.paragraph),
     (art33InvalidityRemedies.reading.source.provision.article.base,
        art33InvalidityRemedies.reading.source.provision.paragraph)] =
      [(33, "1"), (33, "1"), (33, "2"), (33, "3")] := rfl

end CnLaw.Semantics.Procedural.PeopleMediation.JudicialConfirmation
