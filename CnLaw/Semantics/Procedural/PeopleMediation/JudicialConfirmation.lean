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

各款限于经人民调解委员会调解达成的协议。第一款分别核对共同申请和法院审查。
第二、三款以同一协议的已核实司法结论为准，分别计算申请执行和无效后的救济条件。
本条不能回答其他程序能否确认私下和解，也不代替法院裁判。
-/

namespace CnLaw.Semantics.Procedural.PeopleMediation.JudicialConfirmation

open CnLaw CnLaw.Organization

@[legal_model] structure ConfirmationApplicationFacts where
  /-- 该协议经人民调解委员会调解达成。 -/
  agreedThroughPeopleMediationCommittee : FactStatus
  /-- 双方均认为有必要申请司法确认。 -/
  bothPartiesDeemConfirmationNecessary : FactStatus
  /-- 自生效起已经过的核实日数。只处理普通期限，特殊顺延另核。 -/
  daysSinceAgreementEffective : Nat
  /-- 双方已共同向人民法院提出司法确认申请。 -/
  jointApplicationForJudicialConfirmation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art33ConfirmationApplication :
    LegalModel (ConfirmationApplicationFacts → FactStatus) :=
  ⟨{ source := CnLaw.Semantics.PeopleMediation.mediationFamily.source .enacted2010 33 "1"
       "经人民调解委员会调解达成调解协议后，双方当事人认为有必要的，可以自调解协议生效之日起三十日内共同向人民法院申请司法确认，人民法院应当及时对调解协议进行审查，依法确认调解协议的效力。"
     methods := [.literal]
     conclusion := "协议经人民调解委员会调解达成，双方均认为有必要，在生效之日起三十日内共同向法院申请的，符合本款申请要求。"
     scopeNote := "只核实际提出的申请是否满足本款。有效起点和经过日数已核定，特殊期限调整及其他确认程序另核。"
     externalFacts := ["是否经人民调解委员会调解达成、双方的必要性判断、生效后经过日数及是否共同向人民法院申请。"] },
   fun f => f.agreedThroughPeopleMediationCommittee.and
     (f.bothPartiesDeemConfirmationNecessary.and
       ((FactStatus.ofBool (decide (f.daysSinceAgreementEffective ≤ 30))).and
         f.jointApplicationForJudicialConfirmation))⟩

theorem art33_confirmation_application_iff (f : ConfirmationApplicationFacts) :
    art33ConfirmationApplication.expected f = .established ↔
      f.agreedThroughPeopleMediationCommittee = .established ∧
      f.bothPartiesDeemConfirmationNecessary = .established ∧
      (f.daysSinceAgreementEffective ≤ 30) ∧
      f.jointApplicationForJudicialConfirmation = .established := by
  unfold art33ConfirmationApplication
  by_cases h : f.daysSinceAgreementEffective ≤ 30 <;>
    simp [FactStatus.and_eq_established_iff, FactStatus.ofBool, h]

theorem art33_confirmation_application_negated_iff (f : ConfirmationApplicationFacts) :
    art33ConfirmationApplication.expected f = .negated ↔
      f.agreedThroughPeopleMediationCommittee = .negated ∨
      f.bothPartiesDeemConfirmationNecessary = .negated ∨
      ¬ (f.daysSinceAgreementEffective ≤ 30) ∨
      f.jointApplicationForJudicialConfirmation = .negated := by
  unfold art33ConfirmationApplication
  by_cases h : f.daysSinceAgreementEffective ≤ 30 <;>
    simp [FactStatus.and_eq_negated_iff, FactStatus.ofBool, h]

theorem art33_confirmation_application_edges :
    art33ConfirmationApplication.expected ⟨.established, .established, 30, .established⟩ = .established ∧
    art33ConfirmationApplication.expected ⟨.negated, .established, 30, .established⟩ = .negated ∧
    art33ConfirmationApplication.expected ⟨.undetermined, .established, 30, .established⟩ = .undetermined ∧
    art33ConfirmationApplication.expected ⟨.established, .negated, 30, .established⟩ = .negated ∧
    art33ConfirmationApplication.expected ⟨.established, .undetermined, 30, .established⟩ = .undetermined ∧
    art33ConfirmationApplication.expected ⟨.established, .established, 30, .negated⟩ = .negated ∧
    art33ConfirmationApplication.expected ⟨.established, .established, 30, .undetermined⟩ = .undetermined ∧
    art33ConfirmationApplication.expected ⟨.established, .established, 31, .established⟩ = .negated ∧
    art33ConfirmationApplication.expected ⟨.undetermined, .established, 31, .established⟩ = .negated ∧
    art33ConfirmationApplication.expected ⟨.negated, .undetermined, 30, .undetermined⟩ = .negated ∧
    art33ConfirmationApplication.expected ⟨.established, .established, 0, .established⟩ = .established := by decide

/-- 同一协议同一时点的法院结论。尚无确认和证据待核须区分。 -/
@[legal_model, legal_non_action] inductive CourtFinding where
  | valid | invalid | noConfirmation | unverified
  deriving DecidableEq, Repr

attribute [legal_auxiliary "已查明尚无法院确认，不是额外的司法结论"] CourtFinding.noConfirmation
attribute [legal_auxiliary "司法确认情况的证据不足"] CourtFinding.unverified

@[legal_auxiliary "将已核实的司法结论投影为三值事实，未核实的输入保持未知"]
def CourtFinding.indicates (x : CourtFinding) (select : CourtFinding → Bool) : FactStatus :=
  match x with
  | .unverified => .undetermined
  | _ => FactStatus.ofBool (select x)

@[legal_model] structure CourtReviewFacts where
  /-- 同一协议的申请事实。 -/
  application : ConfirmationApplicationFacts
  /-- 人民法院及时审查该协议。 -/
  timelyReview : FactStatus
  /-- 人民法院依法作出的效力确认情况。 -/
  finding : CourtFinding
  deriving DecidableEq, Repr

@[legal_model] def art33CourtReview :
    LegalModel (CourtReviewFacts → FactStatus) :=
  ⟨{ source := CnLaw.Semantics.PeopleMediation.mediationFamily.source .enacted2010 33 "1"
       "经人民调解委员会调解达成调解协议后，双方当事人认为有必要的，可以自调解协议生效之日起三十日内共同向人民法院申请司法确认，人民法院应当及时对调解协议进行审查，依法确认调解协议的效力。"
     methods := [.literal]
     conclusion := "本款申请条件成立，法院及时审查并依法确认效力，审查要求得到履行。"
     scopeNote := "确认有效和确认无效都可以是效力审查的结论。只核本条所涉程序。"
     externalFacts := ["经人民调解委员会调解达成的协议及申请各事实，法院审查是否及时、效力结论。"] },
   fun f => (art33ConfirmationApplication.expected f.application).and (f.timelyReview.and (f.finding.indicates (fun x => x == .valid || x == .invalid)))⟩

theorem art33_court_review_iff (f : CourtReviewFacts) :
    art33CourtReview.expected f = .established ↔
      art33ConfirmationApplication.expected f.application = .established ∧
      (f.timelyReview = .established ∧ f.finding.indicates (fun x => x == .valid || x == .invalid) = .established) := by
  unfold art33CourtReview
  simp only [FactStatus.and_eq_established_iff]

theorem art33_court_review_negated_iff (f : CourtReviewFacts) :
    art33CourtReview.expected f = .negated ↔
      art33ConfirmationApplication.expected f.application = .negated ∨
      (f.timelyReview = .negated ∨ f.finding.indicates (fun x => x == .valid || x == .invalid) = .negated) := by
  unfold art33CourtReview
  simp only [FactStatus.and_eq_negated_iff]

theorem art33_court_review_edges :
    art33CourtReview.expected ⟨⟨.established, .established, 30, .established⟩, .established, .valid⟩ = .established ∧
    art33CourtReview.expected ⟨⟨.negated, .established, 30, .established⟩, .established, .valid⟩ = .negated ∧
    art33CourtReview.expected ⟨⟨.undetermined, .established, 30, .established⟩, .established, .valid⟩ = .undetermined ∧
    art33CourtReview.expected ⟨⟨.established, .established, 31, .established⟩, .established, .valid⟩ = .negated ∧
    art33CourtReview.expected ⟨⟨.established, .established, 30, .established⟩, .negated, .valid⟩ = .negated ∧
    art33CourtReview.expected ⟨⟨.established, .established, 30, .established⟩, .undetermined, .invalid⟩ = .undetermined ∧
    art33CourtReview.expected ⟨⟨.established, .established, 30, .established⟩, .established, .invalid⟩ = .established ∧
    art33CourtReview.expected ⟨⟨.established, .established, 30, .established⟩, .established, .noConfirmation⟩ = .negated ∧
    art33CourtReview.expected ⟨⟨.established, .established, 30, .established⟩, .established, .unverified⟩ = .undetermined := by decide

@[legal_model] structure DispositionFacts where
  /-- 该协议经人民调解委员会调解达成。 -/
  agreedThroughPeopleMediationCommittee : FactStatus
  /-- 同一协议的司法确认结论。 -/
  finding : CourtFinding
  /-- 一方拒绝履行。 -/
  refusesPerformance : FactStatus
  /-- 该方未全部履行。 -/
  incompletePerformance : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art33EnforcementApplication :
    LegalModel (DispositionFacts → FactStatus) :=
  ⟨{ source := CnLaw.Semantics.PeopleMediation.mediationFamily.source .enacted2010 33 "2"
       "人民法院依法确认调解协议有效，一方当事人拒绝履行或者未全部履行的，对方当事人可以向人民法院申请强制执行。"
     methods := [.literal]
     conclusion := "人民调解委员会调解达成协议，法院依法确认有效，且一方拒绝履行或未全部履行，对方可向法院申请强制执行。"
     scopeNote := "只判定本款的申请依据。以法院结论为输入，不由申请事实推定有效或执行结果。"
     externalFacts := ["调解委员会来源、司法确认结果、同一方拒绝履行与未全部履行的事实。"] },
   fun f => f.agreedThroughPeopleMediationCommittee.and ((f.finding.indicates (· == .valid)).and (f.refusesPerformance.or f.incompletePerformance))⟩

theorem art33_enforcement_application_iff (f : DispositionFacts) :
    art33EnforcementApplication.expected f = .established ↔
      f.agreedThroughPeopleMediationCommittee = .established ∧
      (f.finding.indicates (· == .valid) = .established ∧ (f.refusesPerformance = .established ∨ f.incompletePerformance = .established)) := by
  unfold art33EnforcementApplication
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art33_enforcement_application_negated_iff (f : DispositionFacts) :
    art33EnforcementApplication.expected f = .negated ↔
      f.agreedThroughPeopleMediationCommittee = .negated ∨
      (f.finding.indicates (· == .valid) = .negated ∨ (f.refusesPerformance = .negated ∧ f.incompletePerformance = .negated)) := by
  unfold art33EnforcementApplication
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art33_enforcement_application_edges :
    art33EnforcementApplication.expected ⟨.established, .valid, .established, .negated⟩ = .established ∧
    art33EnforcementApplication.expected ⟨.negated, .valid, .established, .negated⟩ = .negated ∧
    art33EnforcementApplication.expected ⟨.undetermined, .valid, .established, .negated⟩ = .undetermined ∧
    art33EnforcementApplication.expected ⟨.established, .valid, .negated, .established⟩ = .established ∧
    art33EnforcementApplication.expected ⟨.established, .valid, .negated, .negated⟩ = .negated ∧
    art33EnforcementApplication.expected ⟨.established, .valid, .established, .undetermined⟩ = .established ∧
    art33EnforcementApplication.expected ⟨.established, .valid, .undetermined, .negated⟩ = .undetermined ∧
    art33EnforcementApplication.expected ⟨.established, .invalid, .established, .established⟩ = .negated ∧
    art33EnforcementApplication.expected ⟨.established, .noConfirmation, .established, .established⟩ = .negated ∧
    art33EnforcementApplication.expected ⟨.established, .unverified, .established, .established⟩ = .undetermined ∧
    art33EnforcementApplication.expected ⟨.established, .unverified, .negated, .negated⟩ = .negated := by decide

@[legal_model] def art33InvalidityRemedies :
    LegalModel (DispositionFacts → FactStatus) :=
  ⟨{ source := CnLaw.Semantics.PeopleMediation.mediationFamily.source .enacted2010 33 "3"
       "人民法院依法确认调解协议无效的，当事人可以通过人民调解方式变更原调解协议或者达成新的调解协议，也可以向人民法院提起诉讼。"
     methods := [.literal]
     conclusion := "人民调解委员会调解达成的协议经法院依法确认无效后，可通过人民调解变更原协议或达成新协议，也可向人民法院起诉。"
     scopeNote := "三种救济共用同一前提。拒绝履行、未全部履行和实际选择途径均非前提。"
     externalFacts := ["是否经人民调解委员会调解达成，法院是否依法确认无效。"] },
   fun f => f.agreedThroughPeopleMediationCommittee.and (f.finding.indicates (· == .invalid))⟩

theorem art33_invalidity_remedies_iff (f : DispositionFacts) :
    art33InvalidityRemedies.expected f = .established ↔
      f.agreedThroughPeopleMediationCommittee = .established ∧
      f.finding.indicates (· == .invalid) = .established := by
  unfold art33InvalidityRemedies
  simp only [FactStatus.and_eq_established_iff]

theorem art33_invalidity_remedies_negated_iff (f : DispositionFacts) :
    art33InvalidityRemedies.expected f = .negated ↔
      f.agreedThroughPeopleMediationCommittee = .negated ∨
      f.finding.indicates (· == .invalid) = .negated := by
  unfold art33InvalidityRemedies
  simp only [FactStatus.and_eq_negated_iff]

theorem art33_invalidity_remedies_edges :
    art33InvalidityRemedies.expected ⟨.established, .invalid, .negated, .negated⟩ = .established ∧
    art33InvalidityRemedies.expected ⟨.negated, .invalid, .negated, .negated⟩ = .negated ∧
    art33InvalidityRemedies.expected ⟨.undetermined, .invalid, .negated, .negated⟩ = .undetermined ∧
    art33InvalidityRemedies.expected ⟨.established, .invalid, .established, .established⟩ = .established ∧
    art33InvalidityRemedies.expected ⟨.established, .invalid, .undetermined, .undetermined⟩ = .established ∧
    art33InvalidityRemedies.expected ⟨.established, .valid, .negated, .negated⟩ = .negated ∧
    art33InvalidityRemedies.expected ⟨.established, .noConfirmation, .negated, .negated⟩ = .negated ∧
    art33InvalidityRemedies.expected ⟨.established, .unverified, .negated, .negated⟩ = .undetermined ∧
    art33InvalidityRemedies.expected ⟨.negated, .unverified, .undetermined, .undetermined⟩ = .negated := by decide

/-- 法定的两类确认结果分别回指第二款和第三款。 -/
@[legal_model] def validFinding : LegalModel (List CourtFinding) :=
  art33EnforcementApplication.withExpected [.valid]
    "第二款以依法确认有效为前提。" "只定位确认结果，履行情况另核。"

@[legal_model] def validMapping : LegalModel.EnumerationMapping validFinding :=
  validFinding.mapSingle "人民法院依法确认调解协议有效"

@[legal_model] def invalidFinding : LegalModel (List CourtFinding) :=
  art33InvalidityRemedies.withExpected [.invalid]
    "第三款以依法确认无效为前提。" "只定位确认结果，救济选择另核。"

@[legal_model] def invalidMapping : LegalModel.EnumerationMapping invalidFinding :=
  invalidFinding.mapSingle "人民法院依法确认调解协议无效"

theorem art33_finding_sources :
    validFinding.reading.source = art33EnforcementApplication.reading.source ∧
    invalidFinding.reading.source = art33InvalidityRemedies.reading.source ∧
    validMapping.entries = [("人民法院依法确认调解协议有效", [.valid])] ∧
    invalidMapping.entries = [("人民法院依法确认调解协议无效", [.invalid])] ∧
    validFinding.expected = [.valid] ∧ invalidFinding.expected = [.invalid] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem art33_routes_exclusive (f : DispositionFacts)
    (h : art33EnforcementApplication.expected f = .established) :
    art33InvalidityRemedies.expected f = .negated := by
  have v := (art33_enforcement_application_iff f).mp h
  apply (art33_invalidity_remedies_negated_iff f).mpr
  right
  have hv := v.2.1
  cases e : f.finding <;> rw [e] at hv <;> first | rfl | contradiction

example :
    [art33ConfirmationApplication.reading.source,
     art33CourtReview.reading.source,
     art33EnforcementApplication.reading.source,
     art33InvalidityRemedies.reading.source].map
      (fun r => (r.provision.article.base, r.provision.paragraph)) =
    [(33, "1"), (33, "1"), (33, "2"), (33, "3")] := rfl

end CnLaw.Semantics.Procedural.PeopleMediation.JudicialConfirmation
