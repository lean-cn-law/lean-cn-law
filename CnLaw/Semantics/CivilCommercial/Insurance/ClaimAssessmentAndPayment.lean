import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国保险法》第二十三条：核定、通知、赔付期限与禁止非法干预

现行《中华人民共和国保险法》（`cn_03_010`，2015-04-24 修正并施行）第二十三条：

保险人收到被保险人或者受益人的赔偿或者给付保险金的请求后，应当及时作出核定；情形复杂的，应当在三十日内作出核定，但合同另有约定的除外。保险人应当将核定结果通知被保险人或者受益人；对属于保险责任的，在与被保险人或者受益人达成赔偿或者给付保险金的协议后十日内，履行赔偿或者给付保险金义务。保险合同对赔偿或者给付保险金的期限有约定的，保险人应当按照约定履行赔偿或者给付保险金义务。

保险人未及时履行前款规定义务的，除支付保险金外，应当赔偿被保险人或者受益人因此受到的损失。

任何单位和个人不得非法干预保险人履行赔偿或者给付保险金的义务，也不得限制被保险人或者受益人取得保险金的权利。

本模块分款及分句核验第23条：
- 第1款：请求后及时核定；情形复杂且非合同另有约定的，三十日内核定；通知核定结果；属于保险责任且达成协议的，十日内履行赔付；合同有期限约定的按约定履行。
- 第2款：未及时履行前款义务 ∧ 因此造成损失 → 除支付保险金外赔偿损失。
- 第3款：不得非法干预 ∧ 不得限制取得保险金权利。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CivilCommercial.Insurance.ClaimAssessmentAndPayment

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 23, "1"⟩
  quotation := "保险人收到被保险人或者受益人的赔偿或者给付保险金的请求后，应当及时作出核定；情形复杂的，应当在三十日内作出核定，但合同另有约定的除外。保险人应当将核定结果通知被保险人或者受益人；对属于保险责任的，在与被保险人或者受益人达成赔偿或者给付保险金的协议后十日内，履行赔偿或者给付保险金义务。保险合同对赔偿或者给付保险金的期限有约定的，保险人应当按照约定履行赔偿或者给付保险金义务。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 23, "2"⟩
  quotation := "保险人未及时履行前款规定义务的，除支付保险金外，应当赔偿被保险人或者受益人因此受到的损失。"

@[legal_source] def paragraph3Text : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 23, "3"⟩
  quotation := "任何单位和个人不得非法干预保险人履行赔偿或者给付保险金的义务，也不得限制被保险人或者受益人取得保险金的权利。"

@[legal_model] structure PromptAssessmentFacts where
  /-- 保险人收到被保险人或者受益人的赔偿或者给付保险金的请求。 -/
  claimRequestReceived : FactStatus
  /-- 及时作出核定。 -/
  makesPromptAssessment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art23PromptAssessment :
    LegalModel (PromptAssessmentFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "收到赔偿或者给付保险金请求 ∧ 及时作出核定的，第23条第1款前段要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第23条第1款前段两要件：收到请求与及时核定的认定（含“及时”）由外部事实或有权解释核定。"
     externalFacts := ["保险人是否收到赔偿或者给付保险金的请求，是否及时作出核定。"] },
   fun f => f.claimRequestReceived.and f.makesPromptAssessment⟩

theorem art23_prompt_assessment_iff (f : PromptAssessmentFacts) :
    art23PromptAssessment.expected f = .established ↔
      (f.claimRequestReceived = .established ∧
        f.makesPromptAssessment = .established) := by
  unfold art23PromptAssessment
  simp only [FactStatus.and_eq_established_iff]

theorem art23_prompt_assessment_negated_iff (f : PromptAssessmentFacts) :
    art23PromptAssessment.expected f = .negated ↔
      (f.claimRequestReceived = .negated ∨
        f.makesPromptAssessment = .negated) := by
  unfold art23PromptAssessment
  simp only [FactStatus.and_eq_negated_iff]

theorem art23_prompt_assessment_edges :
    art23PromptAssessment.expected ⟨.established, .established⟩ = .established ∧
    art23PromptAssessment.expected ⟨.negated, .established⟩ = .negated ∧
    art23PromptAssessment.expected ⟨.established, .negated⟩ = .negated ∧
    art23PromptAssessment.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure ComplexCaseDeadlineFacts where
  /-- 情形复杂。 -/
  caseComplex : FactStatus
  /-- 合同另有约定。 -/
  contractAgreesOtherwise : FactStatus
  /-- 自收到请求到作出核定所经过的天数（自然日，精确整数）。 -/
  assessmentDays : Nat
  deriving DecidableEq, Repr

@[legal_model] def art23ComplexCaseDeadline :
    LegalModel (ComplexCaseDeadlineFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "情形复杂 ∧ 非合同另有约定 ∧ 三十日内（assessmentDays ≤ 30）作出核定的，第23条第1款复杂情形期限要求成立；否则不成立。"
     scopeNote := "只核第23条第1款复杂情形三十日期限：复杂情形、合同另有约定及经过天数的认定由外部事实或有权解释核定；期间以精确整数天数表达。"
     externalFacts := ["情形是否复杂，合同是否另有约定，自收到请求到核定是否已过三十日。"] },
   fun f =>
     (f.caseComplex.and f.contractAgreesOtherwise.not).and
       (FactStatus.ofBool (decide (f.assessmentDays ≤ 30)))⟩

theorem art23_complex_case_deadline_iff (f : ComplexCaseDeadlineFacts) :
    art23ComplexCaseDeadline.expected f = .established ↔
      (f.caseComplex = .established ∧
        f.contractAgreesOtherwise = .negated ∧
        f.assessmentDays ≤ 30) := by
  unfold art23ComplexCaseDeadline
  by_cases h : f.assessmentDays ≤ 30 <;>
    simp [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
      FactStatus.ofBool, h]

theorem art23_complex_case_deadline_negated_iff (f : ComplexCaseDeadlineFacts) :
    art23ComplexCaseDeadline.expected f = .negated ↔
      (f.caseComplex = .negated ∨
        f.contractAgreesOtherwise = .established ∨
        ¬ f.assessmentDays ≤ 30) := by
  unfold art23ComplexCaseDeadline
  by_cases h : f.assessmentDays ≤ 30 <;>
    simp [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
      FactStatus.ofBool, h]

theorem art23_complex_case_deadline_edges :
    art23ComplexCaseDeadline.expected ⟨.established, .negated, 30⟩ = .established ∧
    art23ComplexCaseDeadline.expected ⟨.established, .negated, 31⟩ = .negated ∧
    art23ComplexCaseDeadline.expected ⟨.established, .established, 1⟩ = .negated ∧
    art23ComplexCaseDeadline.expected ⟨.negated, .negated, 1⟩ = .negated ∧
    art23ComplexCaseDeadline.expected ⟨.undetermined, .negated, 30⟩ = .undetermined := by
  decide

@[legal_model] structure AssessmentNoticeFacts where
  /-- 将核定结果通知被保险人或者受益人。 -/
  notifiesAssessmentResult : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art23AssessmentNotice :
    LegalModel (AssessmentNoticeFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "将核定结果通知被保险人或者受益人的，第23条第1款通知要求成立；否则不成立。"
     scopeNote := "只核第23条第1款核定结果通知：通知对象与方式的认定由外部事实或有权解释核定。"
     externalFacts := ["是否将核定结果通知被保险人或者受益人。"] },
   fun f => f.notifiesAssessmentResult⟩

theorem art23_assessment_notice_iff (f : AssessmentNoticeFacts) :
    art23AssessmentNotice.expected f = .established ↔
      f.notifiesAssessmentResult = .established := by
  unfold art23AssessmentNotice
  rfl

theorem art23_assessment_notice_negated_iff (f : AssessmentNoticeFacts) :
    art23AssessmentNotice.expected f = .negated ↔
      f.notifiesAssessmentResult = .negated := by
  unfold art23AssessmentNotice
  rfl

theorem art23_assessment_notice_edges :
    art23AssessmentNotice.expected ⟨.established⟩ = .established ∧
    art23AssessmentNotice.expected ⟨.negated⟩ = .negated ∧
    art23AssessmentNotice.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure PaymentTenDaysFacts where
  /-- 属于保险责任。 -/
  belongsToInsuranceLiability : FactStatus
  /-- 与被保险人或者受益人达成赔偿或者给付保险金的协议。 -/
  agreementReached : FactStatus
  /-- 达成协议后到履行赔付所经过的天数（自然日，精确整数）。 -/
  paymentDays : Nat
  deriving DecidableEq, Repr

@[legal_model] def art23PaymentWithinTenDays :
    LegalModel (PaymentTenDaysFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "属于保险责任 ∧ 达成协议 ∧ 协议后十日内（paymentDays ≤ 10）履行赔偿或者给付保险金义务的，第23条第1款十日期限要求成立；否则不成立。"
     scopeNote := "只核第23条第1款协议后十日期限：属于保险责任、达成协议及经过天数的认定由外部事实或有权解释核定；期间以精确整数天数表达。"
     externalFacts := ["是否属于保险责任，是否达成赔偿或者给付保险金协议，达成协议后至履行是否已过十日。"] },
   fun f =>
     (f.belongsToInsuranceLiability.and f.agreementReached).and
       (FactStatus.ofBool (decide (f.paymentDays ≤ 10)))⟩

theorem art23_payment_within_ten_days_iff (f : PaymentTenDaysFacts) :
    art23PaymentWithinTenDays.expected f = .established ↔
      (f.belongsToInsuranceLiability = .established ∧
        f.agreementReached = .established ∧
        f.paymentDays ≤ 10) := by
  unfold art23PaymentWithinTenDays
  by_cases h : f.paymentDays ≤ 10 <;>
    simp [FactStatus.and_eq_established_iff, FactStatus.ofBool, h]

theorem art23_payment_within_ten_days_negated_iff (f : PaymentTenDaysFacts) :
    art23PaymentWithinTenDays.expected f = .negated ↔
      (f.belongsToInsuranceLiability = .negated ∨
        f.agreementReached = .negated ∨
        ¬ f.paymentDays ≤ 10) := by
  unfold art23PaymentWithinTenDays
  by_cases h : f.paymentDays ≤ 10 <;>
    simp [FactStatus.and_eq_negated_iff, FactStatus.ofBool, h]

theorem art23_payment_within_ten_days_edges :
    art23PaymentWithinTenDays.expected ⟨.established, .established, 10⟩ = .established ∧
    art23PaymentWithinTenDays.expected ⟨.established, .established, 11⟩ = .negated ∧
    art23PaymentWithinTenDays.expected ⟨.negated, .established, 10⟩ = .negated ∧
    art23PaymentWithinTenDays.expected ⟨.established, .negated, 10⟩ = .negated ∧
    art23PaymentWithinTenDays.expected ⟨.undetermined, .established, 10⟩ = .undetermined := by
  decide

@[legal_model] structure ContractPeriodPaymentFacts where
  /-- 保险合同对赔偿或者给付保险金的期限有约定。 -/
  contractAgreesPaymentPeriod : FactStatus
  /-- 保险人按照约定履行赔偿或者给付保险金义务。 -/
  performsPerAgreedPeriod : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art23ContractPeriodPayment :
    LegalModel (ContractPeriodPaymentFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "保险合同对赔付期限有约定 ∧ 保险人按约定履行赔付义务的，第23条第1款约定履行要求成立；否则不成立。"
     scopeNote := "只核第23条第1款合同期限约定履行：约定存在与按约履行的认定由外部事实或有权解释核定。"
     externalFacts := ["保险合同是否对赔偿或者给付保险金期限有约定，保险人是否按约定履行。"] },
   fun f =>
     f.contractAgreesPaymentPeriod.and f.performsPerAgreedPeriod⟩

theorem art23_contract_period_payment_iff (f : ContractPeriodPaymentFacts) :
    art23ContractPeriodPayment.expected f = .established ↔
      (f.contractAgreesPaymentPeriod = .established ∧
        f.performsPerAgreedPeriod = .established) := by
  unfold art23ContractPeriodPayment
  simp only [FactStatus.and_eq_established_iff]

theorem art23_contract_period_payment_negated_iff (f : ContractPeriodPaymentFacts) :
    art23ContractPeriodPayment.expected f = .negated ↔
      (f.contractAgreesPaymentPeriod = .negated ∨
        f.performsPerAgreedPeriod = .negated) := by
  unfold art23ContractPeriodPayment
  simp only [FactStatus.and_eq_negated_iff]

theorem art23_contract_period_payment_edges :
    art23ContractPeriodPayment.expected ⟨.established, .established⟩ = .established ∧
    art23ContractPeriodPayment.expected ⟨.negated, .established⟩ = .negated ∧
    art23ContractPeriodPayment.expected ⟨.established, .negated⟩ = .negated ∧
    art23ContractPeriodPayment.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure FailureToPerformLiabilityFacts where
  /-- 保险人未及时履行前款规定义务。 -/
  failsTimelyPerformanceOfParagraph1 : FactStatus
  /-- 被保险人或者受益人因此受到损失。 -/
  causesLossToInsuredOrBeneficiary : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art23FailureToPerformLiability :
    LegalModel (FailureToPerformLiabilityFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "保险人未及时履行前款规定义务 ∧ 被保险人或者受益人因此受到损失的，除支付保险金外应当赔偿损失，第23条第2款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第23条第2款两要件：未及时履行前款义务与因此所致损失的认定由外部事实或有权解释核定；支付保险金为本款前提之义务。"
     externalFacts := ["保险人是否未及时履行前款规定义务，被保险人或者受益人是否因此受到损失。"] },
   fun f =>
     f.failsTimelyPerformanceOfParagraph1.and
       f.causesLossToInsuredOrBeneficiary⟩

theorem art23_failure_to_perform_liability_iff (f : FailureToPerformLiabilityFacts) :
    art23FailureToPerformLiability.expected f = .established ↔
      (f.failsTimelyPerformanceOfParagraph1 = .established ∧
        f.causesLossToInsuredOrBeneficiary = .established) := by
  unfold art23FailureToPerformLiability
  simp only [FactStatus.and_eq_established_iff]

theorem art23_failure_to_perform_liability_negated_iff (f : FailureToPerformLiabilityFacts) :
    art23FailureToPerformLiability.expected f = .negated ↔
      (f.failsTimelyPerformanceOfParagraph1 = .negated ∨
        f.causesLossToInsuredOrBeneficiary = .negated) := by
  unfold art23FailureToPerformLiability
  simp only [FactStatus.and_eq_negated_iff]

theorem art23_failure_to_perform_liability_edges :
    art23FailureToPerformLiability.expected ⟨.established, .established⟩ = .established ∧
    art23FailureToPerformLiability.expected ⟨.negated, .established⟩ = .negated ∧
    art23FailureToPerformLiability.expected ⟨.established, .negated⟩ = .negated ∧
    art23FailureToPerformLiability.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure NoIllegalInterferenceFacts where
  /-- 任何单位和个人非法干预保险人履行赔偿或者给付保险金的义务。 -/
  illegalInterferenceExists : FactStatus
  /-- 限制被保险人或者受益人取得保险金的权利。 -/
  restrictsBenefitRightExists : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art23NoIllegalInterference :
    LegalModel (NoIllegalInterferenceFacts → FactStatus) :=
  ⟨{ source := paragraph3Text, methods := [.literal]
     conclusion := "不存在非法干预保险人履行赔付义务 ∧ 不存在限制被保险人或者受益人取得保险金权利的，第23条第3款要求成立；否则不成立。"
     scopeNote := "只核第23条第3款禁止性规则：非法干预与限制权利的存在认定由外部事实或有权解释核定。"
     externalFacts := ["是否存在任何单位和个人非法干预保险人履行赔付义务，是否存在限制取得保险金权利。"] },
   fun f =>
     f.illegalInterferenceExists.not.and f.restrictsBenefitRightExists.not⟩

theorem art23_no_illegal_interference_iff (f : NoIllegalInterferenceFacts) :
    art23NoIllegalInterference.expected f = .established ↔
      (f.illegalInterferenceExists = .negated ∧
        f.restrictsBenefitRightExists = .negated) := by
  unfold art23NoIllegalInterference
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art23_no_illegal_interference_negated_iff (f : NoIllegalInterferenceFacts) :
    art23NoIllegalInterference.expected f = .negated ↔
      (f.illegalInterferenceExists = .established ∨
        f.restrictsBenefitRightExists = .established) := by
  unfold art23NoIllegalInterference
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art23_no_illegal_interference_edges :
    art23NoIllegalInterference.expected ⟨.negated, .negated⟩ = .established ∧
    art23NoIllegalInterference.expected ⟨.established, .negated⟩ = .negated ∧
    art23NoIllegalInterference.expected ⟨.negated, .established⟩ = .negated ∧
    art23NoIllegalInterference.expected ⟨.established, .established⟩ = .negated ∧
    art23NoIllegalInterference.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art23PromptAssessment.reading.source.provision.article.base,
        art23PromptAssessment.reading.source.provision.paragraph),
     (art23ComplexCaseDeadline.reading.source.provision.article.base,
        art23ComplexCaseDeadline.reading.source.provision.paragraph),
     (art23AssessmentNotice.reading.source.provision.article.base,
        art23AssessmentNotice.reading.source.provision.paragraph),
     (art23PaymentWithinTenDays.reading.source.provision.article.base,
        art23PaymentWithinTenDays.reading.source.provision.paragraph),
     (art23ContractPeriodPayment.reading.source.provision.article.base,
        art23ContractPeriodPayment.reading.source.provision.paragraph),
     (art23FailureToPerformLiability.reading.source.provision.article.base,
        art23FailureToPerformLiability.reading.source.provision.paragraph),
     (art23NoIllegalInterference.reading.source.provision.article.base,
        art23NoIllegalInterference.reading.source.provision.paragraph)] =
      [(23, "1"), (23, "1"), (23, "1"), (23, "1"), (23, "1"), (23, "2"), (23, "3")] := rfl

end CnLaw.Semantics.CivilCommercial.Insurance.ClaimAssessmentAndPayment
