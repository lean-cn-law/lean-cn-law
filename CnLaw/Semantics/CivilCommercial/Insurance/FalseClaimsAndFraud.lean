import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国保险法》第二十七条：虚假报案、故意制造事故与伪造证据

现行《中华人民共和国保险法》（`cn_03_010`，2015-04-24 修正并施行）第二十七条：

未发生保险事故，被保险人或者受益人谎称发生了保险事故，向保险人提出赔偿或者给付保险金请求的，保险人有权解除合同，并不退还保险费。

投保人、被保险人故意制造保险事故的，保险人有权解除合同，不承担赔偿或者给付保险金的责任；除本法第四十三条规定外，不退还保险费。

保险事故发生后，投保人、被保险人或者受益人以伪造、变造的有关证明、资料或者其他证据，编造虚假的事故原因或者夸大损失程度的，保险人对其虚报的部分不承担赔偿或者给付保险金的责任。

投保人、被保险人或者受益人有前三款规定行为之一，致使保险人支付保险金或者支出费用的，应当退回或者赔偿。

本模块分款及分句核验第27条：
- 第1款：未发生保险事故 ∧ 谎称发生 ∧ 提出赔付请求 → 保险人有权解除合同并不退还保险费。
- 第2款：故意制造保险事故 → 保险人有权解除合同且不承担赔付责任；除第43条规定外不退还保险费单独建模。
- 第3款：保险事故发生后 ∧ 使用伪造变造证据 ∧ 编造原因或夸大损失 → 保险人对虚报部分不承担赔付责任。
- 第4款：有前三款行为之一 ∧ 致使保险人支付保险金或者支出费用 → 应当退回或者赔偿。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CivilCommercial.Insurance.FalseClaimsAndFraud

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 27, "1"⟩
  quotation := "未发生保险事故，被保险人或者受益人谎称发生了保险事故，向保险人提出赔偿或者给付保险金请求的，保险人有权解除合同，并不退还保险费。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 27, "2"⟩
  quotation := "投保人、被保险人故意制造保险事故的，保险人有权解除合同，不承担赔偿或者给付保险金的责任；除本法第四十三条规定外，不退还保险费。"

@[legal_source] def paragraph3Text : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 27, "3"⟩
  quotation := "保险事故发生后，投保人、被保险人或者受益人以伪造、变造的有关证明、资料或者其他证据，编造虚假的事故原因或者夸大损失程度的，保险人对其虚报的部分不承担赔偿或者给付保险金的责任。"

@[legal_source] def paragraph4Text : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 27, "4"⟩
  quotation := "投保人、被保险人或者受益人有前三款规定行为之一，致使保险人支付保险金或者支出费用的，应当退回或者赔偿。"

@[legal_model] structure FalseAccidentClaimFacts where
  /-- 未发生保险事故。 -/
  noInsuranceAccidentOccurred : FactStatus
  /-- 被保险人或者受益人谎称发生了保险事故。 -/
  falselyClaimsAccidentOccurred : FactStatus
  /-- 向保险人提出赔偿或者给付保险金请求。 -/
  requestsIndemnityOrBenefit : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art27FalseAccidentClaim :
    LegalModel (FalseAccidentClaimFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "未发生保险事故 ∧ 谎称发生 ∧ 提出赔偿或者给付保险金请求的，保险人有权解除合同并不退还保险费，第27条第1款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第27条第1款三要件：未发生事故、谎称与请求的认定由外部事实或有权解释核定。"
     externalFacts := ["是否未发生保险事故，被保险人或者受益人是否谎称发生保险事故，是否提出赔偿或者给付保险金请求。"] },
   fun f =>
     (f.noInsuranceAccidentOccurred.and f.falselyClaimsAccidentOccurred).and
       f.requestsIndemnityOrBenefit⟩

theorem art27_false_accident_claim_iff (f : FalseAccidentClaimFacts) :
    art27FalseAccidentClaim.expected f = .established ↔
      (f.noInsuranceAccidentOccurred = .established ∧
        f.falselyClaimsAccidentOccurred = .established ∧
        f.requestsIndemnityOrBenefit = .established) := by
  unfold art27FalseAccidentClaim
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art27_false_accident_claim_negated_iff (f : FalseAccidentClaimFacts) :
    art27FalseAccidentClaim.expected f = .negated ↔
      (f.noInsuranceAccidentOccurred = .negated ∨
        f.falselyClaimsAccidentOccurred = .negated ∨
        f.requestsIndemnityOrBenefit = .negated) := by
  unfold art27FalseAccidentClaim
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art27_false_accident_claim_edges :
    art27FalseAccidentClaim.expected ⟨.established, .established, .established⟩ = .established ∧
    art27FalseAccidentClaim.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art27FalseAccidentClaim.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art27FalseAccidentClaim.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art27FalseAccidentClaim.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure IntentionalAccidentFacts where
  /-- 投保人、被保险人故意制造保险事故。 -/
  intentionallyCreatesAccident : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art27IntentionalAccident :
    LegalModel (IntentionalAccidentFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "投保人、被保险人故意制造保险事故的，保险人有权解除合同且不承担赔偿或者给付保险金的责任，第27条第2款主句要求成立；否则不成立。"
     scopeNote := "只核第27条第2款主句：故意制造保险事故的认定由外部事实或有权解释核定。"
     externalFacts := ["投保人、被保险人是否故意制造保险事故。"] },
   fun f => f.intentionallyCreatesAccident⟩

theorem art27_intentional_accident_iff (f : IntentionalAccidentFacts) :
    art27IntentionalAccident.expected f = .established ↔
      f.intentionallyCreatesAccident = .established := by
  unfold art27IntentionalAccident
  rfl

theorem art27_intentional_accident_negated_iff (f : IntentionalAccidentFacts) :
    art27IntentionalAccident.expected f = .negated ↔
      f.intentionallyCreatesAccident = .negated := by
  unfold art27IntentionalAccident
  rfl

theorem art27_intentional_accident_edges :
    art27IntentionalAccident.expected ⟨.established⟩ = .established ∧
    art27IntentionalAccident.expected ⟨.negated⟩ = .negated ∧
    art27IntentionalAccident.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure IntentionalAccidentRefundFacts where
  /-- 投保人、被保险人故意制造保险事故。 -/
  intentionallyCreatesAccident : FactStatus
  /-- 属于本法第四十三条规定情形。 -/
  fallsUnderArt43 : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art27IntentionalAccidentNoRefund :
    LegalModel (IntentionalAccidentRefundFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "故意制造保险事故 ∧ 非本法第四十三条规定情形的，不退还保险费，第27条第2款但书要求成立；否则不成立。"
     scopeNote := "只核第27条第2款但书：故意制造事故与是否属于第43条规定情形的认定由外部事实或有权解释核定；第43条具体内容不在本模型。"
     externalFacts := ["投保人、被保险人是否故意制造保险事故，是否属于本法第四十三条规定情形。"] },
   fun f =>
     f.intentionallyCreatesAccident.and f.fallsUnderArt43.not⟩

theorem art27_intentional_accident_no_refund_iff (f : IntentionalAccidentRefundFacts) :
    art27IntentionalAccidentNoRefund.expected f = .established ↔
      (f.intentionallyCreatesAccident = .established ∧
        f.fallsUnderArt43 = .negated) := by
  unfold art27IntentionalAccidentNoRefund
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art27_intentional_accident_no_refund_negated_iff (f : IntentionalAccidentRefundFacts) :
    art27IntentionalAccidentNoRefund.expected f = .negated ↔
      (f.intentionallyCreatesAccident = .negated ∨
        f.fallsUnderArt43 = .established) := by
  unfold art27IntentionalAccidentNoRefund
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art27_intentional_accident_no_refund_edges :
    art27IntentionalAccidentNoRefund.expected ⟨.established, .negated⟩ = .established ∧
    art27IntentionalAccidentNoRefund.expected ⟨.established, .established⟩ = .negated ∧
    art27IntentionalAccidentNoRefund.expected ⟨.negated, .negated⟩ = .negated ∧
    art27IntentionalAccidentNoRefund.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure FraudulentEvidenceFacts where
  /-- 保险事故发生后。 -/
  accidentOccurred : FactStatus
  /-- 以伪造、变造的有关证明、资料或者其他证据。 -/
  usesForgedOrAlteredEvidence : FactStatus
  /-- 编造虚假的事故原因或者夸大损失程度。 -/
  fabricatesCauseOrExaggeratesLoss : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art27FraudulentEvidence :
    LegalModel (FraudulentEvidenceFacts → FactStatus) :=
  ⟨{ source := paragraph3Text, methods := [.literal]
     conclusion := "保险事故发生后 ∧ 使用伪造变造证据 ∧ 编造虚假原因或者夸大损失的，保险人对虚报部分不承担赔偿或者给付保险金责任，第27条第3款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第27条第3款三要件：事故发生后、伪造变造证据及编造夸大行为的认定由外部事实或有权解释核定。"
     externalFacts := ["是否发生保险事故，是否使用伪造、变造的有关证明、资料或者其他证据，是否编造虚假事故原因或者夸大损失程度。"] },
   fun f =>
     (f.accidentOccurred.and f.usesForgedOrAlteredEvidence).and
       f.fabricatesCauseOrExaggeratesLoss⟩

theorem art27_fraudulent_evidence_iff (f : FraudulentEvidenceFacts) :
    art27FraudulentEvidence.expected f = .established ↔
      (f.accidentOccurred = .established ∧
        f.usesForgedOrAlteredEvidence = .established ∧
        f.fabricatesCauseOrExaggeratesLoss = .established) := by
  unfold art27FraudulentEvidence
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art27_fraudulent_evidence_negated_iff (f : FraudulentEvidenceFacts) :
    art27FraudulentEvidence.expected f = .negated ↔
      (f.accidentOccurred = .negated ∨
        f.usesForgedOrAlteredEvidence = .negated ∨
        f.fabricatesCauseOrExaggeratesLoss = .negated) := by
  unfold art27FraudulentEvidence
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art27_fraudulent_evidence_edges :
    art27FraudulentEvidence.expected ⟨.established, .established, .established⟩ = .established ∧
    art27FraudulentEvidence.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art27FraudulentEvidence.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art27FraudulentEvidence.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art27FraudulentEvidence.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure ReturnOrCompensateFacts where
  /-- 有前三款规定行为之一。 -/
  commitsAnyPrecedingParagraphAct : FactStatus
  /-- 致使保险人支付保险金或者支出费用。 -/
  causesInsurerPaymentOrExpense : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art27ReturnOrCompensate :
    LegalModel (ReturnOrCompensateFacts → FactStatus) :=
  ⟨{ source := paragraph4Text, methods := [.literal]
     conclusion := "有前三款规定行为之一 ∧ 致使保险人支付保险金或者支出费用的，应当退回或者赔偿，第27条第4款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第27条第4款两要件：前三款行为之一及致使保险人支付或支出费用的认定由外部事实或有权解释核定。"
     externalFacts := ["行为人是否有前三款规定行为之一，是否致使保险人支付保险金或者支出费用。"] },
   fun f =>
     f.commitsAnyPrecedingParagraphAct.and f.causesInsurerPaymentOrExpense⟩

theorem art27_return_or_compensate_iff (f : ReturnOrCompensateFacts) :
    art27ReturnOrCompensate.expected f = .established ↔
      (f.commitsAnyPrecedingParagraphAct = .established ∧
        f.causesInsurerPaymentOrExpense = .established) := by
  unfold art27ReturnOrCompensate
  simp only [FactStatus.and_eq_established_iff]

theorem art27_return_or_compensate_negated_iff (f : ReturnOrCompensateFacts) :
    art27ReturnOrCompensate.expected f = .negated ↔
      (f.commitsAnyPrecedingParagraphAct = .negated ∨
        f.causesInsurerPaymentOrExpense = .negated) := by
  unfold art27ReturnOrCompensate
  simp only [FactStatus.and_eq_negated_iff]

theorem art27_return_or_compensate_edges :
    art27ReturnOrCompensate.expected ⟨.established, .established⟩ = .established ∧
    art27ReturnOrCompensate.expected ⟨.negated, .established⟩ = .negated ∧
    art27ReturnOrCompensate.expected ⟨.established, .negated⟩ = .negated ∧
    art27ReturnOrCompensate.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art27FalseAccidentClaim.reading.source.provision.article.base,
        art27FalseAccidentClaim.reading.source.provision.paragraph),
     (art27IntentionalAccident.reading.source.provision.article.base,
        art27IntentionalAccident.reading.source.provision.paragraph),
     (art27IntentionalAccidentNoRefund.reading.source.provision.article.base,
        art27IntentionalAccidentNoRefund.reading.source.provision.paragraph),
     (art27FraudulentEvidence.reading.source.provision.article.base,
        art27FraudulentEvidence.reading.source.provision.paragraph),
     (art27ReturnOrCompensate.reading.source.provision.article.base,
        art27ReturnOrCompensate.reading.source.provision.paragraph)] =
      [(27, "1"), (27, "2"), (27, "2"), (27, "3"), (27, "4")] := rfl

end CnLaw.Semantics.CivilCommercial.Insurance.FalseClaimsAndFraud
