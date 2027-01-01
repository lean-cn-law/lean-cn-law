import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国企业破产法》第七十五条：重整期间担保权暂停行使与借款担保

现行《中华人民共和国企业破产法》（`cn_03_020`，2006-08-27 通过，2007-06-01 施行）第七十五条：

在重整期间，对债务人的特定财产享有的担保权暂停行使。但是，担保物有损坏或者价值明显减少的可能，足以危害担保权人权利的，担保权人可以向人民法院请求恢复行使担保权。

在重整期间，债务人或者管理人为继续营业而借款的，可以为该借款设定担保。

本模块分三部分核验第75条：
- 第75条第1款前句：重整期间 ∧ 对债务人特定财产的担保权暂停行使。
- 第75条第1款但书：重整期间 ∧ 担保物有损坏或价值明显减少可能足以危害权利 ∧ 担保权人向法院请求恢复行使担保权。
- 第75条第2款：重整期间 ∧ 债务人或管理人为继续营业借款 ∧ 可以为该借款设定担保。
-/

namespace CnLaw.Semantics.Bankruptcy.SecuredRightsInReorganization

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_03_020", "2007-06-01", 75, "1"⟩
  quotation := "在重整期间，对债务人的特定财产享有的担保权暂停行使。但是，担保物有损坏或者价值明显减少的可能，足以危害担保权人权利的，担保权人可以向人民法院请求恢复行使担保权。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_03_020", "2007-06-01", 75, "2"⟩
  quotation := "在重整期间，债务人或者管理人为继续营业而借款的，可以为该借款设定担保。"

@[legal_model] structure SuspensionFacts where
  /-- 在重整期间。 -/
  inReorganizationPeriod : FactStatus
  /-- 对债务人的特定财产享有的担保权暂停行使。 -/
  securityRightSuspended : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art75Suspension :
    LegalModel (SuspensionFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "重整期间 ∧ 对债务人特定财产担保权暂停行使的，第75条第1款前句要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第75条第1款前句两要件：重整期间与担保权暂停行使的认定由外部事实或有权解释核定。"
     externalFacts := ["是否在重整期间，是否对债务人特定财产享有的担保权暂停行使。"] },
   fun f => f.inReorganizationPeriod.and f.securityRightSuspended⟩

theorem art75_suspension_iff (f : SuspensionFacts) :
    art75Suspension.expected f = .established ↔
      (f.inReorganizationPeriod = .established ∧ f.securityRightSuspended = .established) := by
  unfold art75Suspension
  simp only [FactStatus.and_eq_established_iff]

theorem art75_suspension_negated_iff (f : SuspensionFacts) :
    art75Suspension.expected f = .negated ↔
      (f.inReorganizationPeriod = .negated ∨ f.securityRightSuspended = .negated) := by
  unfold art75Suspension
  simp only [FactStatus.and_eq_negated_iff]

theorem art75_suspension_edges :
    art75Suspension.expected ⟨.established, .established⟩ = .established ∧
    art75Suspension.expected ⟨.negated, .established⟩ = .negated ∧
    art75Suspension.expected ⟨.established, .negated⟩ = .negated ∧
    art75Suspension.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure RestorationRequestFacts where
  /-- 在重整期间。 -/
  inReorganizationPeriod : FactStatus
  /-- 担保物有损坏或者价值明显减少的可能，足以危害担保权人权利。 -/
  riskOfDamageOrSignificantValueDecrease : FactStatus
  /-- 担保权人可以向人民法院请求恢复行使担保权。 -/
  requestsCourtForRestoration : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art75RestorationRequest :
    LegalModel (RestorationRequestFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "重整期间 ∧ 担保物有损坏或价值明显减少可能足以危害权利 ∧ 担保权人向法院请求恢复行使担保权的，第75条第1款但书要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第75条第1款但书三要件：担保物风险与恢复行使请求的认定由外部事实或有权解释核定。"
     externalFacts := ["是否在重整期间，是否担保物有损坏或者价值明显减少的可能足以危害担保权人权利，是否向法院请求恢复行使担保权。"] },
   fun f =>
     (f.inReorganizationPeriod.and
        f.riskOfDamageOrSignificantValueDecrease).and
        f.requestsCourtForRestoration⟩

theorem art75_restoration_request_iff (f : RestorationRequestFacts) :
    art75RestorationRequest.expected f = .established ↔
      (f.inReorganizationPeriod = .established ∧
        f.riskOfDamageOrSignificantValueDecrease = .established ∧
        f.requestsCourtForRestoration = .established) := by
  unfold art75RestorationRequest
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art75_restoration_request_negated_iff (f : RestorationRequestFacts) :
    art75RestorationRequest.expected f = .negated ↔
      (f.inReorganizationPeriod = .negated ∨
        f.riskOfDamageOrSignificantValueDecrease = .negated ∨
        f.requestsCourtForRestoration = .negated) := by
  unfold art75RestorationRequest
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art75_restoration_request_edges :
    art75RestorationRequest.expected ⟨.established, .established, .established⟩ = .established ∧
    art75RestorationRequest.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art75RestorationRequest.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art75RestorationRequest.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art75RestorationRequest.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure BorrowingSecurityFacts where
  /-- 在重整期间。 -/
  inReorganizationPeriod : FactStatus
  /-- 债务人或者管理人为继续营业而借款。 -/
  debtorOrAdministratorBorrowsForContinuedOperation : FactStatus
  /-- 可以为该借款设定担保。 -/
  maySetSecurityForLoan : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art75BorrowingSecurity :
    LegalModel (BorrowingSecurityFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "重整期间 ∧ 债务人或管理人为继续营业借款 ∧ 可以为该借款设定担保的，第75条第2款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第75条第2款三要件：继续营业借款与为该借款设定担保的认定由外部事实或有权解释核定；“可以”作为裁量措施入参。"
     externalFacts := ["是否在重整期间，是否债务人或者管理人为继续营业而借款，是否可以为该借款设定担保。"] },
   fun f =>
     (f.inReorganizationPeriod.and
        f.debtorOrAdministratorBorrowsForContinuedOperation).and
        f.maySetSecurityForLoan⟩

theorem art75_borrowing_security_iff (f : BorrowingSecurityFacts) :
    art75BorrowingSecurity.expected f = .established ↔
      (f.inReorganizationPeriod = .established ∧
        f.debtorOrAdministratorBorrowsForContinuedOperation = .established ∧
        f.maySetSecurityForLoan = .established) := by
  unfold art75BorrowingSecurity
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art75_borrowing_security_negated_iff (f : BorrowingSecurityFacts) :
    art75BorrowingSecurity.expected f = .negated ↔
      (f.inReorganizationPeriod = .negated ∨
        f.debtorOrAdministratorBorrowsForContinuedOperation = .negated ∨
        f.maySetSecurityForLoan = .negated) := by
  unfold art75BorrowingSecurity
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art75_borrowing_security_edges :
    art75BorrowingSecurity.expected ⟨.established, .established, .established⟩ = .established ∧
    art75BorrowingSecurity.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art75BorrowingSecurity.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art75BorrowingSecurity.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art75BorrowingSecurity.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art75Suspension.reading.source.provision.article.base,
        art75Suspension.reading.source.provision.paragraph),
     (art75RestorationRequest.reading.source.provision.article.base,
        art75RestorationRequest.reading.source.provision.paragraph),
     (art75BorrowingSecurity.reading.source.provision.article.base,
        art75BorrowingSecurity.reading.source.provision.paragraph)] =
      [(75, "1"), (75, "1"), (75, "2")] := rfl

end CnLaw.Semantics.Bankruptcy.SecuredRightsInReorganization
