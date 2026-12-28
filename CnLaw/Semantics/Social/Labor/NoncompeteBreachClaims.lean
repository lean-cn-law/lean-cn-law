import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 解释（二）法释〔2025〕12号，2025-07-31公布，2025-09-01施行；
解释（一）法释〔2020〕26号，2020-12-29公布（网页2020-12-30发布），2021-01-01施行。具体时间适用另行判断。 -/
namespace CnLaw.Semantics.Labor.NoncompeteBreachClaims
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  interp2Applicable : FactStatus
  interp1Applicable : FactStatus
  excess : FactStatus
  workerRequestsInvalidity : FactStatus
  effectivePart : FactStatus
  breachEffectivePart : FactStatus
  employerRequestsReturnAndPenalty : FactStatus
  agreedReturnAndPenalty : FactStatus
  compensationPaid : FactStatus
  breach : FactStatus
  penaltyPaid : FactStatus
  employerRequestsContinuation : FactStatus

@[legal_model] def invalidityRule : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "labor_dispute_interp2", "2025-07-31", .ordinary 13, "2"⟩
                 quotation := "竞业限制条款约定的竞业限制范围、地域、期限等内容与劳动者知悉、接触的商业秘密和与知识产权相关的保密事项不相适应，劳动者请求确认竞业限制条款超过合理比例部分无效的，人民法院依法予以支持。" }
     methods := [.literal]
     conclusion := "支持确认所审超过合理比例部分无效的请求。"
     scopeNote := "超比例及请求须查明；不推定其他部分有效。"
     externalFacts := ["所审部分是否超过合理比例，劳动者是否请求。"] },
   fun f => f.interp2Applicable.and (f.excess.and f.workerRequestsInvalidity)⟩

@[legal_model] def returnRule : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "labor_dispute_interp2", "2025-07-31", .ordinary 15, "1"⟩
                 quotation := "劳动者违反有效的竞业限制约定，用人单位请求劳动者按照约定返还已经支付的经济补偿并支付违约金的，人民法院依法予以支持。" }
     methods := [.literal]
     conclusion := "依法支持按约返还已付经济补偿并支付违约金的联合请求。"
     scopeNote := "按约及行为违反有效部分均须查明；不计算数额，不断言单独请求的结果。"
     externalFacts := ["有效部分、违反有效部分、请求、按约条件及补偿已支付。"] },
   fun f => f.interp2Applicable.and (f.effectivePart.and (f.breachEffectivePart.and
     (f.employerRequestsReturnAndPenalty.and (f.agreedReturnAndPenalty.and f.compensationPaid))))⟩

@[legal_model] def continuationRule : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "labor_dispute_interp1", "2020-12-29", .ordinary 40, "1"⟩
                 quotation := "劳动者违反竞业限制约定，向用人单位支付违约金后，用人单位要求劳动者按照约定继续履行竞业限制义务的，人民法院应予支持。" }
     methods := [.literal]
     conclusion := "第四十条所列违约、支付违约金和依约继续履行请求及其适用性的局部判断。"
     scopeNote := "仅判断所列因素，不判断请求时是否仍有可履行义务，不能据此认定完整请求应获支持；不从返还请求推定支付违约金。"
     externalFacts := ["违反约定、已付违约金、用人单位请求依约继续履行。"] },
   fun f => f.interp1Applicable.and (f.breach.and (f.penaltyPaid.and f.employerRequestsContinuation))⟩

@[legal_model] def combined : LegalModel (Facts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := returnRule.reading.source
     methods := [.literal]
     conclusion := "依次输出部分无效请求、返还与违约金联合请求的规则结果，以及继续履行请求所列因素的局部结果。"
     scopeNote := "各结果分别按其法源及前提判断；第三项不判断请求时是否仍有可履行义务或完整请求能否获支持；事实认定、时间适用及其他救济留待核查。"
     supporting := [
       { source := invalidityRule.reading.source, role := .relatedProvision, scopeNote := "解释（二）第十三条第二款。" },
       { source := continuationRule.reading.source, role := .relatedProvision, scopeNote := "解释（一）第四十条。" }]
     externalFacts := ["分别核定所审部分的比例、有效性、违约及各请求和支付事实。"] },
   fun f => (invalidityRule.expected f, returnRule.expected f, continuationRule.expected f)⟩

theorem combined_established (f : Facts) :
    ((combined.expected f).1 = .established ↔ f.interp2Applicable = .established ∧ f.excess = .established ∧ f.workerRequestsInvalidity = .established) ∧
    ((combined.expected f).2.1 = .established ↔ f.interp2Applicable = .established ∧ f.effectivePart = .established ∧
      f.breachEffectivePart = .established ∧ f.employerRequestsReturnAndPenalty = .established ∧
      f.agreedReturnAndPenalty = .established ∧ f.compensationPaid = .established) ∧
    ((combined.expected f).2.2 = .established ↔ f.interp1Applicable = .established ∧ f.breach = .established ∧
      f.penaltyPaid = .established ∧ f.employerRequestsContinuation = .established) := by
  simp only [combined, invalidityRule, returnRule, continuationRule,
    FactStatus.and_eq_established_iff, iff_self, true_and]

theorem combined_negated (f : Facts) :
    ((combined.expected f).1 = .negated ↔ f.interp2Applicable = .negated ∨ f.excess = .negated ∨ f.workerRequestsInvalidity = .negated) ∧
    ((combined.expected f).2.1 = .negated ↔ f.interp2Applicable = .negated ∨ f.effectivePart = .negated ∨
      f.breachEffectivePart = .negated ∨ f.employerRequestsReturnAndPenalty = .negated ∨
      f.agreedReturnAndPenalty = .negated ∨ f.compensationPaid = .negated) ∧
    ((combined.expected f).2.2 = .negated ↔ f.interp1Applicable = .negated ∨ f.breach = .negated ∨
      f.penaltyPaid = .negated ∨ f.employerRequestsContinuation = .negated) := by
  simp only [combined, invalidityRule, returnRule, continuationRule,
    FactStatus.and_eq_negated_iff, iff_self, true_and]

theorem combined_pending (f : Facts) :
    ((combined.expected f).1 = .undetermined ↔ (combined.expected f).1 ≠ .established ∧ (combined.expected f).1 ≠ .negated) ∧
    ((combined.expected f).2.1 = .undetermined ↔ (combined.expected f).2.1 ≠ .established ∧ (combined.expected f).2.1 ≠ .negated) ∧
    ((combined.expected f).2.2 = .undetermined ↔ (combined.expected f).2.2 ≠ .established ∧ (combined.expected f).2.2 ≠ .negated) := by
  have h (x : FactStatus) : x = .undetermined ↔ x ≠ .established ∧ x ≠ .negated := by cases x <;> decide
  exact ⟨h _, h _, h _⟩

/-- 局部结果不读取请求时剩余义务状态，不能据此判定完整请求。 -/
theorem continuation_factors_do_not_determine_remaining_obligation :
    ∃ f : Facts, continuationRule.expected f = .established ∧
      ∀ remaining : Bool, (continuationRule.expected f, remaining) = (.established, remaining) := by
  refine ⟨⟨.established, .established, .established, .established, .established,
    .established, .established, .established, .established, .established,
    .established, .established⟩, ?_, ?_⟩ <;> simp [continuationRule, FactStatus.and]

theorem pending_effective_part :
    combined.expected ⟨.established, .established, .established, .established, .undetermined, .established, .established,
      .established, .established, .established, .undetermined, .established⟩ =
      (.established, .undetermined, .undetermined) := by decide


theorem pending_applicability :
    combined.expected ⟨.undetermined, .undetermined, .established, .established,
      .established, .established, .established, .established, .established,
      .established, .established, .established⟩ =
      (.undetermined, .undetermined, .undetermined) := by decide

theorem different_parts :
    combined.expected ⟨.established, .established, .established, .established, .established, .established, .established,
      .established, .established, .established, .negated, .established⟩ =
      (.established, .established, .negated) := by decide

theorem no_breach_of_effective_part :
    returnRule.expected ⟨.established, .established, .established, .established, .established, .negated, .established,
      .established, .established, .established, .established, .established⟩ = .negated := by decide

theorem sources_exact :
    invalidityRule.reading.source.provision = ⟨.registered "labor_dispute_interp2", "2025-07-31", .ordinary 13, "2"⟩ ∧
    returnRule.reading.source.provision = ⟨.registered "labor_dispute_interp2", "2025-07-31", .ordinary 15, "1"⟩ ∧
    continuationRule.reading.source.provision = ⟨.registered "labor_dispute_interp1", "2020-12-29", .ordinary 40, "1"⟩ := by decide

theorem source_mismatches :
    invalidityRule.reading.source.provision.paragraph ≠ "1" ∧
    invalidityRule.reading.source.provision.article ≠ .ordinary 14 ∧
    invalidityRule.reading.source.provision.edition ≠ "2025-09-01" ∧
    invalidityRule.reading.source.provision.law ≠ .registered "labor_dispute_interp1" ∧
    returnRule.reading.source.provision.article ≠ .ordinary 14 ∧
    returnRule.reading.source.provision.article ≠ .ordinary 16 ∧
    returnRule.reading.source.provision.paragraph ≠ "2" ∧
    returnRule.reading.source.provision.edition ≠ "2025-09-01" ∧
    returnRule.reading.source.provision.law ≠ .registered "labor_dispute_interp1" ∧
    continuationRule.reading.source.provision.article ≠ .ordinary 39 ∧
    continuationRule.reading.source.provision.article ≠ .ordinary 41 ∧
    continuationRule.reading.source.provision.paragraph ≠ "2" ∧
    continuationRule.reading.source.provision.edition ≠ "2021-01-01" ∧
    continuationRule.reading.source.provision.law ≠ .registered "labor_dispute_interp2" := by decide


theorem quotations_exact :
    invalidityRule.reading.source.quotation = "竞业限制条款约定的竞业限制范围、地域、期限等内容与劳动者知悉、接触的商业秘密和与知识产权相关的保密事项不相适应，劳动者请求确认竞业限制条款超过合理比例部分无效的，人民法院依法予以支持。" ∧
    returnRule.reading.source.quotation = "劳动者违反有效的竞业限制约定，用人单位请求劳动者按照约定返还已经支付的经济补偿并支付违约金的，人民法院依法予以支持。" ∧
    continuationRule.reading.source.quotation = "劳动者违反竞业限制约定，向用人单位支付违约金后，用人单位要求劳动者按照约定继续履行竞业限制义务的，人民法院应予支持。" := by exact ⟨rfl, rfl, rfl⟩

theorem adjacent_source_rejected :
    invalidityRule.reading.source.provision.article ≠ .ordinary 12 := by decide

end CnLaw.Semantics.Labor.NoncompeteBreachClaims
