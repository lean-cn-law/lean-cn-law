import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 法释〔2015〕21号，2020年修正，2021-01-01施行，第十、十一条。 -/
namespace CnLaw.Semantics.Insurance.BeneficiaryChange
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  actorInsured : FactStatus
  actorPolicyholder : FactStatus
  sent : FactStatus
  consent : FactStatus
  claimEffective : FactStatus
  notified : FactStatus
  defenseClaim : FactStatus
  afterAccident : FactStatus
  paymentClaim : FactStatus

@[legal_model] def effective : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "insurance_interpretation_iii" "最高人民法院关于适用《中华人民共和国保险法》若干问题的解释（三）", "2021-01-01", .ordinary 10, "1"⟩
                 quotation := "投保人或者被保险人变更受益人，当事人主张变更行为自变更意思表示发出时生效的，人民法院应予支持。" }
     methods := [.literal]
     conclusion := "支持自意思表示发出时生效的主张。"
     scopeNote := "本模型结合第十条第三款，投保人身份成立时须经同意；其他效力事由另核。"
     supporting := [{ source := ⟨⟨.pending "insurance_interpretation_iii" "最高人民法院关于适用《中华人民共和国保险法》若干问题的解释（三）", "2021-01-01", .ordinary 10, "3"⟩, "投保人变更受益人未经被保险人同意，人民法院应认定变更行为无效。"⟩
                      role := .relatedProvision, scopeNote := "投保人未经同意的限制。" }]
     externalFacts := ["主体、发出、同意、当事人主张。"] },
   fun f => (f.actorInsured.or f.actorPolicyholder).and
     ((f.actorPolicyholder.not.or f.consent).and (f.sent.and f.claimEffective))⟩

@[legal_model] def defense : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "insurance_interpretation_iii" "最高人民法院关于适用《中华人民共和国保险法》若干问题的解释（三）", "2021-01-01", .ordinary 10, "2"⟩
                 quotation := "投保人或者被保险人变更受益人未通知保险人，保险人主张变更对其不发生效力的，人民法院应予支持。" }
     methods := [.literal]
     conclusion := "支持保险人提出的不对其发生效力的主张。"
     scopeNote := "未通知不意味着对所有人无效。"
     externalFacts := ["主体、变更、通知及保险人主张。"] },
   fun f => (f.actorInsured.or f.actorPolicyholder).and
     (f.sent.and (f.notified.not.and f.defenseClaim))⟩

@[legal_model] def invalid : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "insurance_interpretation_iii" "最高人民法院关于适用《中华人民共和国保险法》若干问题的解释（三）", "2021-01-01", .ordinary 10, "3"⟩
                 quotation := "投保人变更受益人未经被保险人同意，人民法院应认定变更行为无效。" }
     methods := [.literal]
     conclusion := "投保人未经被保险人同意变更的行为无效。"
     scopeNote := "同意待核不等于未经同意。"
     externalFacts := ["投保人变更、发出及被保险人同意。"] },
   fun f => f.actorPolicyholder.and (f.sent.and f.consent.not)⟩

@[legal_model] def postAccident : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "insurance_interpretation_iii" "最高人民法院关于适用《中华人民共和国保险法》若干问题的解释（三）", "2021-01-01", .ordinary 11, "1"⟩
                 quotation := "投保人或者被保险人在保险事故发生后变更受益人，变更后的受益人请求保险人给付保险金的，人民法院不予支持。" }
     methods := [.literal]
     conclusion := "事故后变更的新受益人请求给付不予支持。"
     scopeNote := "不推论变更在所有关系中无效；同时发生的次序另核。"
     externalFacts := ["主体、变更、事故时序及新受益人请求。"] },
   fun f => (f.actorInsured.or f.actorPolicyholder).and
     (f.sent.and (f.afterAccident.and f.paymentClaim))⟩

@[legal_model] def combined : LegalModel
    (Facts → (FactStatus × FactStatus) × (FactStatus × FactStatus)) :=
  ⟨{ source := effective.reading.source
     methods := [.literal]
     conclusion := "依次输出生效主张支持、保险人抗辩支持、未经同意无效、事故后请求不支持。"
     scopeNote := "各分量是特定规则是否适用，不等于相反实体结论。"
     supporting := [
       { source := defense.reading.source, role := .relatedProvision, scopeNote := "第十条第二款抗辩。" },
       { source := invalid.reading.source, role := .relatedProvision, scopeNote := "第十条第三款未经同意无效。" },
       { source := postAccident.reading.source, role := .relatedProvision, scopeNote := "第十一条事故后请求。" }]
     externalFacts := ["分别核定主体、发出、同意、通知、各项请求及事故先后。"] },
   fun f => ((effective.expected f, defense.expected f),
     (invalid.expected f, postAccident.expected f))⟩

theorem combined_established (f : Facts) :
    ((combined.expected f).1.1 = .established ↔
      (f.actorInsured = .established ∨ f.actorPolicyholder = .established) ∧
      (f.actorPolicyholder = .negated ∨ f.consent = .established) ∧
      f.sent = .established ∧ f.claimEffective = .established) ∧
    ((combined.expected f).1.2 = .established ↔
      (f.actorInsured = .established ∨ f.actorPolicyholder = .established) ∧
      f.sent = .established ∧ f.notified = .negated ∧ f.defenseClaim = .established) ∧
    ((combined.expected f).2.1 = .established ↔
      f.actorPolicyholder = .established ∧ f.sent = .established ∧ f.consent = .negated) ∧
    ((combined.expected f).2.2 = .established ↔
      (f.actorInsured = .established ∨ f.actorPolicyholder = .established) ∧
      f.sent = .established ∧ f.afterAccident = .established ∧ f.paymentClaim = .established) := by
  simp only [combined, effective, defense, invalid, postAccident,
    FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff, iff_self, true_and]

theorem combined_negated (f : Facts) :
    ((combined.expected f).1.1 = .negated ↔
      (f.actorInsured = .negated ∧ f.actorPolicyholder = .negated) ∨
      (f.actorPolicyholder = .established ∧ f.consent = .negated) ∨
      f.sent = .negated ∨ f.claimEffective = .negated) ∧
    ((combined.expected f).1.2 = .negated ↔
      (f.actorInsured = .negated ∧ f.actorPolicyholder = .negated) ∨
      f.sent = .negated ∨ f.notified = .established ∨ f.defenseClaim = .negated) ∧
    ((combined.expected f).2.1 = .negated ↔
      f.actorPolicyholder = .negated ∨ f.sent = .negated ∨ f.consent = .established) ∧
    ((combined.expected f).2.2 = .negated ↔
      (f.actorInsured = .negated ∧ f.actorPolicyholder = .negated) ∨
      f.sent = .negated ∨ f.afterAccident = .negated ∨ f.paymentClaim = .negated) := by
  simp only [combined, effective, defense, invalid, postAccident,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff, iff_self, true_and]

theorem combined_pending (f : Facts) :
    ((combined.expected f).1.1 = .undetermined ↔ (combined.expected f).1.1 ≠ .established ∧ (combined.expected f).1.1 ≠ .negated) ∧
    ((combined.expected f).1.2 = .undetermined ↔ (combined.expected f).1.2 ≠ .established ∧ (combined.expected f).1.2 ≠ .negated) ∧
    ((combined.expected f).2.1 = .undetermined ↔ (combined.expected f).2.1 ≠ .established ∧ (combined.expected f).2.1 ≠ .negated) ∧
    ((combined.expected f).2.2 = .undetermined ↔ (combined.expected f).2.2 ≠ .established ∧ (combined.expected f).2.2 ≠ .negated) := by
  have status (x : FactStatus) : x = .undetermined ↔ x ≠ .established ∧ x ≠ .negated := by cases x <;> decide
  exact ⟨status _, status _, status _, status _⟩

theorem sources_exact :
    effective.reading.source.provision = ⟨.pending "insurance_interpretation_iii" "最高人民法院关于适用《中华人民共和国保险法》若干问题的解释（三）", "2021-01-01", .ordinary 10, "1"⟩ ∧
    defense.reading.source.provision = ⟨.pending "insurance_interpretation_iii" "最高人民法院关于适用《中华人民共和国保险法》若干问题的解释（三）", "2021-01-01", .ordinary 10, "2"⟩ ∧
    invalid.reading.source.provision = ⟨.pending "insurance_interpretation_iii" "最高人民法院关于适用《中华人民共和国保险法》若干问题的解释（三）", "2021-01-01", .ordinary 10, "3"⟩ ∧
    postAccident.reading.source.provision = ⟨.pending "insurance_interpretation_iii" "最高人民法院关于适用《中华人民共和国保险法》若干问题的解释（三）", "2021-01-01", .ordinary 11, "1"⟩ := by decide

theorem quotations_exact :
    effective.reading.source.quotation = "投保人或者被保险人变更受益人，当事人主张变更行为自变更意思表示发出时生效的，人民法院应予支持。" ∧
    defense.reading.source.quotation = "投保人或者被保险人变更受益人未通知保险人，保险人主张变更对其不发生效力的，人民法院应予支持。" ∧
    invalid.reading.source.quotation = "投保人变更受益人未经被保险人同意，人民法院应认定变更行为无效。" ∧
    postAccident.reading.source.quotation = "投保人或者被保险人在保险事故发生后变更受益人，变更后的受益人请求保险人给付保险金的，人民法院不予支持。" := by exact ⟨rfl, rfl, rfl, rfl⟩

theorem source_mismatch :
    effective.reading.source.provision.article ≠ .ordinary 9 ∧
    effective.reading.source.provision.paragraph ≠ "2" ∧
    defense.reading.source.provision.paragraph ≠ "3" ∧
    invalid.reading.source.provision.paragraph ≠ "2" ∧
    postAccident.reading.source.provision.article ≠ .ordinary 12 ∧
    postAccident.reading.source.provision.paragraph ≠ "2" ∧
    effective.reading.source.provision.law ≠ .registered "cn_03_010" ∧
    defense.reading.source.provision.law ≠ .registered "cn_03_010" ∧
    invalid.reading.source.provision.law ≠ .registered "cn_03_010" ∧
    postAccident.reading.source.provision.law ≠ .registered "cn_03_010" ∧
    effective.reading.source.provision.edition ≠ "2015-12-01" := by decide

theorem coexistence (f : Facts) (hi : f.actorInsured = .established)
    (hp : f.actorPolicyholder = .negated) (hs : f.sent = .established)
    (hc : f.claimEffective = .established) (hn : f.notified = .negated)
    (hd : f.defenseClaim = .established) :
    (combined.expected f).1 = (.established, .established) := by
  simp [combined, effective, defense, hi, hp, hs, hc, hn, hd, FactStatus.or, FactStatus.and, FactStatus.not]

theorem no_consent (f : Facts) (hp : f.actorPolicyholder = .established)
    (hs : f.sent = .established) (hc : f.consent = .negated) :
    (combined.expected f).1.1 = .negated ∧ (combined.expected f).2.1 = .established := by
  constructor
  · exact (combined_negated f).1.mpr (Or.inr (Or.inl ⟨hp, hc⟩))
  · exact (combined_established f).2.2.1.mpr ⟨hp, hs, hc⟩

theorem unknown_consent (f : Facts) (hi : f.actorInsured = .negated)
    (hp : f.actorPolicyholder = .established) (hs : f.sent = .established)
    (hc : f.consent = .undetermined) (hclaim : f.claimEffective = .established) :
    (combined.expected f).1.1 = .undetermined ∧ (combined.expected f).2.1 = .undetermined := by
  simp [combined, effective, invalid, hi, hp, hs, hc, hclaim, FactStatus.or, FactStatus.and, FactStatus.not]

theorem unknown_time (f : Facts) (hi : f.actorInsured = .established)
    (hs : f.sent = .established) (ht : f.afterAccident = .undetermined)
    (hc : f.paymentClaim = .established) : (combined.expected f).2.2 = .undetermined := by
  cases h : f.actorPolicyholder <;> simp [combined, postAccident, hi, h, hs, ht, hc, FactStatus.or, FactStatus.and]

theorem combined_sources :
    combined.reading.source = effective.reading.source ∧
    combined.reading.supporting.map (·.source) =
      [defense.reading.source, invalid.reading.source, postAccident.reading.source] ∧
    effective.reading.supporting.map (·.source) = [invalid.reading.source] := by exact ⟨rfl, rfl, rfl⟩

theorem notified_does_not_cure (f : Facts) (hp : f.actorPolicyholder = .established)
    (hs : f.sent = .established) (hc : f.consent = .negated)
    (hn : f.notified = .established) :
    (combined.expected f).2.1 = .established ∧ (combined.expected f).1.2 = .negated := by
  constructor
  · exact (combined_established f).2.2.1.mpr ⟨hp, hs, hc⟩
  · exact (combined_negated f).2.1.mpr (Or.inr (Or.inr (Or.inl hn)))

theorem post_accident_claim (f : Facts) (hp : f.actorPolicyholder = .established)
    (hs : f.sent = .established) (ht : f.afterAccident = .established)
    (hc : f.paymentClaim = .established) : (combined.expected f).2.2 = .established := by
  exact (combined_established f).2.2.2.mpr ⟨Or.inr hp, hs, ht, hc⟩

end CnLaw.Semantics.Insurance.BeneficiaryChange
