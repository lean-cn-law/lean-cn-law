import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.CivilCommercial.Property.InvalidSecurityLiability

namespace CnLaw.Semantics.SecurityGuarantee.CounterSecurity
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  originalInvalid : FactStatus
  paidCompensation : FactStatus
  accordingToAgreement : FactStatus
  paidFen : Option Nat
  requestedFen : Option Nat
  counterInvalid : FactStatus
  soleInvalidityGround : FactStatus
  deriving Repr

@[legal_auxiliary "同一笔赔偿的金额边界，未知金额保持待核"] def within (paid requested : Option Nat) : FactStatus :=
  match paid, requested with
  | some a, some r => if r ≤ a then .established else .negated
  | _, _ => .undetermined

@[legal_model] def rule : LegalModel (Facts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "civil_code_security_interp", "2020-12-25", .ordinary 19, "1"⟩
                 quotation := "担保合同无效，承担了赔偿责任的担保人按照反担保合同的约定，在其承担赔偿责任的范围内请求反担保人承担担保责任的，人民法院应予支持。" }
     methods := [.literal]
     conclusion := "依次判断约定责任请求、无效反担保转介、特定无效理由的不予支持。"
     scopeNote := "第一项以反担保有效为审慎前提；效力不明待核，无效另看第二项，不作最终裁判。"
     supporting := [
       { source := { provision := ⟨.registered "civil_code_security_interp", "2020-12-25", .ordinary 19, "2"⟩
                     quotation := "反担保合同无效的，依照本解释第十七条的有关规定处理。当事人仅以担保合同无效为由主张反担保合同无效的，人民法院不予支持。" }, role := .relatedProvision
         scopeNote := "两句分别规定转介和特定理由不予支持。" },
       { source := { provision := ⟨.registered "civil_code_security_interp", "2020-12-25", .ordinary 17, "1"⟩
                     quotation := "主合同有效而第三人提供的担保合同无效，人民法院应当区分不同情形确定担保人的赔偿责任：（一）债权人与担保人均有过错的，担保人承担的赔偿责任不应超过债务人不能清偿部分的二分之一；（二）担保人有过错而债权人无过错的，担保人对债务人不能清偿的部分承担赔偿责任；（三）债权人有过错而担保人无过错的，担保人不承担赔偿责任。" }, role := .relatedProvision
         scopeNote := "反担保关系中的过错及不能清偿部分须独立认定。" },
       { source := { provision := ⟨.registered "civil_code_security_interp", "2020-12-25", .ordinary 17, "2"⟩
                     quotation := "主合同无效导致第三人提供的担保合同无效，担保人无过错的，不承担赔偿责任；担保人有过错的，其承担的赔偿责任不应超过债务人不能清偿部分的三分之一。" }, role := .relatedProvision
         scopeNote := "不能以原层事实代替反担保关系的事实。" }]
     externalFacts := ["合同效力、实际承担赔偿、约定、金额及主张理由由外部认定。"] },
   fun f => (f.originalInvalid.and (f.paidCompensation.and (f.accordingToAgreement.and
     (f.counterInvalid.not.and (within f.paidFen f.requestedFen)))),
     f.counterInvalid, f.originalInvalid.and f.soleInvalidityGround)⟩

theorem established_spec (f : Facts) :
    ((rule.expected f).1 = .established ↔ f.originalInvalid = .established ∧
      f.paidCompensation = .established ∧ f.accordingToAgreement = .established ∧
      f.counterInvalid = .negated ∧ within f.paidFen f.requestedFen = .established) ∧
    ((rule.expected f).2.1 = .established ↔ f.counterInvalid = .established) ∧
    ((rule.expected f).2.2 = .established ↔ f.originalInvalid = .established ∧
      f.soleInvalidityGround = .established) := by
  simp only [rule, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff, iff_self, true_and]

theorem negated_spec (f : Facts) :
    ((rule.expected f).1 = .negated ↔ f.originalInvalid = .negated ∨
      f.paidCompensation = .negated ∨ f.accordingToAgreement = .negated ∨
      f.counterInvalid = .established ∨ within f.paidFen f.requestedFen = .negated) ∧
    ((rule.expected f).2.1 = .negated ↔ f.counterInvalid = .negated) ∧
    ((rule.expected f).2.2 = .negated ↔ f.originalInvalid = .negated ∨
      f.soleInvalidityGround = .negated) := by
  simp only [rule, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff, iff_self, true_and]

theorem pending_spec (f : Facts) :
    ((rule.expected f).1 = .undetermined ↔ (rule.expected f).1 ≠ .established ∧ (rule.expected f).1 ≠ .negated) ∧
    ((rule.expected f).2.1 = .undetermined ↔ (rule.expected f).2.1 ≠ .established ∧ (rule.expected f).2.1 ≠ .negated) ∧
    ((rule.expected f).2.2 = .undetermined ↔ (rule.expected f).2.2 ≠ .established ∧ (rule.expected f).2.2 ≠ .negated) := by
  have h (x : FactStatus) : x = .undetermined ↔ x ≠ .established ∧ x ≠ .negated := by cases x <;> decide
  exact ⟨h _, h _, h _⟩

theorem within_some (a r : Nat) :
    (within (some a) (some r) = .established ↔ r ≤ a) ∧
    ((rule.expected ⟨.established, .established, .established,
      some a, some r, .negated, .undetermined⟩).1 = .established ↔ r ≤ a) := by
  by_cases h : r ≤ a <;> simp [rule, within, FactStatus.and, FactStatus.not, h]

theorem outside_some (a r : Nat) :
    (within (some a) (some r) = .negated ↔ a < r) ∧
    ((rule.expected ⟨.established, .established, .established,
      some a, some r, .negated, .undetermined⟩).1 = .negated ↔ a < r) := by
  by_cases h : r ≤ a <;> simp [rule, within, FactStatus.and, FactStatus.not, h] <;> omega

example : rule.expected ⟨.established, .established, .established,
    some 9000, some 6000, .negated, .established⟩ = (.established, .negated, .established) := by decide
example : rule.expected ⟨.established, .established, .established,
    some 9000, some 10000, .negated, .negated⟩ = (.negated, .negated, .negated) := by decide
example : rule.expected ⟨.established, .established, .established,
    some 9000, some 6000, .undetermined, .established⟩ = (.undetermined, .undetermined, .established) := by decide
example : rule.expected ⟨.established, .established, .established,
    some 9000, some 6000, .established, .negated⟩ = (.negated, .established, .negated) := by decide
theorem source_identity :
    rule.reading.source.provision.law = .registered "civil_code_security_interp" ∧
    rule.reading.source.provision.edition = "2020-12-25" ∧
    rule.reading.source.provision.article = .ordinary 19 ∧
    rule.reading.source.provision.paragraph = "1" := by decide


/-- 第一项待核的完整输入条件；不以结论本身作为前提。 -/
theorem request_pending_inputs (f : Facts) :
    (rule.expected f).1 = .undetermined ↔
      ¬ (f.originalInvalid = .established ∧ f.paidCompensation = .established ∧
        f.accordingToAgreement = .established ∧ f.counterInvalid = .negated ∧
        within f.paidFen f.requestedFen = .established) ∧
      ¬ (f.originalInvalid = .negated ∨ f.paidCompensation = .negated ∨
        f.accordingToAgreement = .negated ∨ f.counterInvalid = .established ∨
        within f.paidFen f.requestedFen = .negated) := by
  rw [(pending_spec f).1]
  simp only [ne_eq, (established_spec f).1, (negated_spec f).1]

/-- 金额缺失时，其他要件均成立仍待核；对任意已知金额成立。 -/
theorem missing_amount_pending (a r : Option Nat) (h : a = none ∨ r = none) :
    (rule.expected ⟨.established, .established, .established,
      a, r, .negated, .undetermined⟩).1 = .undetermined := by
  cases a <;> cases r <;> simp_all [rule, within, FactStatus.and, FactStatus.not]

/-- 逐条绑定辅助法源的法律、版本、条号及款号，保留次序。 -/
theorem supporting_source_identities :
    rule.reading.supporting.map (fun s =>
      (s.source.provision.law, s.source.provision.edition,
       s.source.provision.article, s.source.provision.paragraph)) =
    [(.registered "civil_code_security_interp", "2020-12-25", .ordinary 19, "2"),
     (.registered "civil_code_security_interp", "2020-12-25", .ordinary 17, "1"),
     (.registered "civil_code_security_interp", "2020-12-25", .ordinary 17, "2")] := by decide

end CnLaw.Semantics.SecurityGuarantee.CounterSecurity
