import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 民诉法解释2022年第二次修正。https://www.court.gov.cn/zixun/xiangqing/353651.html -/
namespace CnLaw.Semantics.CivilProcedure.MediationConfirmationMaterials
open CnLaw CnLaw.Organization

@[legal_source] def source353 : LawSource.SourceText :=
  ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 353, "1"⟩, "当事人申请司法确认调解协议，可以采用书面形式或者口头形式。当事人口头申请的，人民法院应当记入笔录，并由当事人签名、捺印或者盖章。"⟩
@[legal_source] def source354a : LawSource.SourceText :=
  ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 354, "1"⟩, "当事人申请司法确认调解协议，应当向人民法院提交调解协议、调解组织主持调解的证明，以及与调解协议相关的财产权利证明等材料，并提供双方当事人的身份、住所、联系方式等基本信息。"⟩
@[legal_source] def source354b : LawSource.SourceText :=
  ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 354, "2"⟩, "当事人未提交上述材料的，人民法院应当要求当事人限期补交。"⟩
@[legal_source] def source356a : LawSource.SourceText :=
  ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 356, "1"⟩, "人民法院审查相关情况时，应当通知双方当事人共同到场对案件进行核实。"⟩
@[legal_source] def source356b : LawSource.SourceText :=
  ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 356, "2"⟩, "人民法院经审查，认为当事人的陈述或者提供的证明材料不充分、不完备或者有疑义的，可以要求当事人限期补充陈述或者补充证明材料。必要时，人民法院可以向调解组织核实有关情况。"⟩
@[legal_source] def source357a : LawSource.SourceText :=
  ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 357, "1"⟩, "确认调解协议的裁定作出前，当事人撤回申请的，人民法院可以裁定准许。"⟩
@[legal_source] def source357b : LawSource.SourceText :=
  ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 357, "2"⟩, "当事人无正当理由未在限期内补充陈述、补充证明材料或者拒不接受询问的，人民法院可以按撤回申请处理。"⟩

@[legal_model] structure Facts where
  oral : FactStatus
  missingMaterials : FactStatus
  examining : FactStatus
  reviewingForVerification : FactStatus
  deficient : FactStatus
  necessary : FactStatus
  beforeRuling : FactStatus
  withdrawal : FactStatus
  deadlineExpired : FactStatus
  failedSupplement : FactStatus
  refusedQuestioning : FactStatus
  noJustification : FactStatus

/-- Outputs represent obligations or permissions, not completed acts. -/
@[legal_model] def rules : LegalModel (Facts → FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := source353
     supporting := [⟨source354a, .relatedProvision, "提交材料及基本信息。"⟩,
       ⟨source354b, .relatedProvision, "欠交材料补交。"⟩,
       ⟨source356a, .relatedProvision, "共同到场核实。"⟩,
       ⟨source356b, .relatedProvision, "补充及核实裁量。"⟩,
       ⟨source357a, .relatedProvision, "主动撤回。"⟩,
       ⟨source357b, .relatedProvision, "按撤回处理。"⟩]
     methods := [.literal]
     conclusion := "口头笔录及签捺章、限期补交、共同到场、补充陈述或证明、向组织核实、准许撤回、按撤回处理。"
     scopeNote := "后四项为许可而非必然结果；欠交材料不等同未按限期补充；拒询不附补充期限，正当理由覆盖两类行为，此解释须复核。"
     externalFacts := ["形式、欠交材料、一般审查、第356条第1款审查相关情况以核实案件、缺陷与必要性、裁定时点、撤回、期限、未补充、拒询和正当理由。"] },
   fun f => (f.oral, f.missingMaterials, f.reviewingForVerification,
     f.examining.and f.deficient, f.necessary,
     f.beforeRuling.and f.withdrawal,
     f.noJustification.and ((f.deadlineExpired.and f.failedSupplement).or f.refusedQuestioning))⟩

theorem rules_spec (f : Facts) :
    (rules.expected f).1 = f.oral ∧
    (rules.expected f).2.1 = f.missingMaterials ∧
    (rules.expected f).2.2.1 = f.reviewingForVerification ∧
    (rules.expected f).2.2.2.1 = f.examining.and f.deficient ∧
    (rules.expected f).2.2.2.2.1 = f.necessary ∧
    (rules.expected f).2.2.2.2.2.1 = f.beforeRuling.and f.withdrawal ∧
    (rules.expected f).2.2.2.2.2.2 = f.noJustification.and
      ((f.deadlineExpired.and f.failedSupplement).or f.refusedQuestioning) := by
  simp [rules]

/-- The first-paragraph trigger is independent of general examination. -/
theorem attendance_trigger (f : Facts) :
    ((rules.expected f).2.2.1 = .established ↔ f.reviewingForVerification = .established) ∧
    ((rules.expected f).2.2.1 = .negated ↔ f.reviewingForVerification = .negated) ∧
    ((rules.expected f).2.2.1 = .undetermined ↔ f.reviewingForVerification = .undetermined) := by
  simp [rules]

/-- A general examination alone does not determine whether joint attendance is required. -/
theorem general_examination_does_not_settle_attendance (f : Facts)
    (h : f.reviewingForVerification = .undetermined) :
    (rules.expected f).2.2.1 = .undetermined := by
  simpa [rules] using h

@[legal_auxiliary "FactStatus 三态的纯逻辑分类，不构成独立法律判断。"]
theorem status_classification (s : FactStatus) :
    (s = .established ∨ s = .negated ∨ s = .undetermined) ∧
    (s = .undetermined ↔ s ≠ .established ∧ s ≠ .negated) := by
  cases s <;> decide

example : (rules.expected ⟨.established, .negated, .established, .established, .negated,
    .undetermined, .established, .established, .negated, .established,
    .negated, .established⟩) =
    (.established, .negated, .established, .negated, .undetermined,
      .established, .negated) := by decide

example : (rules.expected ⟨.negated, .established, .negated, .negated, .established,
    .negated, .negated, .established, .negated, .negated,
    .established, .established⟩) =
    (.negated, .established, .negated, .negated, .negated,
      .negated, .established) := by decide
@[legal_auxiliary "法源常量的定义展开核验，不证明原文真实性或独立法律判断。"]
theorem source353_exact : source353 =
  ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 353, "1"⟩, "当事人申请司法确认调解协议，可以采用书面形式或者口头形式。当事人口头申请的，人民法院应当记入笔录，并由当事人签名、捺印或者盖章。"⟩ := rfl

@[legal_auxiliary "法源常量的定义展开核验，不证明原文真实性或独立法律判断。"]
theorem source354a_exact : source354a =
  ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 354, "1"⟩, "当事人申请司法确认调解协议，应当向人民法院提交调解协议、调解组织主持调解的证明，以及与调解协议相关的财产权利证明等材料，并提供双方当事人的身份、住所、联系方式等基本信息。"⟩ := rfl

@[legal_auxiliary "法源常量的定义展开核验，不证明原文真实性或独立法律判断。"]
theorem source354b_exact : source354b =
  ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 354, "2"⟩, "当事人未提交上述材料的，人民法院应当要求当事人限期补交。"⟩ := rfl

@[legal_auxiliary "法源常量的定义展开核验，不证明原文真实性或独立法律判断。"]
theorem source356a_exact : source356a =
  ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 356, "1"⟩, "人民法院审查相关情况时，应当通知双方当事人共同到场对案件进行核实。"⟩ := rfl

@[legal_auxiliary "法源常量的定义展开核验，不证明原文真实性或独立法律判断。"]
theorem source356b_exact : source356b =
  ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 356, "2"⟩, "人民法院经审查，认为当事人的陈述或者提供的证明材料不充分、不完备或者有疑义的，可以要求当事人限期补充陈述或者补充证明材料。必要时，人民法院可以向调解组织核实有关情况。"⟩ := rfl

@[legal_auxiliary "法源常量的定义展开核验，不证明原文真实性或独立法律判断。"]
theorem source357a_exact : source357a =
  ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 357, "1"⟩, "确认调解协议的裁定作出前，当事人撤回申请的，人民法院可以裁定准许。"⟩ := rfl

@[legal_auxiliary "法源常量的定义展开核验，不证明原文真实性或独立法律判断。"]
theorem source357b_exact : source357b =
  ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 357, "2"⟩, "当事人无正当理由未在限期内补充陈述、补充证明材料或者拒不接受询问的，人民法院可以按撤回申请处理。"⟩ := rfl

end CnLaw.Semantics.CivilProcedure.MediationConfirmationMaterials
