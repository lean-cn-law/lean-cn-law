import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-! 证据规定（2019年修正，2020-05-01施行）第30、31条。 -/
namespace CnLaw.Semantics.CivilProcedure.AppraisalApplication
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  courtNeeds : FactStatus
  exOfficioGround : FactStatus
  periodSpecified : FactStatus
  periodExpired : FactStatus
  withinPeriodFailure : FactStatus
  noApplication : FactStatus
  noPrepayment : FactStatus
  noJustificationApplication : FactStatus
  noJustificationPayment : FactStatus
  refusalMaterials : FactStatus
  noJustificationRefusal : FactStatus
  factNeedsAppraisal : FactStatus
  bearsBurden : FactStatus
  factUnascertained : FactStatus
  applicationCausedFailure : FactStatus
  paymentCausedFailure : FactStatus
  refusalCausedFailure : FactStatus

@[legal_model] def rules : LegalModel (Facts → FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨.literal ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 30, "1"⟩,
    "人民法院在审理案件过程中认为待证事实需要通过鉴定意见证明的，应当向当事人释明，并指定提出鉴定申请的期间。"⟩
    "分别判断释明及指定期间、依职权委托、视为放弃、两种拒供解释下的举证不能。"
    "不判断义务是否已履行；不决定救济或全案结果；因果与事实独立认定。"
    (supporting := [
      .related ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 30, "2"⟩,
      "符合《最高人民法院关于适用〈中华人民共和国民事诉讼法〉的解释》第九十六条第一款规定情形的，人民法院应当依职权委托鉴定。"⟩ "职权委托。",
      .related ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 31, "1"⟩,
      "当事人申请鉴定，应当在人民法院指定期间内提出，并预交鉴定费用。逾期不提出申请或者不预交鉴定费用的，视为放弃申请。"⟩ "申请及预交。",
      .related ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 31, "2"⟩,
      "对需要鉴定的待证事实负有举证责任的当事人，在人民法院指定期间内无正当理由不提出鉴定申请或者不预交鉴定费用，或者拒不提供相关材料，致使待证事实无法查明的，应当承担举证不能的法律后果。"⟩ "举证不能及拒供解释。",
      .related ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", .ordinary 96, "1"⟩,
      "民事诉讼法第六十七条第二款规定的人民法院认为审理案件需要的证据包括：\n(一)涉及可能损害国家利益、社会公共利益的；\n(二)涉及身份关系的；\n(三)涉及民事诉讼法第五十八条规定诉讼的；\n(四)当事人有恶意串通损害他人合法权益可能的；\n(五)涉及依职权追加当事人、中止诉讼、终结诉讼、回避等程序性事项的。"⟩ "职权调查范围；具体适用由外部认定。"])
    (externalFacts := ["必要性、法院职权情形、期间、行为、理由、举证责任、事实及对应行为之因果。"]),
   fun f =>
    let late := f.periodSpecified.and f.periodExpired
    let omissions := (FactStatus.all [f.periodSpecified, f.withinPeriodFailure, f.noApplication, f.noJustificationApplication, f.applicationCausedFailure]).or
      (FactStatus.all [f.periodSpecified, f.withinPeriodFailure, f.noPrepayment, f.noJustificationPayment, f.paymentCausedFailure])
    let scope := FactStatus.all [f.factNeedsAppraisal, f.bearsBurden, f.factUnascertained]
    (f.courtNeeds, f.exOfficioGround,
     late.and (f.noApplication.or f.noPrepayment),
     scope.and (omissions.or (f.refusalMaterials.and f.refusalCausedFailure)),
     scope.and (omissions.or (FactStatus.all [f.refusalMaterials, f.refusalCausedFailure, f.noJustificationRefusal])))⟩

@[legal_auxiliary "纯三值析取结合律，不构成独立法律判断"]
theorem status_or_assoc (a b c : FactStatus) : (a.or b).or c = a.or (b.or c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- 各输出的完整三态规格，右侧只使用输入事实。 -/
theorem rules_spec (f : Facts) :
    (rules.expected f).1 = f.courtNeeds ∧
    (rules.expected f).2.1 = f.exOfficioGround ∧
    (rules.expected f).2.2.1 = (f.periodSpecified.and f.periodExpired).and (f.noApplication.or f.noPrepayment) ∧
    (rules.expected f).2.2.2.1 =
      (FactStatus.all [f.factNeedsAppraisal, f.bearsBurden, f.factUnascertained]).and
        (((FactStatus.all [f.periodSpecified, f.withinPeriodFailure, f.noApplication, f.noJustificationApplication, f.applicationCausedFailure]).or
          (FactStatus.all [f.periodSpecified, f.withinPeriodFailure, f.noPrepayment, f.noJustificationPayment, f.paymentCausedFailure])).or
          (f.refusalMaterials.and f.refusalCausedFailure)) ∧
    (rules.expected f).2.2.2.2 =
      (FactStatus.all [f.factNeedsAppraisal, f.bearsBurden, f.factUnascertained]).and
        (((FactStatus.all [f.periodSpecified, f.withinPeriodFailure, f.noApplication, f.noJustificationApplication, f.applicationCausedFailure]).or
          (FactStatus.all [f.periodSpecified, f.withinPeriodFailure, f.noPrepayment, f.noJustificationPayment, f.paymentCausedFailure])).or
          (FactStatus.all [f.refusalMaterials, f.refusalCausedFailure, f.noJustificationRefusal])) := by
  simp only [rules, and_self]

theorem source_identity :
    rules.reading.source.provision.law = .pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定" ∧
    rules.reading.source.provision.edition = "2020-05-01" ∧
    rules.reading.source.provision.article = .ordinary 30 ∧
    rules.reading.source.provision.paragraph = "1" ∧
    rules.reading.source.quotation = "人民法院在审理案件过程中认为待证事实需要通过鉴定意见证明的，应当向当事人释明，并指定提出鉴定申请的期间。" := by
  repeat constructor

/-- 按顺序锁定各关联引文的法源、版次、条款及全文；与输出规格分别核验。 -/
theorem supporting_source_identities :
    rules.reading.supporting.map (fun s => s.source) = [
      ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 30, "2"⟩,
      "符合《最高人民法院关于适用〈中华人民共和国民事诉讼法〉的解释》第九十六条第一款规定情形的，人民法院应当依职权委托鉴定。"⟩,
      ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 31, "1"⟩,
      "当事人申请鉴定，应当在人民法院指定期间内提出，并预交鉴定费用。逾期不提出申请或者不预交鉴定费用的，视为放弃申请。"⟩,
      ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 31, "2"⟩,
      "对需要鉴定的待证事实负有举证责任的当事人，在人民法院指定期间内无正当理由不提出鉴定申请或者不预交鉴定费用，或者拒不提供相关材料，致使待证事实无法查明的，应当承担举证不能的法律后果。"⟩,
      ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", .ordinary 96, "1"⟩,
      "民事诉讼法第六十七条第二款规定的人民法院认为审理案件需要的证据包括：\n(一)涉及可能损害国家利益、社会公共利益的；\n(二)涉及身份关系的；\n(三)涉及民事诉讼法第五十八条规定诉讼的；\n(四)当事人有恶意串通损害他人合法权益可能的；\n(五)涉及依职权追加当事人、中止诉讼、终结诉讼、回避等程序性事项的。"⟩] := by
  rfl

example : (rules.expected ⟨.established, .established, .established, .established, .established,
  .negated, .established, .negated, .established, .negated, .undetermined,
  .established, .established, .established, .negated, .established, .negated⟩).2.2.2.1 = .established := by decide
example : (rules.expected ⟨.established, .established, .established, .established, .established,
  .negated, .established, .negated, .established, .negated, .undetermined,
  .established, .established, .negated, .negated, .established, .negated⟩).2.2.2.1 = .negated := by decide
example : (rules.expected ⟨.established, .established, .established, .established, .established,
  .negated, .established, .negated, .undetermined, .negated, .undetermined,
  .established, .established, .established, .negated, .established, .negated⟩).2.2.2.1 = .undetermined := by decide
example : (rules.expected ⟨.established, .established, .negated, .negated, .negated,
  .negated, .negated, .negated, .negated, .established, .negated,
  .established, .established, .established, .negated, .negated, .established⟩).2.2.2 = (.established, .negated) := by decide

end CnLaw.Semantics.CivilProcedure.AppraisalApplication
