import CnLaw.Kernel.LegalModel.Attributes

/-!
# 《中华人民共和国期货和衍生品法》期货经营机构的设立与持续监管

本文件核验第 60、62、64、66、72、73、76 条中可数量化或可判定的边界：

* 第 60 条：注册资本不低于一亿元且为实缴货币资本；受理后六个月内作出核准决定；
* 第 62 条：第三项、第五项事项二十日内、其他事项六十日内作出核准决定；
* 第 64 条：被解除职务、被吊销执业证书或取消资格之日起未逾五年的任职禁止；
* 第 66 条：经纪业务须签书面合同、以自己名义交易、结果由交易者承担；不得接受全权委托；
* 第 72 条：重大事件发生后五日内书面报告；
* 第 73 条：验收完毕之日起三日内解除监管措施；
* 第 76 条：无正当理由超过三个月未开始营业，或开业后连续三个月以上停业，须注销许可证。

期限均以“月”或“日”的整数值按原文表述比较；含本数与不含本数的措辞差异
在定理中分别保留，不把“超过”与“以上”互相替换。金额以人民币元输入。
-/

namespace CnLaw.Semantics.FuturesDerivatives.InstitutionPrudential

open CnLaw

@[legal_source] def art60p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 60, "1"⟩
  quotation := "设立期货公司，应当具备下列条件，并经国务院期货监督管理机构核准：\n（一）有符合法律、行政法规规定的公司章程；\n（二）主要股东及实际控制人具有良好的财务状况和诚信记录，净资产不低于国务院期货监督管理机构规定的标准，最近三年无重大违法违规记录；\n（三）注册资本不低于人民币一亿元，且应当为实缴货币资本；\n（四）从事期货业务的人员符合本法规定的条件，董事、监事和高级管理人员具备相应的任职条件；\n（五）有良好的公司治理结构、健全的风险管理制度和完善的内部控制制度；\n（六）有合格的经营场所、业务设施和信息技术系统；\n（七）法律、行政法规和国务院期货监督管理机构规定的其他条件。"

@[legal_source] def art60p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 60, "3"⟩
  quotation := "国务院期货监督管理机构应当自受理期货公司设立申请之日起六个月内依照法定条件、法定程序和审慎监管原则进行审查，作出核准或者不予核准的决定，并通知申请人；不予核准的，应当说明理由。"

@[legal_model] structure EstablishmentFacts where
  capitalYuan : Nat
  paidInCash : Bool
  reviewMonths : Nat
  deriving DecidableEq

/-- 返回（注册资本门槛满足，六个月内完成审查）。一亿元为 100,000,000 元。 -/
@[legal_model] def moduleJudgments (e : EstablishmentFacts) : Bool × Bool :=
  (decide (100000000 ≤ e.capitalYuan) && e.paidInCash, decide (e.reviewMonths ≤ 6))

@[legal_model] def statuteModel : LegalModel (EstablishmentFacts → Bool × Bool) :=
  ⟨{ source := art60p1, methods := [.literal],
     supporting := [⟨art60p3, .relatedProvision, "第三款规定自受理申请之日起六个月内作出核准或不予核准决定。"⟩],
     conclusion := "期货公司注册资本不得低于人民币一亿元且须为实缴货币资本；监管机构自受理申请之日起六个月内完成审查决定。",
     scopeNote := "只核验注册资本下限、实缴货币形式与六个月审查期限；不判断其他六项设立条件，也不判断监管机构可以提高最低限额的情形。",
     externalFacts := ["注册资本数额、是否实缴货币资本、受理申请至审查决定的月数。"] },
   moduleJudgments⟩

theorem capital_ok_iff (e : EstablishmentFacts) :
    (statuteModel.expected e).1 = true ↔
      100000000 ≤ e.capitalYuan ∧ e.paidInCash = true := by
  simp [statuteModel, moduleJudgments]

theorem exactly_one_hundred_million_ok (e : EstablishmentFacts)
    (hc : e.capitalYuan = 100000000) (hp : e.paidInCash = true) :
    (statuteModel.expected e).1 = true := by
  simp [statuteModel, moduleJudgments, hc, hp]

theorem one_yuan_short_fails (e : EstablishmentFacts)
    (hc : e.capitalYuan = 99999999) (hp : e.paidInCash = true) :
    (statuteModel.expected e).1 = false := by
  simp [statuteModel, moduleJudgments, hc, hp]

theorem non_cash_capital_fails (e : EstablishmentFacts) (hp : e.paidInCash = false) :
    (statuteModel.expected e).1 = false := by
  simp [statuteModel, moduleJudgments, hp]

theorem review_six_months_ok (e : EstablishmentFacts) (h : e.reviewMonths = 6) :
    (statuteModel.expected e).2 = true := by
  simp [statuteModel, moduleJudgments, h]

theorem review_seven_months_fails (e : EstablishmentFacts) (h : e.reviewMonths = 7) :
    (statuteModel.expected e).2 = false := by
  simp [statuteModel, moduleJudgments, h]

@[legal_source] def art62p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 62, "2"⟩
  quotation := "前款第三项、第五项所列事项，国务院期货监督管理机构应当自受理申请之日起二十日内作出核准或者不予核准的决定；前款所列其他事项，国务院期货监督管理机构应当自受理申请之日起六十日内作出核准或者不予核准的决定。"

@[legal_model] def deadlineMonths (item : Nat) : Nat :=
  if item = 3 ∨ item = 5 then 20 else 60

@[legal_model] structure ApprovalFacts where
  item : Nat
  days : Nat
  deriving DecidableEq

@[legal_model] def approvalJudgments (a : ApprovalFacts) : Bool :=
  decide (a.days ≤ deadlineMonths a.item)

@[legal_model] def approvalModel : LegalModel (ApprovalFacts → Bool) :=
  ⟨{ source := art62p2, methods := [.literal],
     conclusion := "第 62 条第一款第三项、第五项事项的核准期限为二十日，其他事项为六十日，均自受理申请之日起算。",
     scopeNote := "只核验决定期限，不判断申请事项是否属于第三项、第五项，也不判断核准的实体条件。",
     externalFacts := ["申请事项属于第一款第几项、自受理申请之日起经过的日数。"] },
   approvalJudgments⟩

theorem item3_twenty_days (a : ApprovalFacts) (h : a.item = 3) :
    deadlineMonths a.item = 20 := by
  simp [deadlineMonths, h]

theorem item5_twenty_days (a : ApprovalFacts) (h : a.item = 5) :
    deadlineMonths a.item = 20 := by
  simp [deadlineMonths, h]

theorem other_items_sixty_days (a : ApprovalFacts) (h1 : a.item ≠ 3) (h2 : a.item ≠ 5) :
    deadlineMonths a.item = 60 := by
  simp [deadlineMonths, h1, h2]

theorem deadline_le_sixty (a : ApprovalFacts) : deadlineMonths a.item ≤ 60 := by
  unfold deadlineMonths
  split <;> omega

theorem approval_timely_iff (a : ApprovalFacts) :
    approvalModel.expected a = true ↔ a.days ≤ deadlineMonths a.item := by
  simp [approvalModel, approvalJudgments]

theorem item3_day_twenty_ok (a : ApprovalFacts) (hi : a.item = 3) (hd : a.days = 20) :
    approvalModel.expected a = true := by
  simp [approvalModel, approvalJudgments, deadlineMonths, hi, hd]

theorem item3_day_twentyone_fails (a : ApprovalFacts) (hi : a.item = 3) (hd : a.days = 21) :
    approvalModel.expected a = false := by
  simp [approvalModel, approvalJudgments, deadlineMonths, hi, hd]

theorem other_item_day_sixty_ok (a : ApprovalFacts) (hi1 : a.item ≠ 3) (hi2 : a.item ≠ 5)
    (hd : a.days = 60) : approvalModel.expected a = true := by
  simp [approvalModel, approvalJudgments, deadlineMonths, hi1, hi2, hd]

theorem other_item_day_sixtyone_fails (a : ApprovalFacts) (hi1 : a.item ≠ 3) (hi2 : a.item ≠ 5)
    (hd : a.days = 61) : approvalModel.expected a = false := by
  simp [approvalModel, approvalJudgments, deadlineMonths, hi1, hi2, hd]

@[legal_source] def art64p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 64, "2"⟩
  quotation := "有下列情形之一的，不得担任期货公司的董事、监事、高级管理人员：\n（一）存在《中华人民共和国公司法》规定的不得担任公司董事、监事和高级管理人员的情形；\n（二）因违法行为或者违纪行为被解除职务的期货经营机构的董事、监事、高级管理人员，或者期货交易场所、期货结算机构的负责人，自被解除职务之日起未逾五年；\n（三）因违法行为或者违纪行为被吊销执业证书或者被取消资格的注册会计师、律师或者其他期货服务机构的专业人员，自被吊销执业证书或者被取消资格之日起未逾五年。"

@[legal_model] structure Disqualification where
  companyLawGrounds : Bool
  yearsSinceRemoval : Nat
  yearsSinceRevocation : Nat
  deriving DecidableEq

/-- 五年为任职禁止的期间；未逾五年即经过年数小于 5，恰满五年不再落入该项。 -/
@[legal_model] def disqualificationJudgments (d : Disqualification) : Bool :=
  d.companyLawGrounds || decide (d.yearsSinceRemoval < 5) || decide (d.yearsSinceRevocation < 5)

@[legal_model] def disqualificationModel : LegalModel (Disqualification → Bool) :=
  ⟨{ source := art64p2, methods := [.literal],
     conclusion := "公司法规定的一般任职禁止情形，以及被解除职务、被吊销执业证书或者取消资格之日起未逾五年，三者之一即不得担任期货公司董事、监事、高级管理人员。",
     scopeNote := "只判断三项法定任职禁止事由及五年边界，不判断解除职务、吊销或取消资格本身是否合法，也不判断具体任职资格能力。",
     externalFacts := ["是否存在公司法规定情形；自被解除职务、被吊销执业证书或取消资格之日起经过的年数。"] },
   disqualificationJudgments⟩

theorem disqualified_iff (d : Disqualification) :
    disqualificationModel.expected d = true ↔
      d.companyLawGrounds = true ∨ d.yearsSinceRemoval < 5 ∨ d.yearsSinceRevocation < 5 := by
  simp [disqualificationModel, disqualificationJudgments]
  grind

theorem removal_four_years_bars (d : Disqualification) (h : d.yearsSinceRemoval = 4) :
    disqualificationModel.expected d = true := by
  simp [disqualificationModel, disqualificationJudgments, h]

theorem removal_five_years_clears (d : Disqualification)
    (h : d.yearsSinceRemoval = 5)
    (hc : d.companyLawGrounds = false) (hcr : 5 ≤ d.yearsSinceRevocation) :
    disqualificationModel.expected d = false := by
  simp [disqualificationModel, disqualificationJudgments, h, hc]
  omega

theorem revocation_four_years_bars (d : Disqualification) (h : d.yearsSinceRevocation = 4) :
    disqualificationModel.expected d = true := by
  simp [disqualificationModel, disqualificationJudgments, h]

theorem revocation_five_years_clears (d : Disqualification)
    (h : d.yearsSinceRevocation = 5) (hc : d.companyLawGrounds = false)
    (hr : 5 ≤ d.yearsSinceRemoval) :
    disqualificationModel.expected d = false := by
  simp [disqualificationModel, disqualificationJudgments, h, hc]
  omega

theorem company_law_ground_always_bars (d : Disqualification) (h : d.companyLawGrounds = true) :
    disqualificationModel.expected d = true := by
  simp [disqualificationModel, disqualificationJudgments, h]

@[legal_source] def art66p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 66, "1"⟩
  quotation := "期货经营机构接受交易者委托为其进行期货交易，应当签订书面委托合同，以自己的名义为交易者进行期货交易，交易结果由交易者承担。"

@[legal_source] def art66p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 66, "2"⟩
  quotation := "期货经营机构从事经纪业务，不得接受交易者的全权委托。"

@[legal_model] structure BrokerageFacts where
  writtenContract : Bool
  inOwnName : Bool
  traderBearsResult : Bool
  fullDiscretion : Bool
  deriving DecidableEq

/-- 返回（委托关系合规，全权委托违规）。 -/
@[legal_model] def brokerageJudgments (b : BrokerageFacts) : Bool × Bool :=
  (b.writtenContract && b.inOwnName && b.traderBearsResult, b.fullDiscretion)

@[legal_model] def brokerageModel : LegalModel (BrokerageFacts → Bool × Bool) :=
  ⟨{ source := art66p1, methods := [.literal],
     supporting := [⟨art66p2, .relatedProvision, "第二款单独禁止经纪业务接受交易者的全权委托。"⟩],
     conclusion := "经纪受托须签订书面合同、以经营机构自己名义交易、结果由交易者承担；全权委托一律在禁止之列。",
     scopeNote := "只核验三项形式要件与全权委托禁止，不判断合同其他条款效力与民事责任分配。",
     externalFacts := ["是否签订书面委托合同、是否以期货经营机构名义交易、交易结果由谁承担、是否接受全权委托。"] },
   brokerageJudgments⟩

theorem brokerage_form_iff (b : BrokerageFacts) :
    (brokerageModel.expected b).1 = true ↔
      b.writtenContract = true ∧ b.inOwnName = true ∧ b.traderBearsResult = true := by
  simp [brokerageModel, brokerageJudgments]
  grind

theorem full_discretion_violation_iff (b : BrokerageFacts) :
    (brokerageModel.expected b).2 = true ↔ b.fullDiscretion = true := by
  simp [brokerageModel, brokerageJudgments]

theorem no_written_contract_fails (b : BrokerageFacts) (h : b.writtenContract = false) :
    (brokerageModel.expected b).1 = false := by
  simp [brokerageModel, brokerageJudgments, h]

theorem own_name_required (b : BrokerageFacts) (h : b.inOwnName = false) :
    (brokerageModel.expected b).1 = false := by
  simp [brokerageModel, brokerageJudgments, h]

theorem full_discretion_always_violates (b : BrokerageFacts) (h : b.fullDiscretion = true) :
    (brokerageModel.expected b).2 = true := by
  simp [brokerageModel, brokerageJudgments, h]

@[legal_source] def art72p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 72, "1"⟩
  quotation := "期货经营机构涉及重大诉讼、仲裁，股权被冻结或者用于担保，以及发生其他重大事件时，应当自该事件发生之日起五日内向国务院期货监督管理机构提交书面报告。"

@[legal_model] structure EventReport where
  days : Nat
  written : Bool
  deriving DecidableEq

@[legal_model] def eventReportJudgments (r : EventReport) : Bool :=
  r.written && decide (r.days ≤ 5)

@[legal_model] def eventReportModel : LegalModel (EventReport → Bool) :=
  ⟨{ source := art72p1, methods := [.literal],
     conclusion := "自重大事件发生之日起五日内向证监会提交书面报告；五日为含本数的期限上限，且须采用书面形式。",
     scopeNote := "只核验报告形式与五日期间，不判断事件是否属于重大诉讼、仲裁、股权冻结或其他重大事件。",
     externalFacts := ["事件是否发生及其发生日期、提交报告的日数、是否采用书面形式。"] },
   eventReportJudgments⟩

theorem report_five_days_ok (r : EventReport) (hd : r.days = 5) (hw : r.written = true) :
    eventReportModel.expected r = true := by
  simp [eventReportModel, eventReportJudgments, hd, hw]

theorem report_six_days_late (r : EventReport) (hd : r.days = 6) (hw : r.written = true) :
    eventReportModel.expected r = false := by
  simp [eventReportModel, eventReportJudgments, hd, hw]

theorem oral_report_fails (r : EventReport) (hw : r.written = false) :
    eventReportModel.expected r = false := by
  simp [eventReportModel, eventReportJudgments, hw]

theorem report_timely_iff (r : EventReport) :
    eventReportModel.expected r = true ↔ r.written = true ∧ r.days ≤ 5 := by
  simp [eventReportModel, eventReportJudgments]

@[legal_source] def art73p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 73, "2"⟩
  quotation := "对经过整改符合有关法律、行政法规规定以及持续性经营规则要求的期货经营机构，国务院期货监督管理机构应当自验收完毕之日起三日内解除对其采取的有关措施。"

@[legal_model] structure ReleaseFacts where
  rectified : Bool
  acceptanceDays : Nat
  deriving DecidableEq

@[legal_model] def releaseJudgments (r : ReleaseFacts) : Bool :=
  r.rectified && decide (r.acceptanceDays ≤ 3)

@[legal_model] def releaseModel : LegalModel (ReleaseFacts → Bool) :=
  ⟨{ source := art73p2, methods := [.literal],
     conclusion := "经整改符合法律、行政法规和持续性经营规则要求的，监管机构应当自验收完毕之日起三日内解除有关措施。",
     scopeNote := "只核验解除措施的实体条件与三日期间，不判断整改是否确实合格及具体验收程序。",
     externalFacts := ["是否经整改并验收合格、自验收完毕之日起经过的日数。"] },
   releaseJudgments⟩

theorem release_three_days_ok (r : ReleaseFacts) (hd : r.acceptanceDays = 3)
    (hr : r.rectified = true) : releaseModel.expected r = true := by
  simp [releaseModel, releaseJudgments, hd, hr]

theorem release_four_days_late (r : ReleaseFacts) (hd : r.acceptanceDays = 4)
    (hr : r.rectified = true) : releaseModel.expected r = false := by
  simp [releaseModel, releaseJudgments, hd, hr]

theorem unrectified_no_release (r : ReleaseFacts) (hr : r.rectified = false) :
    releaseModel.expected r = false := by
  simp [releaseModel, releaseJudgments, hr]

theorem release_iff (r : ReleaseFacts) :
    releaseModel.expected r = true ↔ r.rectified = true ∧ r.acceptanceDays ≤ 3 := by
  simp [releaseModel, releaseJudgments]

@[legal_source] def art76p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 76, "1"⟩
  quotation := "期货经营机构有下列情形之一的，国务院期货监督管理机构应当依法办理相关业务许可证注销手续：\n（一）营业执照被依法吊销；\n（二）成立后无正当理由超过三个月未开始营业，或者开业后无正当理由停业连续三个月以上；\n（三）主动提出注销申请；\n（四）《中华人民共和国行政许可法》和国务院期货监督管理机构规定应当注销行政许可的其他情形。"

@[legal_model] structure InactivityFacts where
  opened : Bool
  months : Nat
  noJustification : Bool
  deriving DecidableEq

/-- 未开业用“超过三个月”（严格大于 3），开业后停业用“三个月以上”（含本数 3）。 -/
@[legal_model] def inactivityJudgments (i : InactivityFacts) : Bool :=
  i.noJustification &&
    (if i.opened then decide (3 ≤ i.months) else decide (3 < i.months))

@[legal_model] def inactivityModel : LegalModel (InactivityFacts → Bool) :=
  ⟨{ source := art76p1, methods := [.literal],
     conclusion := "成立后无正当理由超过三个月未开始营业，或者开业后无正当理由停业连续三个月以上，属于应当注销许可证的情形；前者不含三个月整，后者含三个月整。",
     scopeNote := "只核验第（二）项的无正当理由期间门槛，不判断其他各项注销情形与注销程序。",
     externalFacts := ["是否已开业、未开业或连续停业的月数、是否无正当理由。"] },
   inactivityJudgments⟩

theorem inactivity_ground_iff (i : InactivityFacts) :
    inactivityModel.expected i = true ↔
      i.noJustification = true ∧
        ((i.opened = true ∧ 3 ≤ i.months) ∨ (i.opened = false ∧ 3 < i.months)) := by
  simp [inactivityModel, inactivityJudgments]
  grind

theorem three_months_preopening_not_ground (i : InactivityFacts)
    (h : i.opened = false) (hm : i.months = 3) (hj : i.noJustification = true) :
    inactivityModel.expected i = false := by
  simp [inactivityModel, inactivityJudgments, h, hm, hj]

theorem three_months_postopening_is_ground (i : InactivityFacts)
    (h : i.opened = true) (hm : i.months = 3) (hj : i.noJustification = true) :
    inactivityModel.expected i = true := by
  simp [inactivityModel, inactivityJudgments, h, hm, hj]

theorem four_months_both_grounds (i : InactivityFacts) (hm : i.months = 4)
    (hj : i.noJustification = true) : inactivityModel.expected i = true := by
  simp [inactivityModel, inactivityJudgments, hm, hj]

theorem two_months_neither_ground (i : InactivityFacts) (hm : i.months = 2)
    (hj : i.noJustification = true) : inactivityModel.expected i = false := by
  simp [inactivityModel, inactivityJudgments, hm, hj]

theorem justification_blocks_cancellation (i : InactivityFacts) (hj : i.noJustification = false) :
    inactivityModel.expected i = false := by
  simp [inactivityModel, inactivityJudgments, hj]

end CnLaw.Semantics.FuturesDerivatives.InstitutionPrudential
