import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders

/-!
# CnLaw.Semantics.BillLimitationPeriods — 《票据法》票据权利时效与利益返还请求权语义建模与守恒证明

《中华人民共和国票据法》2004 年修正版（2004 年 8 月 28 日施行），
见 `corpus/national/cn_03_009/articles/第017条.md`、`第018条.md`。
本模块按旧日数近似计算期限。联动计算时另核所选权利与被请求人的对应关系。
《最高人民法院关于审理票据纠纷案件若干问题的规定》（2020 年修正）第 17 条
明确对前手的追索不包括对出票人的追索。

计量口径：货币金额统一以分（fen）为计量单位（1 元 = 100 分）；日期以日序号自然数表示，起算日、行使日
与票据金额均以 `Option Nat` 承载缺失情形（`none` 表示未核定或尚未发生，不静默归零）。期间起算口径与
`CivilTimeLimits.lean` 一致（依《民法典》第 201 条第 1 款，开始的当日不计入，自次日起算至届满日闭区间，
即 `startDay < d ∧ d ≤ startDay + periodDays`）；二年按 730 日、六个月按 180 日、三个月按 90 日作平年整日
算术近似，个案跨月跨年及法定节假日末日顺延须依实际日历另行核定。

1. **四项五档票据权利消灭时效**（第 17 条）：“票据权利在下列期限内不行使而消灭：
   （一） 持票人对票据的出票人和承兑人的权利，自票据到期日起二年。见票即付的汇票、本票，自出票日起二年；
   （二） 持票人对支票出票人的权利，自出票日起六个月；
   （三） 持票人对前手的追索权，自被拒绝承兑或者被拒绝付款之日起六个月；
   （四） 持票人对前手的再追索权，自清偿日或者被提起诉讼之日起三个月。”
   经证明：五类权利情形法定月数依次为 24、24、6、6、3 个月，平年整日近似依次为 730、730、180、180、90 日，
   五档对应三种时长，按 24、6、3 个月递减（`art17_five_categories_months_and_days`、`art17_limitation_hierarchy`）；
   起算日当日不计入期间、起算次日落入期间、届满当日仍在期间内、届满次日即因超过时效而消灭
   （`art17_start_day_excluded`、`art17_next_day_timely`、`art17_expiry_day_timely`、`art17_after_expiry_extinguished`）；
   起算日或行使日缺失（`none`）时返回 `none` 不静默归零（`art17_missing_start_returns_none`、`art17_missing_exercise_returns_none`）。

2. **票据利益返还请求权衔接与金额守恒**（第 18 条）：“持票人因超过票据权利时效或者因票据记载事项欠缺而丧失票据权利的，
   仍享有民事权利，可以请求出票人或者承兑人返还其与未支付的票据金额相当的利益。”
   经证明：未支付票据金额与已支付票据金额之和在已支付不超过票面金额时恒等于票面金额（`art18_payment_conservation`）；
   因时效届满或记载事项欠缺丧失票据权利且存在未支付金额时，持票人对出票人或承兑人成立民事利益返还请求权，
   且可请求返还数额等于未支付票据金额（`art18_expired_right_triggers_restitution`、`art18_defective_record_triggers_restitution`）；
   票据权利仍在时效内有效、已全额获付或向非出票人且非承兑人的前手主张时，不成立第 18 条票据利益返还请求权
   （`art18_active_bill_right_no_restitution`、`art18_fully_paid_no_restitution`、`art18_non_drawer_acceptor_no_restitution`）。

3. **具体算例**（第 17 条、第 18 条）：以到期日第 100 日、票面 100,000 元（10,000,000 分）商业汇票为例，
   第 100 日当日不计入、第 101 日起算有效、第 830 日（+730 日）仍有效、第 831 日（+731 日）票据权利消灭；
   同日起算的支票（第 280 日有效、第 281 日消灭）与再追索权（第 190 日有效、第 191 日消灭）同步验证
   （`art17_five_categories_concrete`）；票面 100,000 元已付 40,000 元的汇票在第 831 日超过时效后，
   对承兑人成立 60,000 元（6,000,000 分）利益返还请求权，而第 830 日仍在时效内或已全额付清时不触发第 18 条
   （`art18_restitution_concrete`）。

建模边界：本模块不建模票据签章形式要件与基础交易关系，亦不建模时效中止、中断与跨月跨年具体公历日数换算。
与仓库既有 `LostBillNotice.lean`（《民事诉讼法》公示催告程序）及 `CivilTimeLimits.lean`（《民法典》期间通则）
条文不重叠、分工互补。
-/

namespace CnLaw.Semantics.BillLimitationPeriods

open CnLaw CnLaw.LawSource CnLaw.LegalModel

/-! ## 一、票据权利类型与四项五档法定期间（第 17 条） -/

/-- 第 17 条：票据权利消灭时效适用的五类法定情形（四项五档）。 -/
@[legal_model, legal_non_action] inductive BillRightCategory where
  /-- 第 17 条第 1 项前段：持票人对非见票即付汇票的出票人和承兑人的权利，自到期日起二年。 -/
  | drawerOrAcceptorMaturity
  /-- 第 17 条第 1 项后段：见票即付的汇票、本票，自出票日起二年。 -/
  | sightDraftOrNoteIssue
  /-- 第 17 条第 2 项：持票人对支票出票人的权利，自出票日起六个月。 -/
  | checkDrawerIssue
  /-- 第 17 条第 3 项：持票人对前手的追索权，自被拒绝承兑或者被拒绝付款之日起六个月。 -/
  | recourseAgainstPrior
  /-- 第 17 条第 4 项：持票人对前手的再追索权，自清偿日或者被提起诉讼之日起三个月。 -/
  | reRecourseAgainstPrior
  deriving Repr, DecidableEq

/-- 第 17 条：各类票据权利的起算事件法定口径。 -/
@[legal_model, legal_non_action] inductive LimitationStartBasis where
  | maturityDate
  | issueDate
  | dishonorDate
  | settlementOrSuitDate
  deriving Repr, DecidableEq

/-- 第 17 条：各类票据权利对应的法定期限月数（二年 = 24 个月，六个月 = 6 个月，三个月 = 3 个月）。 -/
@[legal_model] def limitationMonths : BillRightCategory → Nat
  | .drawerOrAcceptorMaturity => 24
  | .sightDraftOrNoteIssue    => 24
  | .checkDrawerIssue         => 6
  | .recourseAgainstPrior     => 6
  | .reRecourseAgainstPrior   => 3

/-- 第 17 条：各类票据权利期限的平年整日算术近似（二年 730 日、六个月 180 日、三个月 90 日）。 -/
@[legal_model] def limitationDaysApprox : BillRightCategory → Nat
  | .drawerOrAcceptorMaturity => 730
  | .sightDraftOrNoteIssue    => 730
  | .checkDrawerIssue         => 180
  | .recourseAgainstPrior     => 180
  | .reRecourseAgainstPrior   => 90

/-- 第 17 条：各类票据权利的法定起算基准日类型。 -/
@[legal_model] def startBasisOf : BillRightCategory → LimitationStartBasis
  | .drawerOrAcceptorMaturity => .maturityDate
  | .sightDraftOrNoteIssue    => .issueDate
  | .checkDrawerIssue         => .issueDate
  | .recourseAgainstPrior     => .dishonorDate
  | .reRecourseAgainstPrior   => .settlementOrSuitDate

/-- 第 17 条：五类法定情形的完整列举。 -/
@[legal_model] def allBillRightCategories : List BillRightCategory :=
  [ .drawerOrAcceptorMaturity
  , .sightDraftOrNoteIssue
  , .checkDrawerIssue
  , .recourseAgainstPrior
  , .reRecourseAgainstPrior
  ]

/-! ## 二、票据权利时效判定（第 17 条，含次日起算与缺失值保留） -/

/-- 第 17 条：票据权利时效状态判定结果。 -/
@[legal_model, legal_non_action] inductive BillLimitationStatus where
  /-- 行使日早于或等于起算日，尚未进入起算次日开始的期间。 -/
  | notYetStarted
  /-- 行使日落于起算次日至届满日闭区间内，票据权利仍在时效内有效。 -/
  | activeWithinPeriod
  /-- 行使日超过届满日，票据权利因在法定期限内不行使而消灭。 -/
  | extinguishedByLimitation
  deriving Repr, DecidableEq

/-- 第 17 条：票据权利时效核验输入；起算日与行使日均为 `Option Nat`，缺失时不静默归零。 -/
@[legal_model] structure BillLimitationInput where
  category : BillRightCategory
  startDay : Option Nat
  exerciseDay : Option Nat
  deriving Repr, DecidableEq

/-- 第 17 条：依《民法典》第 201 条第 1 款次日起算闭区间规则判定票据权利时效状态。 -/
@[legal_model] def evalBillLimitation (inp : BillLimitationInput) : Option BillLimitationStatus :=
  match inp.startDay, inp.exerciseDay with
  | some s, some d =>
    let span := limitationDaysApprox inp.category
    if d ≤ s then
      some .notYetStarted
    else if d ≤ s + span then
      some .activeWithinPeriod
    else
      some .extinguishedByLimitation
  | _, _ => none

/-! ## 三、票据利益返还请求权衔接（第 18 条） -/

/-- 第 18 条：票据权利丧失事由（超过票据权利时效或票据记载事项欠缺）。 -/
@[legal_model, legal_non_action] inductive BillRightLossReason where
  | limitationExpired
  | defectiveParticulars
  deriving Repr, DecidableEq

/-- 第 18 条：被请求主体身份（仅出票人或者承兑人负第 18 条利益返还义务）。 -/
@[legal_model, legal_non_action] inductive RestitutionTargetRole where
  | drawer
  | acceptor
  | otherPriorParty
  deriving Repr, DecidableEq

/-- 第 18 条：票据利益返还请求权核验输入；金额统一以分为单位。 -/
@[legal_model] structure RestitutionClaimInput where
  faceAmountFen : Option Nat
  paidAmountFen : Nat
  targetRole : RestitutionTargetRole
  lossReason : Option BillRightLossReason
  billRightStillActive : Bool
  deriving Repr, DecidableEq

/-- 第 18 条：票据利益返还请求权判定结果。 -/
@[legal_model, legal_non_action] inductive RestitutionOutcome where
  /-- 成立民事利益返还请求权，并给出与未支付票据金额相当的法定请求上限（分）。 -/
  | civilRestitutionClaim (unpaidAmountFen : Nat)
  /-- 票据权利尚未丧失，应行使票据权利而非第 18 条利益返还请求权。 -/
  | billRightStillActive
  /-- 未具备第 18 条法定丧失事由。 -/
  | noStatutoryLossReason
  /-- 票据金额已全额支付，无未支付票据金额。 -/
  | noUnpaidAmount
  /-- 被请求人非出票人且非承兑人，不负第 18 条利益返还义务。 -/
  | ineligibleTarget
  deriving Repr, DecidableEq

/-- 第 18 条：计算未支付的票据金额（分）。 -/
@[legal_model] def unpaidBillAmountFen (faceAmountFen paidAmountFen : Nat) : Nat :=
  faceAmountFen - paidAmountFen

/-- 第 18 条：依“持票人因超过票据权利时效或者因票据记载事项欠缺而丧失票据权利的，仍享有民事权利，
可以请求出票人或者承兑人返还其与未支付的票据金额相当的利益”判定返还请求权。 -/
@[legal_model] def evalRestitutionClaim (inp : RestitutionClaimInput) : Option RestitutionOutcome :=
  match inp.faceAmountFen with
  | none => none
  | some face =>
    if inp.billRightStillActive then
      some .billRightStillActive
    else
      match inp.lossReason with
      | none => some .noStatutoryLossReason
      | some _ =>
        match inp.targetRole with
        | .otherPriorParty => some .ineligibleTarget
        | .drawer | .acceptor =>
          let unpaid := unpaidBillAmountFen face inp.paidAmountFen
          if unpaid == 0 then
            some .noUnpaidAmount
          else
            some (.civilRestitutionClaim unpaid)

/-- 选中的期限能否用于这名第 18 条被请求人。
    见票即付汇票与本票共用一档起算日。角色须另行核实，不从票据种类推定承兑事实。
    当事人须另核同一票据、同一债务人及中断事由。 -/
@[legal_model] def limitationReachesTarget : BillRightCategory → RestitutionTargetRole → Bool
  | .drawerOrAcceptorMaturity, .drawer
  | .drawerOrAcceptorMaturity, .acceptor
  | .sightDraftOrNoteIssue, .drawer
  | .sightDraftOrNoteIssue, .acceptor
  | .checkDrawerIssue, .drawer => true
  | _, _ => false

/-- 日数近似入口。第 17 条的状态只描述输入类别，对第 18 条另核被请求人。
    记载欠缺须已导致对该人失权。类别错配且无独立失权事实时，不能据此推断该人是否负返还义务。 -/
@[legal_model] def evalBillLifecycle (lim : BillLimitationInput)
    (faceAmountFen : Option Nat) (paidAmountFen : Nat)
    (targetRole : RestitutionTargetRole) (hasDefectiveParticulars : Bool)
    : Option (BillLimitationStatus × RestitutionOutcome) :=
  match evalBillLimitation lim with
  | none => none
  | some status =>
    if targetRole = .otherPriorParty then
      faceAmountFen.map (fun _ => (status, .ineligibleTarget))
    else if hasDefectiveParticulars || limitationReachesTarget lim.category targetRole then
      let expired := status == .extinguishedByLimitation
      let result := evalRestitutionClaim
        { faceAmountFen, paidAmountFen, targetRole
          lossReason := if hasDefectiveParticulars then some .defectiveParticulars
                        else if expired then some .limitationExpired else none
          billRightStillActive := !expired && !hasDefectiveParticulars }
      result.map (fun outcome => (status, outcome))
    else none

/-! ### 法定期间、主体和返还要件的对应关系 -/

@[legal_source] def rightPeriodsText : SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", .ordinary 17, "1"⟩
  quotation := "票据权利在下列期限内不行使而消灭：\n（一）持票人对票据的出票人和承兑人的权利，自票据到期日起二年。见票即付的汇票、本票，自出票日起二年；\n（二）持票人对支票出票人的权利，自出票日起六个月；\n（三）持票人对前手的追索权，自被拒绝承兑或者被拒绝付款之日起六个月；\n（四）持票人对前手的再追索权，自清偿日或者被提起诉讼之日起三个月。"

@[legal_source] def restitutionText : SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", .ordinary 18, "1"⟩
  quotation := "持票人因超过票据权利时效或者因票据记载事项欠缺而丧失票据权利的，仍享有民事权利，可以请求出票人或者承兑人返还其与未支付的票据金额相当的利益。"

@[legal_source] def priorRecourseText : SourceText where
  provision := ⟨.pending "spc-bill-disputes-2020" "最高人民法院关于审理票据纠纷案件若干问题的规定",
    "2021-01-01", .ordinary 17, "1"⟩
  quotation := "票据法第十七条第一款第（三）、（四）项规定的持票人对前手的追索权，不包括对票据出票人的追索权。"

@[legal_model] def listedPeriods : LegalModel (List (BillRightCategory × LimitationStartBasis × Nat)) :=
  ⟨.literal rightPeriodsText "四项分五档，分别对应起算事实与月数。"
    "二年折为二十四个月，仅供逐项核对。",
   allBillRightCategories.map fun c => (c, startBasisOf c, limitationMonths c)⟩

@[legal_model] def listedPeriodsMapping : EnumerationMapping listedPeriods :=
  .ofAtoms [("自票据到期日起二年", (.drawerOrAcceptorMaturity, .maturityDate, 24)),
    ("见票即付的汇票、本票，自出票日起二年", (.sightDraftOrNoteIssue, .issueDate, 24)),
    ("对支票出票人的权利，自出票日起六个月", (.checkDrawerIssue, .issueDate, 6)),
    ("自被拒绝承兑或者被拒绝付款之日起六个月", (.recourseAgainstPrior, .dishonorDate, 6)),
    ("自清偿日或者被提起诉讼之日起三个月", (.reRecourseAgainstPrior, .settlementOrSuitDate, 3))]

@[legal_source] def nextDayText : SourceText where
  provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 201, "1"⟩
  quotation := "按照年、月、日计算期间的，开始的当日不计入，自下一日开始计算。"

@[legal_model] def beforePeriod : LegalModel (List BillLimitationStatus) :=
  ⟨.literal nextDayText "次日起算，开始当日未进入计算区间。"
    "只标记日期位置，不据此否定票据权利的存在。", [.notYetStarted]⟩

@[legal_model] def beforePeriodMapping : EnumerationMapping beforePeriod :=
  .single beforePeriod "开始的当日不计入"

@[legal_model] def periodStates : LegalModel (List BillLimitationStatus) :=
  ⟨.literal rightPeriodsText "区分仍在期内和超过期间消灭。"
    "仅计算所选权利的期间，时效消灭以期内未行使为前提。"
    [.related nextDayText "开始当日不计入。"],
    [.activeWithinPeriod, .extinguishedByLimitation]⟩

@[legal_model] def periodStatesMapping : EnumerationMapping periodStates :=
  .ofAtoms [("期限内", .activeWithinPeriod), ("不行使而消灭", .extinguishedByLimitation)]

@[legal_model] def lossReasons : LegalModel (List BillRightLossReason) :=
  ⟨.literal restitutionText "超过时效和记载欠缺是两条独立失权路径。"
    "均须核实对同一被请求人实际失权。", [.limitationExpired, .defectiveParticulars]⟩

@[legal_model] def lossReasonsMapping : EnumerationMapping lossReasons :=
  .ofAtoms [("超过票据权利时效", .limitationExpired), ("票据记载事项欠缺", .defectiveParticulars)]

@[legal_model] def targets : LegalModel (List RestitutionTargetRole) :=
  ⟨.literal restitutionText "被请求人限出票人或承兑人。"
    "兼具不同身份时须按本次具体请求的身份核实。", [.drawer, .acceptor]⟩

@[legal_model] def targetsMapping : EnumerationMapping targets :=
  .ofAtoms [("出票人", .drawer), ("承兑人", .acceptor)]

attribute [legal_auxiliary "仅作为第 18 条列举对象之外的前手对照，不授予请求权"]
  RestitutionTargetRole.otherPriorParty

/-- 布尔位明示引文中的条件是否满足。未满足时列出对应的拒绝原因。 -/
@[legal_model] def restitutionChecks : LegalModel (List (Bool × RestitutionOutcome)) :=
  ⟨.literal restitutionText "核对失权、失权事由、未付数额和请求对象。"
    "假表示不满足对应引文所列要件。真表示全部要件满足，以未付一分为例。",
    [(false, .billRightStillActive), (false, .noStatutoryLossReason), (false, .noUnpaidAmount),
      (false, .ineligibleTarget), (true, .civilRestitutionClaim 1)]⟩

@[legal_model] def restitutionChecksMapping : EnumerationMapping restitutionChecks :=
  .ofAtoms [("丧失票据权利", (false, .billRightStillActive)),
    ("因超过票据权利时效或者因票据记载事项欠缺", (false, .noStatutoryLossReason)),
    ("未支付的票据金额", (false, .noUnpaidAmount)),
    ("出票人或者承兑人", (false, .ineligibleTarget)),
    ("返还其与未支付的票据金额相当的利益", (true, .civilRestitutionClaim 1))]

@[legal_model] def legacyPeriodModel : LegalModel (BillLimitationInput → Option BillLimitationStatus) :=
  ⟨{ periodStates.reading with
       conclusion := "日序号近似计算下，起算日不计入，超过末日才判时效消灭。"
       scopeNote := "历史算例对照专用。公历及休假日顺延另见精确期间模型。"
       externalFacts := ["所选权利类别、起算日和行使日，未发生中断。"] },
    evalBillLimitation⟩

@[legal_model] def limitationTargetModel :
    LegalModel (BillRightCategory → RestitutionTargetRole → Bool) :=
  ⟨{ source := restitutionText, methods := [.literal, .systematic]
     conclusion := "对前手的追索和再追索期限均不能确定对出票人或承兑人的失权。支票只核出票人。"
     scopeNote := "第 17 条第 1 款第 1 项核已查明的出票人或承兑人。本票由出票人付款，见票即付本身不足以推定承兑事实。"
     supporting := [
       .related rightPeriodsText "分主体和起算事由核定期限。",
       .authoritative priorRecourseText "追索、再追索的前手不含出票人。",
       .related (.inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 40) "3"
         "见票即付的汇票无需提示承兑。") "见票即付事实本身不能证明有承兑人。",
       .related (.inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 73) "1"
         "本票是出票人签发的，承诺自己在见票时无条件支付确定的金额给收款人或者持票人的票据。")
         "本票由出票人承诺自己付款。"]
     externalFacts := ["同一票据、实际被请求人身份、该人对应的起算和中断事实。"] },
   limitationReachesTarget⟩

@[legal_model] def legacyLifecycleModel :
    LegalModel (BillLimitationInput → Option Nat → Nat → RestitutionTargetRole → Bool →
      Option (BillLimitationStatus × RestitutionOutcome)) :=
  ⟨{ limitationTargetModel.reading with
       conclusion := "所选权利对该人已过期，或已确认因记载欠缺对该人失权，方核未支付金额。"
       scopeNote := "日数近似对照。类别错配且无独立失权事由时不判断该人是否负返还义务。"
       externalFacts := limitationTargetModel.reading.externalFacts ++
         ["票面金额、已支付金额，是否因记载欠缺对该人失权。"] },
    evalBillLifecycle⟩

/-- 联动模型的主法源、对本票和见票即付汇票的范围说明，以及司法解释的前手限定。
    两个第 17 条分属不同文件，须同时核对法源、版次、条号与款号。 -/
theorem art18_target_sources :
    (legacyLifecycleModel.reading.source :: legacyLifecycleModel.supporting).map (·.provision) =
      [⟨.registered "cn_03_009", "2004-08-28", .ordinary 18, "1"⟩,
       ⟨.registered "cn_03_009", "2004-08-28", .ordinary 17, "1"⟩,
       ⟨.pending "spc-bill-disputes-2020" "最高人民法院关于审理票据纠纷案件若干问题的规定",
         "2021-01-01", .ordinary 17, "1"⟩,
       ⟨.registered "cn_03_009", "2004-08-28", .ordinary 40, "3"⟩,
       ⟨.registered "cn_03_009", "2004-08-28", .ordinary 73, "1"⟩] := by
  decide +kernel

/-! ## 四、全称定理、守恒定理与具体算例（第 17–18 条） -/

/-- 第 17 条五类期间与三种被请求人的对应。角色是同一票据上已查明的身份。
    对见票即付汇票，只有另已查明承兑人时才可输入该角色。本票没有这一身份。 -/
theorem legacy_target_iff (category : BillRightCategory) (role : RestitutionTargetRole) :
    limitationReachesTarget category role = true ↔
      (role = .drawer ∧ (category = .drawerOrAcceptorMaturity ∨
        category = .sightDraftOrNoteIssue ∨ category = .checkDrawerIssue)) ∨
      (role = .acceptor ∧ (category = .drawerOrAcceptorMaturity ∨
        category = .sightDraftOrNoteIssue)) := by
  cases category <;> cases role <;> decide +kernel

/-- 所选期限与该人不符，也未确认因记载欠缺对其失权。
    不能从另一项权利的时效推出该人的返还义务。 -/
theorem legacy_unrelated (lim : BillLimitationInput) (role : RestitutionTargetRole)
    (hrole : role = .drawer ∨ role = .acceptor)
    (hm : limitationReachesTarget lim.category role = false)
    (face : Option Nat) (paid : Nat) :
    evalBillLifecycle lim face paid role false = none := by
  rcases hrole with rfl | rfl <;> cases h : evalBillLimitation lim <;>
    simp [evalBillLifecycle, h, hm]

/-- 对前手的两种期间都不能证明对出票人、承兑人失权，覆盖起算日未知和任意日序。 -/
theorem legacy_prior_periods (start exercise face : Option Nat) (paid : Nat)
    (role : RestitutionTargetRole) (hr : role = .drawer ∨ role = .acceptor) :
    evalBillLifecycle ⟨.recourseAgainstPrior, start, exercise⟩ face paid role false = none ∧
    evalBillLifecycle ⟨.reRecourseAgainstPrior, start, exercise⟩ face paid role false = none := by
  constructor <;> apply legacy_unrelated _ _ hr <;> rcases hr with rfl | rfl <;> rfl

/-- 原入口联动计算的缺项。不得把缺失的日期或金额静默换算为零。 -/
theorem legacy_absent (lim : BillLimitationInput) (face : Option Nat) (paid : Nat)
    (role : RestitutionTargetRole) (defect : Bool)
    (h : lim.startDay = none ∨ lim.exerciseDay = none ∨ face = none) :
    evalBillLifecycle lim face paid role defect = none := by
  rcases h with h | h | rfl
  · simp [evalBillLifecycle, evalBillLimitation, h]
  · cases hs : lim.startDay <;> simp [evalBillLifecycle, evalBillLimitation, hs, h]
  · cases he : evalBillLimitation lim <;> simp [evalBillLifecycle, he, evalRestitutionClaim]

/-- 一项期间已有结果时，返还请求的全部条件。记载欠缺位表示已因该事由对该人失权。
    覆盖未付、付清、超付及三种时效状态。 -/
theorem legacy_claim_iff {lim : BillLimitationInput} {state : BillLimitationStatus}
    (hstate : evalBillLimitation lim = some state)
    (face paid amount : Nat) (role : RestitutionTargetRole) (defect : Bool) :
    evalBillLifecycle lim (some face) paid role defect =
      some (state, .civilRestitutionClaim amount) ↔
      (role = .drawer ∨ role = .acceptor) ∧
      (defect = true ∨
        (limitationReachesTarget lim.category role = true ∧ state = .extinguishedByLimitation)) ∧
      paid < face ∧ amount = face - paid := by
  by_cases h : paid < face
  · have hn := Nat.ne_of_gt (Nat.sub_pos_of_lt h)
    cases role <;> cases defect <;> cases state <;>
      simp [evalBillLifecycle, hstate, evalRestitutionClaim, unpaidBillAmountFen, h, hn, beq_iff_eq]
    all_goals first | exact eq_comm | exact fun _ => eq_comm
  · have hz := Nat.sub_eq_zero_of_le (Nat.le_of_not_gt h)
    cases role <;> cases defect <;> cases state <;>
      simp [evalBillLifecycle, hstate, evalRestitutionClaim, unpaidBillAmountFen, h, hz]
    all_goals split <;> simp_all

/-- 同日拒付和到期。第 181 日追索日数已过，对出票人仍在两年近似期内。
    第 730 日与第 731 日分列，使用相同未付余额。 -/
theorem legacy_respondent_example :
    let right := fun category d => evalBillLifecycle ⟨category, some 0, some d⟩
      (some 10000) 4000 .drawer false
    evalBillLimitation ⟨.recourseAgainstPrior, some 0, some 181⟩ =
      some .extinguishedByLimitation ∧
    right .recourseAgainstPrior 181 = none ∧
    right .drawerOrAcceptorMaturity 181 = some (.activeWithinPeriod, .billRightStillActive) ∧
    right .drawerOrAcceptorMaturity 730 = some (.activeWithinPeriod, .billRightStillActive) ∧
    right .drawerOrAcceptorMaturity 731 =
      some (.extinguishedByLimitation, .civilRestitutionClaim 6000) := by decide

/-- 同一前手期间无法补证出票人失权。另有记载欠缺导致对该人失权时才另核。
    已付清和其他前手仍被排除。 -/
theorem legacy_independent_loss :
    let examine := evalBillLifecycle ⟨.reRecourseAgainstPrior, some 0, some 91⟩ (some 10000)
    examine 4000 .drawer false = none ∧
    examine 4000 .drawer true = some (.extinguishedByLimitation, .civilRestitutionClaim 6000) ∧
    examine 10000 .drawer true = some (.extinguishedByLimitation, .noUnpaidAmount) ∧
    examine 4000 .otherPriorParty true = some (.extinguishedByLimitation, .ineligibleTarget) := by decide

/-- 第 17 条：四项五档法定情形总数守恒为 5，且月数与平年整日近似严格对应。 -/
theorem art17_five_categories_months_and_days :
    allBillRightCategories.length = 5 ∧
    limitationMonths .drawerOrAcceptorMaturity = 24 ∧
    limitationMonths .sightDraftOrNoteIssue = 24 ∧
    limitationMonths .checkDrawerIssue = 6 ∧
    limitationMonths .recourseAgainstPrior = 6 ∧
    limitationMonths .reRecourseAgainstPrior = 3 ∧
    limitationDaysApprox .drawerOrAcceptorMaturity = 730 ∧
    limitationDaysApprox .sightDraftOrNoteIssue = 730 ∧
    limitationDaysApprox .checkDrawerIssue = 180 ∧
    limitationDaysApprox .recourseAgainstPrior = 180 ∧
    limitationDaysApprox .reRecourseAgainstPrior = 90 := by
  decide

/-- 第 17 条：五档票据权利时效对应三种时长（2 年 > 6 个月 > 3 个月）。 -/
theorem art17_limitation_hierarchy :
    limitationMonths .reRecourseAgainstPrior < limitationMonths .recourseAgainstPrior ∧
    limitationMonths .recourseAgainstPrior = limitationMonths .checkDrawerIssue ∧
    limitationMonths .checkDrawerIssue < limitationMonths .sightDraftOrNoteIssue ∧
    limitationMonths .sightDraftOrNoteIssue = limitationMonths .drawerOrAcceptorMaturity ∧
    limitationDaysApprox .reRecourseAgainstPrior < limitationDaysApprox .recourseAgainstPrior ∧
    limitationDaysApprox .checkDrawerIssue < limitationDaysApprox .drawerOrAcceptorMaturity := by
  decide

/-- 第 17 条：起算日缺失（`none`）时返回 `none`，不静默归零。 -/
theorem art17_missing_start_returns_none (cat : BillRightCategory) (ex : Option Nat) :
    evalBillLimitation { category := cat, startDay := none, exerciseDay := ex } = none := by
  rfl

/-- 第 17 条：行使日缺失（`none`）时返回 `none`，不静默归零。 -/
theorem art17_missing_exercise_returns_none (cat : BillRightCategory) (s : Nat) :
    evalBillLimitation { category := cat, startDay := some s, exerciseDay := none } = none := by
  rfl

/-- 第 17 条：依期间次日起算规则，起算日当日不计入期间，状态为尚未进入期间。 -/
theorem art17_start_day_excluded (cat : BillRightCategory) (s : Nat) :
    evalBillLimitation { category := cat, startDay := some s, exerciseDay := some s } =
      some .notYetStarted := by
  simp [evalBillLimitation]

/-- 第 17 条：起算次日（`s + 1`）对全部五类票据权利均落入有效期间内。 -/
theorem art17_next_day_timely (cat : BillRightCategory) (s : Nat) :
    evalBillLimitation { category := cat, startDay := some s, exerciseDay := some (s + 1) } =
      some .activeWithinPeriod := by
  cases cat <;> simp [evalBillLimitation, limitationDaysApprox] <;> omega

/-- 第 17 条：届满当日（`s + span`）行使权利仍属有效。 -/
theorem art17_expiry_day_timely (cat : BillRightCategory) (s : Nat) :
    evalBillLimitation
      { category := cat, startDay := some s, exerciseDay := some (s + limitationDaysApprox cat) } =
      some .activeWithinPeriod := by
  cases cat <;> simp [evalBillLimitation, limitationDaysApprox]

/-- 第 17 条：届满次日（`s + span + 1`）起票据权利因超过法定期限而消灭。 -/
theorem art17_after_expiry_extinguished (cat : BillRightCategory) (s : Nat) :
    evalBillLimitation
      { category := cat, startDay := some s, exerciseDay := some (s + limitationDaysApprox cat + 1) } =
      some .extinguishedByLimitation := by
  cases cat <;> simp [evalBillLimitation, limitationDaysApprox] <;> omega

/-- 第 17 条：任意落入 `(s, s + span]` 的行使日均判定有效，任意 `d > s + span` 均判定消灭。 -/
theorem art17_period_partition (cat : BillRightCategory) (s d : Nat) :
    (s < d ∧ d ≤ s + limitationDaysApprox cat →
      evalBillLimitation { category := cat, startDay := some s, exerciseDay := some d } =
        some .activeWithinPeriod) ∧
    (s + limitationDaysApprox cat < d →
      evalBillLimitation { category := cat, startDay := some s, exerciseDay := some d } =
        some .extinguishedByLimitation) := by
  constructor
  · intro h
    have h1 : ¬ d ≤ s := by omega
    have h2 : d ≤ s + limitationDaysApprox cat := h.2
    simp [evalBillLimitation, h1, h2]
  · intro h
    have h1 : ¬ d ≤ s := by
      cases cat <;> simp [limitationDaysApprox] at h ⊢ <;> omega
    have h2 : ¬ d ≤ s + limitationDaysApprox cat := by omega
    simp [evalBillLimitation, h1, h2]

/-- 第 18 条金额守恒：已支付票据金额不超过票面金额时，已支付与未支付金额之和恒等于票面金额。 -/
theorem art18_payment_conservation (face paid : Nat) (h : paid ≤ face) :
    paid + unpaidBillAmountFen face paid = face := by
  simp [unpaidBillAmountFen]
  omega

/-- 第 18 条：票面金额缺失（`none`）时返回 `none`，不静默归零。 -/
theorem art18_missing_face_returns_none (paid : Nat) (role : RestitutionTargetRole)
    (reason : Option BillRightLossReason) (active : Bool) :
    evalRestitutionClaim
      { faceAmountFen := none, paidAmountFen := paid, targetRole := role
      , lossReason := reason, billRightStillActive := active } = none := by
  rfl

/-- 第 18 条：票据权利仍在时效内有效时，不触发第 18 条民事利益返还请求权。 -/
theorem art18_active_bill_right_no_restitution (face paid : Nat) (role : RestitutionTargetRole)
    (reason : Option BillRightLossReason) :
    evalRestitutionClaim
      { faceAmountFen := some face, paidAmountFen := paid, targetRole := role
      , lossReason := reason, billRightStillActive := true } = some .billRightStillActive := by
  rfl

/-- 第 18 条：因超过票据权利时效丧失权利且存在未支付金额时，对出票人或承兑人成立利益返还请求权。 -/
theorem art18_expired_right_triggers_restitution (face paid : Nat) (h : paid < face)
    (role : RestitutionTargetRole) (hrole : role = .drawer ∨ role = .acceptor) :
    evalRestitutionClaim
      { faceAmountFen := some face, paidAmountFen := paid, targetRole := role
      , lossReason := some .limitationExpired, billRightStillActive := false } =
      some (.civilRestitutionClaim (face - paid)) := by
  rcases hrole with rfl | rfl <;>
    simp [evalRestitutionClaim, unpaidBillAmountFen] <;>
    omega

/-- 第 18 条：因票据记载事项欠缺丧失权利且存在未支付金额时，对出票人或承兑人同样成立利益返还请求权。 -/
theorem art18_defective_record_triggers_restitution (face paid : Nat) (h : paid < face)
    (role : RestitutionTargetRole) (hrole : role = .drawer ∨ role = .acceptor) :
    evalRestitutionClaim
      { faceAmountFen := some face, paidAmountFen := paid, targetRole := role
      , lossReason := some .defectiveParticulars, billRightStillActive := false } =
      some (.civilRestitutionClaim (face - paid)) := by
  rcases hrole with rfl | rfl <;>
    simp [evalRestitutionClaim, unpaidBillAmountFen] <;>
    omega

/-- 第 18 条：票据金额已全额支付时，无未支付票据金额，不成立利益返还请求权。 -/
theorem art18_fully_paid_no_restitution (face paid : Nat) (h : face ≤ paid)
    (role : RestitutionTargetRole) (hrole : role = .drawer ∨ role = .acceptor)
    (reason : BillRightLossReason) :
    evalRestitutionClaim
      { faceAmountFen := some face, paidAmountFen := paid, targetRole := role
      , lossReason := some reason, billRightStillActive := false } =
      some .noUnpaidAmount := by
  rcases hrole with rfl | rfl <;>
    simp [evalRestitutionClaim, unpaidBillAmountFen] <;>
    omega

/-- 第 18 条：被请求人既非出票人亦非承兑人时，不负第 18 条利益返还义务。 -/
theorem art18_non_drawer_acceptor_no_restitution (face paid : Nat) (reason : BillRightLossReason) :
    evalRestitutionClaim
      { faceAmountFen := some face, paidAmountFen := paid, targetRole := .otherPriorParty
      , lossReason := some reason, billRightStillActive := false } =
      some .ineligibleTarget := by
  rfl

/-- 第 17 条具体算例：起算日为第 100 日时，汇票 2 年（730 日）、支票 6 个月（180 日）、
再追索权 3 个月（90 日）的起算当日、起算次日、届满当日与届满次日及缺失分支完整核验。 -/
theorem art17_five_categories_concrete :
    evalBillLimitation { category := .drawerOrAcceptorMaturity, startDay := some 100, exerciseDay := some 100 } =
      some .notYetStarted ∧
    evalBillLimitation { category := .drawerOrAcceptorMaturity, startDay := some 100, exerciseDay := some 101 } =
      some .activeWithinPeriod ∧
    evalBillLimitation { category := .drawerOrAcceptorMaturity, startDay := some 100, exerciseDay := some 830 } =
      some .activeWithinPeriod ∧
    evalBillLimitation { category := .drawerOrAcceptorMaturity, startDay := some 100, exerciseDay := some 831 } =
      some .extinguishedByLimitation ∧
    evalBillLimitation { category := .checkDrawerIssue, startDay := some 100, exerciseDay := some 280 } =
      some .activeWithinPeriod ∧
    evalBillLimitation { category := .checkDrawerIssue, startDay := some 100, exerciseDay := some 281 } =
      some .extinguishedByLimitation ∧
    evalBillLimitation { category := .reRecourseAgainstPrior, startDay := some 100, exerciseDay := some 190 } =
      some .activeWithinPeriod ∧
    evalBillLimitation { category := .reRecourseAgainstPrior, startDay := some 100, exerciseDay := some 191 } =
      some .extinguishedByLimitation ∧
    evalBillLimitation { category := .recourseAgainstPrior, startDay := none, exerciseDay := some 200 } =
      none := by
  decide

/-- 第 17–18 条联动具体算例：票面 100,000 元（10,000,000 分）已付 40,000 元的汇票，
第 830 日仍在时效内不触发第 18 条，第 831 日超过时效后对承兑人成立 60,000 元（6,000,000 分）利益返还请求权，
而对非出票人非承兑人的前手不成立。 -/
theorem art18_restitution_concrete :
    evalBillLifecycle
      { category := .drawerOrAcceptorMaturity, startDay := some 100, exerciseDay := some 830 }
      (some 10000000) 4000000 .acceptor false =
      some (.activeWithinPeriod, .billRightStillActive) ∧
    evalBillLifecycle
      { category := .drawerOrAcceptorMaturity, startDay := some 100, exerciseDay := some 831 }
      (some 10000000) 4000000 .acceptor false =
      some (.extinguishedByLimitation, .civilRestitutionClaim 6000000) ∧
    evalBillLifecycle
      { category := .drawerOrAcceptorMaturity, startDay := some 100, exerciseDay := some 831 }
      (some 10000000) 4000000 .otherPriorParty false =
      some (.extinguishedByLimitation, .ineligibleTarget) ∧
    evalBillLifecycle
      { category := .drawerOrAcceptorMaturity, startDay := some 100, exerciseDay := some 831 }
      (some 10000000) 10000000 .drawer false =
      some (.extinguishedByLimitation, .noUnpaidAmount) := by
  decide

/-- Main.lean 演示输出入口：展示《票据法》第 17–18 条票据权利时效与利益返还算例。 -/
@[legal_auxiliary "终端输出历史算例，不产生独立的法律判断"] def demoOutput : IO Unit := do
  let day830 := evalBillLifecycle
    { category := .drawerOrAcceptorMaturity, startDay := some 100, exerciseDay := some 830 }
    (some 10000000) 4000000 .acceptor false
  let day831 := evalBillLifecycle
    { category := .drawerOrAcceptorMaturity, startDay := some 100, exerciseDay := some 831 }
    (some 10000000) 4000000 .acceptor false
  IO.println ""
  IO.println "《票据法》第17-18条票据权利时效与利益返还请求权"
  IO.println s!"    - 四项五档法定情形数: {allBillRightCategories.length}"
  IO.println s!"    - 到期第100日汇票第830日(届满当日): {repr day830}"
  IO.println s!"    - 到期第100日汇票第831日(届满次日衔接第18条): {repr day831}"

end CnLaw.Semantics.BillLimitationPeriods
