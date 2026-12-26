import CnLaw.Kernel.LegalModel.Attributes

/-!
# 《行政复议法》第 30、32 条：经原机关提交时审查期无法起算

《中华人民共和国行政复议法》（2023-09-01 修订，2024-01-01 施行），全国骨架 `cn_04_036`。

- 第 30 条第 1 款：行政复议机关收到申请后应当在**五日**内审查；第 3 款：审查期限届满未作出不予受理决定的，
  **审查期限届满之日起视为受理**。
- 第 32 条：对当场作出或者依据电子技术监控设备记录的违法事实作出的行政处罚决定不服申请复议的，**可以**通过作出处罚决定的行政机关提交申请。
  行政机关收到后应当**及时处理**；**认为需要维持**处罚决定的，应当自收到申请之日起**五日**内转送复议机关。

本模块核验该渠道的两处结构：

1. 五日的转送期限只挂在「认为需要维持」一个分支上；不认为需要维持时，条文只写「及时处理」，没有日数；
2. 复议机关的五日审查期自「收到申请」起算，而经原机关提交时申请何时到达复议机关取决于原机关；
   在不认为需要维持的分支上，条文既未要求转送，也未规定其他去向，审查期因此无法起算，第 30 条第 3 款的视为受理也随之不触发。

边界：不判断原机关实际如何「及时处理」，不判断个案是否属于当场作出或者电子技术监控设备记录的情形，
也不判断当事人是否必须走该渠道（条文用「可以」）。日期以同一时基的整数日序号表示。
-/

namespace CnLaw.Semantics.Reconsideration.DecisionAgencyChannel

open CnLaw CnLaw.Interpretation

@[legal_source] def art30 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_036", "2024-01-01", ArticleId.ordinary 30, "1"⟩
  quotation := "行政复议机关收到行政复议申请后，应当在五日内进行审查。"

@[legal_source] def art32 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_036", "2024-01-01", ArticleId.ordinary 32, "1"⟩
  quotation := "对当场作出或者依据电子技术监控设备记录的违法事实作出的行政处罚决定不服申请行政复议的，可以通过作出行政处罚决定的行政机关提交行政复议申请。行政机关收到行政复议申请后，应当及时处理；认为需要维持行政处罚决定的，应当自收到行政复议申请之日起五日内转送行政复议机关。"

/-! ## 一、转送义务只挂在「认为需要维持」分支 -/

/-- 第 32 条的转送期限：自收到申请之日起五日。 -/
@[legal_model] def transferDue (receivedDay : Nat) : Nat :=
  receivedDay + 5

/-- 第 32 条的处理义务。`uphold` 为原机关认为需要维持；只有该分支有五日转送期限，
其余分支只受「及时处理」约束，条文未给日数。 -/
@[legal_model] def handlingWithinText (uphold : Bool) (receivedDay handledDay : Nat) : Bool :=
  !uphold || decide (handledDay ≤ transferDue receivedDay)

@[legal_model] def art32Model : LegalModel (Bool → Nat → Nat → Bool) :=
  ⟨{ source := art32
     methods := [.literal]
     conclusion := "认为需要维持时应当在收到申请之日起五日内转送复议机关；不认为需要维持时只有「及时处理」，条文未给日数。"
     scopeNote := "只核对转送期限挂在哪一分支，不判断原机关实际如何处理，也不判断当事人是否选择该渠道。"
     externalFacts := ["原机关收到申请的日期、原机关是否认为需要维持、实际处理日。"] },
   handlingWithinText⟩

/-- 不认为需要维持时，任何处理日都满足条文，没有日数可违反。防误报；不作为缺陷入库；待法学复核。 -/
theorem non_uphold_no_day_is_late (receivedDay handledDay : Nat) :
    handlingWithinText false receivedDay handledDay = true := by
  unfold handlingWithinText
  rfl

/-- 认为需要维持时，第六日起的处理即超出五日转送期限。防误报；不作为缺陷入库；待法学复核。 -/
theorem uphold_day_six_is_late (receivedDay handledDay : Nat)
    (h : transferDue receivedDay < handledDay) :
    handlingWithinText true receivedDay handledDay = false := by
  unfold handlingWithinText
  simp only [Bool.not_true, Bool.false_or]
  exact decide_eq_false (Nat.not_le.mpr h)

/-! ## 二、审查期无法起算 -/

/-- 复议机关收到申请的日期。`viaAgency` 为经原机关提交；经原机关提交且原机关不认为需要维持时，
条文未规定申请何时到达，返回 `none`。 -/
@[legal_model] def reviewArrival (viaAgency uphold : Bool) (filedDay transferredDay : Nat) : Option Nat :=
  if !viaAgency then some filedDay
  else if uphold then some transferredDay
  else none

@[legal_model] def arrivalModel : LegalModel (Bool → Bool → Nat → Nat → Option Nat) :=
  ⟨{ source := art32
     methods := [.literal, .systematic]
     supporting := [⟨art30, .relatedProvision, "复议机关的五日审查期自收到申请之日起算。"⟩]
     conclusion := "直接提交时复议机关在提交日收到；经原机关提交且认为需要维持时在转送日收到；不认为需要维持时条文未规定到达日。"
     scopeNote := "只核对到达日的三种情形，不判断「及时处理」的具体内容。"
     externalFacts := ["提交日、转送日、原机关是否认为需要维持。"] },
   reviewArrival⟩

/-- 第 30 条的审查期限：复议机关收到申请后五日。 -/
@[legal_model] def reviewDeadline (viaAgency uphold : Bool) (filedDay transferredDay : Nat) : Option Nat :=
  (reviewArrival viaAgency uphold filedDay transferredDay).map (· + 5)

@[legal_model] def reviewDeadlineModel : LegalModel (Bool → Bool → Nat → Nat → Option Nat) :=
  ⟨{ source := art30
     methods := [.literal]
     conclusion := "复议机关应当在收到申请后五日内审查，审查期自到达复议机关之日起算。"
     scopeNote := "只核对审查期的起算与长度，不涵盖第 3 款的视为受理在其他情形下的适用。"
     externalFacts := ["复议机关收到申请的日期。"] },
   reviewDeadline⟩

/-- 直接提交时审查期确定起算。防误报；不作为缺陷入库；待法学复核。 -/
theorem direct_clock_starts (filedDay transferredDay : Nat) :
    reviewDeadline false false filedDay transferredDay = some (filedDay + 5) := by
  unfold reviewDeadline reviewArrival
  rfl

/-- 经原机关提交且认为需要维持时，审查期自转送日起算。防误报；不作为缺陷入库；待法学复核。 -/
theorem uphold_clock_starts_at_transfer (filedDay transferredDay : Nat) :
    reviewDeadline true true filedDay transferredDay = some (transferredDay + 5) := by
  unfold reviewDeadline reviewArrival
  rfl

/-- 经原机关提交且不认为需要维持时，审查期没有起算点，第 30 条的五日期限与视为受理均不触发。
防误报；不作为缺陷入库；待法学复核。 -/
theorem non_uphold_clock_never_starts (filedDay transferredDay : Nat) :
    reviewDeadline true false filedDay transferredDay = none := by
  unfold reviewDeadline reviewArrival
  rfl

/-- 两条渠道的差别是结构性的：直接提交与认为需要维持都有确定期限，不认为需要维持时没有。
防误报；不作为缺陷入库；待法学复核。 -/
theorem channels_differ (filedDay transferredDay : Nat) :
    reviewDeadline false false filedDay transferredDay ≠
      reviewDeadline true false filedDay transferredDay := by
  rw [direct_clock_starts, non_uphold_clock_never_starts]
  exact Option.some_ne_none _

/-- 认为需要维持时，转送不得晚于收到后五日，故审查期届满日至多为提交日后十日。
防误报；不作为缺陷入库；待法学复核。 -/
theorem uphold_deadline_at_most_ten (filedDay transferredDay : Nat)
    (h : transferredDay ≤ transferDue filedDay) :
    reviewDeadline true true filedDay transferredDay = some (transferredDay + 5) ∧
      transferredDay + 5 ≤ filedDay + 10 := by
  refine ⟨uphold_clock_starts_at_transfer filedDay transferredDay, ?_⟩
  unfold transferDue at h
  omega

end CnLaw.Semantics.Reconsideration.DecisionAgencyChannel
