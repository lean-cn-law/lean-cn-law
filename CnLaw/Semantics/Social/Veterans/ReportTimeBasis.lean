import CnLaw.Kernel.LegalModel.Attributes

/-!
# 《退役军人保障法》第 14 条与《退役军人安置条例》第 51 条：报到「规定时间」的三档基准

- 《退役军人保障法》（2021-01-01 施行，全国骨架 `cn_06_026`）第 14 条：退役军人应当在**规定时间**内，
  持军队出具的退役证明到安置地人民政府退役军人工作主管部门报到。
- 《退役军人安置条例》（2024-09-01 施行）第 51 条第 1 款：以转业、逐月领取退役金、复员方式安置的退役军官，
  由主管部门**发出接收安置报到通知**，所在部队应当及时办理手续并**督促按时报到**。
- 同条第 2 款：以逐月领取退役金、安排工作、供养方式安置的军士和义务兵，应当**按照规定时间**报到；
  自主就业的军士和义务兵，自**被批准退出现役之日**起 30 日内报到。
- 同款后句：无正当理由不按照规定时间报到**超过 30 日**的，视为放弃安置待遇。

本模块核验该组条文的结构：对军官与「按照规定时间」的两类人，条文本身没有给出日数，报到期限的基准完全落在外部文件上；
而三十日宽限只挂在「不按照规定时间报到」之后，因此失权时点取决于外部基准，不是一个可由本法或本条例单独算出的日期。

边界：不判断主管部门实际如何确定通知日或规定时间，不判断「正当理由」是否成立，
也不判断外部文件对各类安置方式的具体日数。日期以同一时基的整数日序号表示。
-/

namespace CnLaw.Semantics.Social.Veterans.ReportTimeBasis

open CnLaw CnLaw.Interpretation

@[legal_source] def art14 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_026", "2021-01-01", ArticleId.ordinary 14, "1"⟩
  quotation := "退役军人应当在规定时间内，持军队出具的退役证明到安置地人民政府退役军人工作主管部门报到。"

@[legal_source] def reg51 : LawSource.SourceText where
  provision := ⟨.pending "行政法规/退役军人安置条例" "退役军人安置条例", "2024-09-01", ArticleId.ordinary 51, "2"⟩
  quotation := "以逐月领取退役金、安排工作、供养方式安置的退役军士和以安排工作、供养方式安置的退役义务兵，应当按照规定时间到安置地人民政府退役军人工作主管部门报到；自主就业的退役军士和义务兵，应当自被批准退出现役之日起30日内，到安置地人民政府退役军人工作主管部门报到。无正当理由不按照规定时间报到超过30日的，视为放弃安置待遇。"

/-! ## 一、三档报到基准 -/

/-- 报到期限。`selfEmployed` 为自主就业一档，条例直接给出批准退出现役之日起三十日；
其余三档由外部文件确定基准日与日数，本模块以「外部核定的基准日与日数」输入，不猜测其内容。 -/
@[legal_model] def reportDeadline (selfEmployed : Bool) (approvalDay externalBasisDay externalDays : Nat) : Nat :=
  if selfEmployed then approvalDay + 30 else externalBasisDay + externalDays

@[legal_model] def reportModel : LegalModel (Bool → Nat → Nat → Nat → Nat) :=
  ⟨{ source := reg51
     methods := [.literal]
     supporting := [⟨art14, .relatedProvision, "退役军人应当在规定时间内报到，条文未给日数。"⟩]
     conclusion := "自主就业一档自批准退出现役之日起三十日；其余三档的基准日与日数均由外部规定时间确定。"
     scopeNote := "只核对三档基准的来源，不判断外部文件对各类安置方式的具体日数。"
     externalFacts := ["安置方式、批准退出现役之日、外部核定的基准日与日数。"] },
   reportDeadline⟩

/-- 自主就业一档的期限不依赖外部日数。防误报；不作为缺陷入库；待法学复核。 -/
theorem self_employed_fixed (approvalDay basis externalDays : Nat) :
    reportDeadline true approvalDay basis externalDays = approvalDay + 30 := by
  unfold reportDeadline
  rfl

/-- 其余三档的期限完全由外部基准与日数决定，条例本身不提供日数。
防误报；不作为缺陷入库；待法学复核。 -/
theorem other_tiers_fully_external (approvalDay basis externalDays : Nat) :
    reportDeadline false approvalDay basis externalDays = basis + externalDays := by
  unfold reportDeadline
  rfl

/-! ## 二、三十日宽限挂在外部基准之后 -/

/-- 失权时点：报到期限届满后再三十日。 -/
@[legal_model] def waiverDay (selfEmployed : Bool) (approvalDay basis externalDays : Nat) : Nat :=
  reportDeadline selfEmployed approvalDay basis externalDays + 30

@[legal_model] def waiverModel : LegalModel (Bool → Nat → Nat → Nat → Nat) :=
  ⟨{ source := reg51
     methods := [.literal]
     conclusion := "无正当理由不按照规定时间报到超过三十日的，视为放弃安置待遇；失权时点为报到期限届满后三十日。"
     scopeNote := "只核对三十日宽限的挂靠位置，不判断正当理由是否成立。"
     externalFacts := ["报到期限届满日、是否存在正当理由。"] },
   waiverDay⟩

/-- 失权时点随外部基准线性平移：外部基准每晚一日，失权时点也晚一日。
防误报；不作为缺陷入库；待法学复核。 -/
theorem waiver_shifts_with_external_basis (approvalDay basis externalDays offset : Nat) :
    waiverDay false approvalDay (basis + offset) externalDays =
      waiverDay false approvalDay basis externalDays + offset := by
  unfold waiverDay reportDeadline
  simp
  omega

/-- 三十日宽限恒晚于报到期限本身，不会被吞掉。防误报；不作为缺陷入库；待法学复核。 -/
theorem waiver_after_deadline (p : Bool) (a b d : Nat) :
    reportDeadline p a b d < waiverDay p a b d := by
  unfold waiverDay
  omega

/-- 同一条文内，自主就业一档的失权时点可算，其余三档不可单独算出。
防误报；不作为缺陷入库；待法学复核。 -/
theorem computable_only_for_self_employed :
    waiverDay true 0 0 0 = 60 ∧
      ∀ basis days : Nat, waiverDay false 0 basis days = basis + days + 30 := by
  refine ⟨by decide, ?_⟩
  intro basis days
  unfold waiverDay reportDeadline
  simp

end CnLaw.Semantics.Social.Veterans.ReportTimeBasis
