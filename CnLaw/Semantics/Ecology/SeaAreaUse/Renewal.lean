import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Shared.FixedFine

/-!
# 《中华人民共和国海域使用管理法》续期、期满及设施拆除
2001-10-27 通过，2002-01-01 施行。限适用本法通常规则的海域使用权。
第26条前两句区分申请时间与政府义务。第29条分别处理权利终止和拆除。
第45条、第47条对应不同违法事实，逐项求值。未处理提前收回、减免或数项处罚的合并。
-/

namespace CnLaw.Semantics.SeaAreaUse.Renewal
open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.Semantics.FixedFine

@[legal_source] def art26 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_013", "2002-01-01", ⟨26, 0⟩, "1"⟩
  quotation := "海域使用权期限届满，海域使用权人需要继续使用海域的，应当至迟于期限届满前二个月向原批准用海的人民政府申请续期。除根据公共利益或者国家安全需要收回海域使用权的外，原批准用海的人民政府应当批准续期。准予续期的，海域使用权人应当依法缴纳续期的海域使用金。"

/-- 只核已向原批准机关申请续期的日期，包括经审核机关提交的情形。缺日期不等于未申请。 -/
@[legal_model] def timely (expiry : Ymd) (filed : Option Ymd) : FactStatus :=
  match expiry.subMonthsClamped? 2, filed with
  | some cutoff, some day =>
    if day.valid then .ofBool (decide (day.toOrdinal ≤ cutoff.toOrdinal)) else .undetermined
  | _, _ => .undetermined

@[legal_model] def filingRule : LegalModel (Ymd → Option Ymd → FactStatus) :=
  ⟨{ source := art26
     methods := [.literal]
     conclusion := "从期满日倒推二个月，至迟包含临界日。"
     scopeNote := "限需要继续使用并向原批准机关申请的日期核对，不判断申请效力。"
     assumptions := ["公历对应日，目标月无对应日取月末。未处理节假日、收件时刻或特殊顺延。"]
     externalFacts := ["依法核定的期满日和提出申请日期。"] }, timely⟩

theorem timely_iff (expiry day : Ymd) :
    timely expiry (some day) = .established ↔
      ∃ cutoff, expiry.subMonthsClamped? 2 = some cutoff ∧
        day.valid = true ∧ day.toOrdinal ≤ cutoff.toOrdinal := by
  have h (b : Bool) : FactStatus.ofBool b = .established ↔ b = true := by cases b <;> decide
  cases hc : expiry.subMonthsClamped? 2 <;> cases hv : day.valid <;> simp [timely, hc, hv, h]

theorem missing_dates (expiry : Ymd) (day : Option Ymd) :
    timely expiry none = .undetermined ∧
    (expiry.subMonthsClamped? 2 = none → timely expiry day = .undetermined) ∧
    (∀ d, d.valid = false → timely expiry (some d) = .undetermined) := by
  cases h : expiry.subMonthsClamped? 2 <;> simp [timely, h]
  intro d hd
  simp [hd]

/-- 同为4月30日届满，二月末随闰年变化，次日均过本模型期限。 -/
theorem february_edges :
    timely ⟨2024,4,30⟩ (some ⟨2024,2,29⟩) = .established ∧
    timely ⟨2024,4,30⟩ (some ⟨2024,3,1⟩) = .negated ∧
    timely ⟨2025,4,30⟩ (some ⟨2025,2,28⟩) = .established ∧
    timely ⟨2025,4,30⟩ (some ⟨2025,3,1⟩) = .negated ∧
    timely ⟨2025,4,30⟩ (some ⟨2025,2,29⟩) = .undetermined := by decide

/-- 合成反例：距届满尚有61天也可能已晚，距届满只有59天也可能及时。
只计算两个日期间隔，不裁断地方规则的适用范围。 -/
theorem calendar_witnesses :
    timely ⟨2026,9,30⟩ (some ⟨2026,7,31⟩) = .negated ∧
    (⟨2026,9,30⟩ : Ymd).toOrdinal = (⟨2026,7,31⟩ : Ymd).toOrdinal + 61 ∧
    timely ⟨2023,3,31⟩ (some ⟨2023,1,31⟩) = .established ∧
    (⟨2023,3,31⟩ : Ymd).toOrdinal = (⟨2023,1,31⟩ : Ymd).toOrdinal + 59 := by decide

/-- 分别查是否根据公共利益、国家安全需要收回，不凭有相关事由即推定收回。 -/
@[legal_model] def mustApprove (application publicRecovery securityRecovery : FactStatus) :
    FactStatus :=
  application.and (publicRecovery.or securityRecovery).not

@[legal_model] def approvalRule : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art26
     methods := [.literal]
     conclusion := "有续期申请且未落入两项收回情形，原批准用海的人民政府有批准义务。"
     scopeNote := "只判断第二句的义务。未触发不代表应驳回，也不代表已经收回。"
     externalFacts := ["是否存在本条所指申请，包括迟交如何处理。两种收回情形分别核实。"] },
   mustApprove⟩

theorem must_approve_iff (a p s : FactStatus) :
    mustApprove a p s = .established ↔ a = .established ∧ p = .negated ∧ s = .negated := by
  cases a <;> cases p <;> cases s <;> decide

@[legal_source] def art29p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_013", "2002-01-01", ⟨29, 0⟩, "1"⟩
  quotation := "海域使用权期满，未申请续期或者申请续期未获批准的，海域使用权终止。"

/-- 只在确认申请后读取该申请的法律结果。未获批准须经核实，不能由缺少决定书推出。 -/
@[legal_model] def lapses (expired applied grantIfApplied : FactStatus) : FactStatus :=
  expired.and (match applied with
    | .negated => .established
    | .established => grantIfApplied.not
    | .undetermined => .undetermined)

@[legal_model] def lapseRule : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art29p1
     methods := [.literal, .systematic]
     supporting := [⟨art26, .relatedProvision, "第26条的应批准和准予续期须区分。"⟩]
     conclusion := "期满且未申请，或期满且申请未获批准，才由本款终止。"
     scopeNote := "限期满终止。批准义务不能替代批准的法律效果。"
     externalFacts := ["期满、是否申请、获批效力（包括沉默能否视为延续）。"] }, lapses⟩

theorem lapses_iff (e a g : FactStatus) :
    lapses e a g = .established ↔ e = .established ∧
      (a = .negated ∨ (a = .established ∧ g = .negated)) := by
  cases e <;> cases a <;> cases g <;> decide

theorem obligation_is_not_outcome :
    mustApprove .established .negated .negated = .established ∧
    lapses .established .established .undetermined = .undetermined ∧
    lapses .established .established .established = .negated ∧
    lapses .established .established .negated = .established := by decide

@[legal_source] def art29p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_013", "2002-01-01", ⟨29, 0⟩, "2"⟩
  quotation := "海域使用权终止后，原海域使用权人应当拆除可能造成海洋环境污染或者影响其他用海项目的用海设施和构筑物。"

/-- 每次核对一件用海设施或构筑物。两项风险符合一项即可。 -/
@[legal_model] def removal (terminated pollution otherProject : FactStatus) : FactStatus :=
  terminated.and (pollution.or otherProject)

@[legal_model] def removalRule : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art29p2
     methods := [.literal]
     conclusion := "原权利人只要面对本款任一风险，在权利终止后就有该项拆除义务。"
     scopeNote := "可能造成海洋环境污染或影响其他用海项目按并列风险理解。逐件核定。"
     externalFacts := ["权利是否终止、该件设施或构筑物的两项风险。"] }, removal⟩

theorem removal_iff (t p o : FactStatus) :
    removal t p o = .established ↔ t = .established ∧ (p = .established ∨ o = .established) := by
  cases t <;> cases p <;> cases o <;> decide

@[legal_source] def art45 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_013", "2002-01-01", ⟨45, 0⟩, "1"⟩
  quotation := "违反本法第二十六条规定，海域使用权期满，未办理有关手续仍继续使用海域的，责令限期办理，可以并处一万元以下的罚款；拒不办理的，以非法占用海域论处。"

/-- 前项是责令限期办理及可并罚的条件，后项是按非法占用论处的条件。 -/
@[legal_model] def continuedUse (breach26 expired missing continues refused : FactStatus) :
    FactStatus × FactStatus :=
  let initial := (breach26.and expired).and (missing.and continues)
  (initial, initial.and refused)

@[legal_model] def continuedRule : LegalModel (FactStatus → FactStatus → FactStatus →
    FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := art45
     methods := [.literal, .systematic]
     supporting := [⟨art26, .relatedProvision, "应查明针对权利人的第26条违法事实。"⟩]
     conclusion := "期满未办有关手续仍继续用海，须核第26条违法。拒不办理才进入后段。"
     scopeNote := "初次处理可并罚一万元以下。后段仅标记转致，不再计算第42条罚款。"
     externalFacts := ["第26条违法、期满、未办手续、继续使用及经责令后拒不办理。"] }, continuedUse⟩

theorem continued_iff (b e m c r : FactStatus) :
    ((continuedUse b e m c r).1 = .established ↔
      (b = .established ∧ e = .established) ∧ (m = .established ∧ c = .established)) ∧
    ((continuedUse b e m c r).2 = .established ↔
      ((continuedUse b e m c r).1 = .established ∧ r = .established)) := by
  simp only [continuedUse, FactStatus.and_eq_established_iff, iff_self, and_self]

@[legal_source] def art47 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_013", "2002-01-01", ⟨47, 0⟩, "1"⟩
  quotation := "违反本法第二十九条第二款规定，海域使用权终止，原海域使用权人不按规定拆除用海设施和构筑物的，责令限期拆除；逾期拒不拆除的，处五万元以下的罚款，并由县级以上人民政府海洋行政主管部门委托有关单位代为拆除，所需费用由原海域使用权人承担。"

/-- 三个分量依次为责令限期拆除、罚款及代拆费用负担的触发、拟罚金额符合本条。
逾期须针对已作出的拆除命令，另查拒不拆除，0 分表示省略普通罚款。 -/
@[legal_model] def enforcement (terminated pollution otherProject failed overdue refused : FactStatus)
    (fen : Nat) : FactStatus × FactStatus × FactStatus :=
  let order := (removal terminated pollution otherProject).and failed
  let sanction := order.and (overdue.and refused)
  (order, sanction, sanction.and (.ofBool (accepts (.band false 0 50000) fen)))

@[legal_model] def enforcementRule : LegalModel (FactStatus → FactStatus → FactStatus →
    FactStatus → FactStatus → FactStatus → Nat → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := art47
     methods := [.literal, .systematic]
     supporting := [⟨art29p2, .relatedProvision, "拆除义务须以第29条第2款为基础。"⟩]
     conclusion := "未按规定拆除触发限期命令，逾期且拒不拆除触发罚款和代拆，原权利人承担费用。"
     scopeNote := "普通罚款不得省略，至多五万元。未计算代拆实际费用和减免。"
     assumptions := ["金额单位为整数分，1 分是模型最小正数。"]
     externalFacts := ["终止及风险、原权利人不按规定拆除、责令期限经过、拒不拆除。"] }, enforcement⟩

theorem enforcement_iff (t p o f d r : FactStatus) (n : Nat) :
    ((enforcement t p o f d r n).1 = .established ↔
      (t = .established ∧ (p = .established ∨ o = .established)) ∧ f = .established) ∧
    ((enforcement t p o f d r n).2.1 = .established ↔
      (enforcement t p o f d r n).1 = .established ∧ d = .established ∧ r = .established) ∧
    ((enforcement t p o f d r n).2.2 = .established ↔
      (enforcement t p o f d r n).2.1 = .established ∧ 1 ≤ n ∧ n ≤ 5000000) := by
  have h (b : Bool) : FactStatus.ofBool b = .established ↔ b = true := by cases b <;> decide
  simp [enforcement, FactStatus.and_eq_established_iff, removal_iff, h, accepts_band]

/-- 期满终止路径中，没有继续用海也可能负有拆除义务及逾期拒拆责任。 -/
theorem lapse_to_enforcement (e a g p o f d r : FactStatus) (n : Nat) :
    (enforcement (lapses e a g) p o f d r n).2.1 = .established ↔
      (((e = .established ∧ (a = .negated ∨ (a = .established ∧ g = .negated))) ∧
        (p = .established ∨ o = .established)) ∧ f = .established) ∧
          d = .established ∧ r = .established := by
  rw [(enforcement_iff ..).2.1, (enforcement_iff ..).1, lapses_iff]

theorem liability_split (n : Nat) :
    (continuedUse .undetermined .established .established .negated .undetermined).1 = .negated ∧
    (enforcement (lapses .established .negated .undetermined) .negated .established
      .established .established .established n).2.1 = .established ∧
    (continuedUse .established .established .established .established .negated).1 = .established ∧
    (enforcement .established .negated .negated .negated .negated .negated n).1 =
      .negated := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem refusal_edges :
    let check := enforcement .established .negated .established .established .established
    (check .undetermined 1).2.1 = .undetermined ∧
    [0, 1, 5000000, 5000001].map (fun f => (check .established f).2.2) =
      [.negated, .established, .established, .negated] := by decide

end CnLaw.Semantics.SeaAreaUse.Renewal
