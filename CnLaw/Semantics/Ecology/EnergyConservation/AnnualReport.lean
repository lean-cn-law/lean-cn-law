import CnLaw.Kernel.Allocation
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.FixedFine

/-!
# 《中华人民共和国节约能源法》重点用能单位的年度报告

2018-10-26 第二次修正文本。第52条第2款先划定主体，第53条检查上一年度
报告的报送，第54条首句独立检查主管部门的审查义务，第82条区分责令与罚款。
一次查询限一个已识别的用能单位和一个已到报送期限的年度。总量已经折算为
吨标准煤，分数交叉相乘，不把临界值四舍五入。缺证与已经查明不成立分开。
-/

namespace CnLaw.Semantics.EnergyConservation.AnnualReport

open CnLaw CnLaw.Allocation CnLaw.Organization CnLaw.Semantics.FixedFine

@[legal_source] def art52i : LawSource.SourceText where
  provision := ⟨.registered "cn_07_011", "2018-10-26", ⟨52, 0⟩, "2"⟩
  quotation := "（一）年综合能源消费总量一万吨标准煤以上的用能单位；"

@[legal_source] def art52ii : LawSource.SourceText where
  provision := ⟨.registered "cn_07_011", "2018-10-26", ⟨52, 0⟩, "2"⟩
  quotation := "（二）国务院有关部门或者省、自治区、直辖市人民政府管理节能工作的部门指定的年综合能源消费总量五千吨以上不满一万吨标准煤的用能单位。"

/-- 总量按适用的年度及核算范围确定。两类有权机关的有效指定分别取证。 -/
@[legal_model] structure UserFacts where
  tonnes : Option ExactRat
  stateCouncilDepartment : FactStatus
  provincialEnergyDepartment : FactStatus

/-- 一万吨起独立入列，五千吨起至不足一万吨须有至少一项指定。 -/
@[legal_model] def keyUser (u : UserFacts) : FactStatus :=
  match u.tonnes with
  | none => .undetermined
  | some t =>
    if (ExactRat.ofNat 10000).le t then .established
    else if (ExactRat.ofNat 5000).le t then
      u.stateCouncilDepartment.or u.provincialEnergyDepartment
    else .negated

@[legal_model] def classification : LegalModel (UserFacts → FactStatus) :=
  ⟨{ source := art52i
     supporting := [⟨art52ii, .relatedProvision, "第二项补充有指定的五千吨以上、不满一万吨单位。"⟩]
     methods := [.literal, .systematic]
     conclusion := "两项数量区间不重叠。第二项的指定机关择一，第一项不要求指定。"
     scopeNote := "按本法判断，限已经确认的用能单位，不推断地方另定范围。"
     externalFacts := ["用能单位核算范围、适用年度的年综合能源消费总量及有权机关指定的效力。"] },
   keyUser⟩

/-- 两条路径各自的数量界限和证据要求。以分子与分母的整数倍描述边界。 -/
theorem keyUser_iff (u : UserFacts) :
    keyUser u = .established ↔ ∃ t, u.tonnes = some t ∧
      (10000 * t.den ≤ t.num ∨
       (5000 * t.den ≤ t.num ∧ t.num < 10000 * t.den ∧
        (u.stateCouncilDepartment = .established ∨ u.provincialEnergyDepartment = .established))) := by
  have h (a b : FactStatus) : a.or b = .established ↔
      a = .established ∨ b = .established := by cases a <;> cases b <;> decide
  cases he : u.tonnes with
  | none => simp [keyUser, he]
  | some t =>
    by_cases high : 10000 * t.den ≤ t.num
    · simp [keyUser, he, ExactRat.le, ExactRat.ofNat, high]
    · by_cases low : 5000 * t.den ≤ t.num <;>
        simp [keyUser, he, ExactRat.le, ExactRat.ofNat, high, low, Nat.lt_of_not_ge high, h]

/-- 证据不全仅在总量缺失或中段指定未定时影响结论。 -/
theorem classification_pending_iff (u : UserFacts) :
    keyUser u = .undetermined ↔ u.tonnes = none ∨
      ∃ t, u.tonnes = some t ∧ 5000 * t.den ≤ t.num ∧ t.num < 10000 * t.den ∧
        u.stateCouncilDepartment.or u.provincialEnergyDepartment = .undetermined := by
  cases he : u.tonnes with
  | none => simp [keyUser, he]
  | some t =>
    by_cases high : 10000 * t.den ≤ t.num
    · simp [keyUser, he, ExactRat.le, ExactRat.ofNat, high, Nat.not_lt.mpr high]
    · by_cases low : 5000 * t.den ≤ t.num <;>
        simp [keyUser, he, ExactRat.le, ExactRat.ofNat, high, low, Nat.lt_of_not_ge high]

/-- 只有半开区间内，新增一项有效指定才改变原先两项均否定时的分类。 -/
theorem designation_matters_iff (t : ExactRat) :
    keyUser ⟨some t, .negated, .negated⟩ ≠ keyUser ⟨some t, .negated, .established⟩ ↔
      5000 * t.den ≤ t.num ∧ t.num < 10000 * t.den := by
  simp [keyUser, ExactRat.le, ExactRat.ofNat, FactStatus.or]
  split <;> rename_i h
  · simp [Nat.not_lt.mpr h]
  · split <;> simp_all

/-- 例如 9999999/1000 与 19999998/2000 吨，同一总量换分母不改变分类。 -/
theorem equivalent_totals (t v : ExactRat) (h : t.eqv v) (a b : FactStatus) :
    keyUser ⟨some t, a, b⟩ = keyUser ⟨some v, a, b⟩ := by
  simp only [keyUser, ExactRat.le_of_eqv_right (a := ExactRat.ofNat 10000) h,
    ExactRat.le_of_eqv_right (a := ExactRat.ofNat 5000) h]

example :
    keyUser ⟨some ⟨4999999, 1000, by decide⟩, .established, .established⟩ = .negated ∧
    keyUser ⟨some (.ofNat 5000), .negated, .negated⟩ = .negated ∧
    keyUser ⟨some (.ofNat 5000), .undetermined, .negated⟩ = .undetermined ∧
    keyUser ⟨some (.ofNat 5000), .established, .undetermined⟩ = .established ∧
    keyUser ⟨some ⟨5000001, 1000, by decide⟩, .negated, .established⟩ = .established ∧
    keyUser ⟨some ⟨9999999, 1000, by decide⟩, .negated, .negated⟩ = .negated ∧
    keyUser ⟨some (.ofNat 10000), .undetermined, .undetermined⟩ = .established ∧
    keyUser ⟨some ⟨10000001, 1000, by decide⟩, .negated, .negated⟩ = .established ∧
    keyUser ⟨none, .established, .established⟩ = .undetermined := by decide

@[legal_source] def art53 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_011", "2018-10-26", ⟨53, 0⟩, "1"⟩
  quotation := "重点用能单位应当每年向管理节能工作的部门报送上年度的能源利用状况报告。能源利用状况包括能源消费情况、能源利用效率、节能目标完成情况和节能效益分析、节能措施等内容。"

/-- 报告是否已报送主管部门、所涉年度、报送时间及其他要求与内容失实分别查明。
年度为 none 表示缺证，未报送须另用 received 表示。 -/
@[legal_model] structure Filing where
  received : FactStatus
  coveredYear : Option Nat
  otherFilingRequirements : FactStatus
  falseContent : FactStatus

/-- 报告所涉年度须恰在报送年度之前一年。用加一检验，避免自然数截减。 -/
@[legal_model] def previousYear (year : Nat) : Option Nat → FactStatus
  | none => .undetermined
  | some covered => .ofBool (decide (covered + 1 = year))

/-- 第53条报送环节的违反。报告内容不实在第82条另行判断。 -/
@[legal_model] def filingBreach (u : UserFacts) (year : Nat) (r : Filing) : FactStatus :=
  (keyUser u).and (r.received.and
    ((previousYear year r.coveredYear).and r.otherFilingRequirements)).not

@[legal_model] def annualDuty :
    LegalModel ((Nat → Option Nat → FactStatus) × (UserFacts → Nat → Filing → FactStatus)) :=
  ⟨{ source := art53
     supporting := [⟨art52i, .relatedProvision, "重点用能单位第一项。"⟩,
       ⟨art52ii, .relatedProvision, "重点用能单位第二项。"⟩]
     methods := [.literal, .systematic]
     conclusion := "到期未报、报告年度错误或其他法定报送要求未满足，任一确定即足以认定报送环节违反。"
     scopeNote := "每次核一个到期年度的报送情况，不自行设定截止日，不把内容不实等同于未报。"
     externalFacts := ["主管部门收报、所涉年度、是否及时及符合包括法定内容完整性在内的其余报送要求。"] },
   (previousYear, filingBreach)⟩

theorem filingBreach_iff (u : UserFacts) (y : Nat) (r : Filing) :
    filingBreach u y r = .established ↔ keyUser u = .established ∧
      (r.received = .negated ∨ (∃ k, r.coveredYear = some k ∧ k + 1 ≠ y) ∨
       r.otherFilingRequirements = .negated) := by
  have bad (a b c : FactStatus) :
      (a.and (b.and c)).not = .established ↔ a = .negated ∨ b = .negated ∨ c = .negated := by
    cases a <;> cases b <;> cases c <;> decide
  rw [filingBreach, FactStatus.and_eq_established_iff, bad]
  cases h : r.coveredYear with
  | none => simp [previousYear]
  | some k => by_cases he : k + 1 = y <;> simp [previousYear, he, FactStatus.ofBool]

@[legal_source] def art54 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_011", "2018-10-26", ⟨54, 0⟩, "1"⟩
  quotation := "管理节能工作的部门应当对重点用能单位报送的能源利用状况报告进行审查。"

/-- 审查以已经报送报告为前提，不预设其内容真实或已经完全履行报送义务。 -/
@[legal_model] def reviewDue (u : UserFacts) (r : Filing) : FactStatus :=
  (keyUser u).and r.received

@[legal_model] def reviewModel : LegalModel (UserFacts → Filing → FactStatus) :=
  ⟨{ source := art54
     supporting := [⟨art53, .relatedProvision, "本法规定的年度报告。"⟩]
     methods := [.literal]
     conclusion := "管理节能工作的部门应当审查重点用能单位已经报送的能源利用状况报告。"
     scopeNote := "只核第一句。未收报不触发对该份报告的审查，不排除其他监管义务。"
     externalFacts := ["是否收到该单位的能源利用状况报告。"] },
   reviewDue⟩

theorem reviewDue_iff (u : UserFacts) (r : Filing) :
    reviewDue u r = .established ↔ keyUser u = .established ∧ r.received = .established := by
  rw [reviewDue, FactStatus.and_eq_established_iff]

@[legal_source] def art82 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_011", "2018-10-26", ⟨82, 0⟩, "1"⟩
  quotation := "重点用能单位未按照本法规定报送能源利用状况报告或者报告内容不实的，由管理节能工作的部门责令限期改正；逾期不改正的，处一万元以上五万元以下罚款。"

/-- 两种违反分别足以触发责令限期改正。内容不实限于确有向主管部门报送的报告，
不要求主管部门已实际完成审查。 -/
@[legal_model] def correctionDue (u : UserFacts) (year : Nat) (r : Filing) : FactStatus :=
  (filingBreach u year r).or ((reviewDue u r).and r.falseContent)

/-- 已有有效责令、该改正期限届满、逾期仍未改正，逐项核定。与年度报送期限分开。 -/
@[legal_model] structure Correction where
  orderIssued : FactStatus
  periodExpired : FactStatus
  uncorrected : FactStatus

/-- 返回罚款条件及具体拟罚方案的可接受性。0 分表示省略罚款。 -/
@[legal_model] def fine (u : UserFacts) (year : Nat) (r : Filing) (c : Correction) (fen : Nat) :
    FactStatus × FactStatus :=
  let trigger := (correctionDue u year r).and
    (c.orderIssued.and (c.periodExpired.and c.uncorrected))
  (trigger, trigger.and (.ofBool (accepts (.band false 10000 50000) fen)))

@[legal_model] def sanctions :
    LegalModel ((UserFacts → Nat → Filing → FactStatus) ×
      (UserFacts → Nat → Filing → Correction → Nat → FactStatus × FactStatus)) :=
  ⟨{ source := art82
     supporting := [⟨art53, .relatedProvision, "报送义务。"⟩,
       ⟨art54, .relatedProvision, "报送事实另触发审查，审查与处罚分别判断。"⟩]
     methods := [.literal, .systematic]
     conclusion := "未按规定报送或已报内容不实，主管部门应责令限期改正。逾期不改正才处一万元至五万元罚款。"
     scopeNote := "仅判断第82条的一般罚款，不判断减免、竞合或第83条的整改责任。"
     assumptions := ["罚款用整数分核对，两个端点都包括在内。"]
     externalFacts := ["内容是否失实、管理节能工作的部门的有效责令、改正期是否届满及逾期未改事实。"] },
   (correctionDue, fine)⟩

/-- 明确区分漏报、年度错误、其他报送瑕疵和已报内容失实。 -/
theorem correctionDue_iff (u : UserFacts) (y : Nat) (r : Filing) :
    correctionDue u y r = .established ↔ keyUser u = .established ∧
      (r.received = .negated ∨ (∃ k, r.coveredYear = some k ∧ k + 1 ≠ y) ∨
       r.otherFilingRequirements = .negated ∨
       (r.received = .established ∧ r.falseContent = .established)) := by
  have h (a b : FactStatus) : a.or b = .established ↔
      a = .established ∨ b = .established := by cases a <;> cases b <;> decide
  rw [correctionDue, h, filingBreach_iff, FactStatus.and_eq_established_iff, reviewDue_iff]
  simp only [and_assoc, ← and_or_left, or_assoc]

/-- 未报与已报失实都应责令限改，却只有后者有报告可供审查。 -/
theorem missing_vs_false (u : UserFacts) (hu : keyUser u = .established) (k : Nat) :
    let missing : Filing := ⟨.negated, none, .undetermined, .undetermined⟩
    let inaccurate : Filing := ⟨.established, some k, .established, .established⟩
    reviewDue u missing = .negated ∧ correctionDue u (k + 1) missing = .established ∧
    reviewDue u inaccurate = .established ∧ filingBreach u (k + 1) inaccurate = .negated ∧
    correctionDue u (k + 1) inaccurate = .established := by
  simp [reviewDue, correctionDue, filingBreach, previousYear, hu,
    FactStatus.and, FactStatus.not, FactStatus.or, FactStatus.ofBool]

/-- 未证明有效责令和逾期未改，不得仅凭报送瑕疵或金额合规认定罚款方案成立。 -/
theorem fine_iff (u : UserFacts) (y : Nat) (r : Filing) (c : Correction) (fen : Nat) :
    ((fine u y r c fen).1 = .established ↔
      correctionDue u y r = .established ∧ c.orderIssued = .established ∧
      c.periodExpired = .established ∧ c.uncorrected = .established) ∧
    ((fine u y r c fen).2 = .established ↔
      (fine u y r c fen).1 = .established ∧ 1000000 ≤ fen ∧ fen ≤ 5000000) := by
  have h (b : Bool) : FactStatus.ofBool b = .established ↔ b = true := by cases b <;> decide
  simp [fine, FactStatus.and_eq_established_iff, h, accepts_band]

/-- 即便有效责令、逾期未改和报送事实均有证据，主体年综合能源消费总量缺证时，
本条罚款不能判为成立。 -/
theorem missing_total_blocks_fine (u : UserFacts) (hu : u.tonnes = none) (y : Nat)
    (r : Filing) (c : Correction) (fen : Nat) : (fine u y r c fen).1 ≠ .established := by
  rw [ne_eq, (fine_iff u y r c fen).1, correctionDue_iff]
  simp [keyUser, hu]

/-- 合成场景：在有指定的下限上，申报的是本年。分别检验尚未责令、改正期未满、
届满待核、逾期不改，以及最低和最高罚款相邻的一分。 -/
theorem wrong_year_and_fine_edges :
    let u : UserFacts := ⟨some (.ofNat 5000), .negated, .established⟩
    let r : Filing := ⟨.established, some 2026, .established, .negated⟩
    let overdue : Correction := ⟨.established, .established, .established⟩
    correctionDue u 2026 r = .established ∧
    correctionDue u 2026 { r with coveredYear := some 2025 } = .negated ∧
    correctionDue u 2026 { r with coveredYear := none } = .undetermined ∧
    (fine u 2026 r ⟨.negated, .undetermined, .undetermined⟩ 1000000).1 = .negated ∧
    (fine u 2026 r { overdue with periodExpired := .negated } 1000000).1 = .negated ∧
    (fine u 2026 r { overdue with periodExpired := .undetermined } 1000000).1 = .undetermined ∧
    (fine u 2026 r { overdue with uncorrected := .negated } 1000000).1 = .negated ∧
    [0, 999999, 1000000, 1000001, 4999999, 5000000, 5000001].map
      (fun n => (fine u 2026 r overdue n).2) =
      [.negated, .negated, .established, .established, .established, .established, .negated] := by
  decide

end CnLaw.Semantics.EnergyConservation.AnnualReport
