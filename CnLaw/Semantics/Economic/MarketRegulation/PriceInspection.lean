import CnLawNational.S.Economic.S030
import CnLaw.Generated.Administrative.AdministrativePenaltyLaw

/-!
# 价格监督检查中的暂停营业、证据保存与罚款基数

《价格法》第 34、43 条，《价格违法行为行政处罚规定》第 15 条，
《行政处罚法》第 56、85 条及《市场监督管理行政处罚程序规定》第 33 至 35 条。
限适用上述规定的经营者，金额为分。
在同一次检查中分别记录两类行为，不决定竞合、并罚或本条之外的责任。
-/

namespace CnLaw.Semantics.PriceInspection

open CnLawNational.S.Economic.S030
open CnLaw.Generated.AdministrativePenaltyLaw

theorem source_locations :
    [Loc.mk s_34 "1" (some 0), ⟨s_43, "1", some 0⟩,
     ⟨sec_56, "1", some 0⟩, ⟨sec_85, "1", some 0⟩].all Loc.inForce = true ∧
    s_34.childPaths = [[1,1], [1,2], [1,3], [1,4]] := by decide

structure Inspection where
  officers : Nat
  credentialsShown : Bool

/-- 第 15 条第 2 款的两项检查程序。 -/
def procedure (i : Inspection) : Bool :=
  decide (2 ≤ i.officers) && i.credentialsShown

structure Suspension where
  necessary : Bool
  complexCase : Bool
  serious : Bool
  heavierPenaltyPossible : Bool
  violationWouldContinue : Bool
  factFindingAtRisk : Bool
  alternativesInsufficient : Bool

/-- 第 34 条第 3 项的必要性及配套规定第 15 条第 1 款三项情形。 -/
def grounds (s : Suspension) : Bool :=
  s.necessary && (s.complexCase || s.serious) && s.heavierPenaltyPossible &&
    s.violationWouldContinue && s.factFindingAtRisk && s.alternativesInsufficient

structure Evidence where
  lossRisk : Bool
  laterDifficult : Bool
  headApproved : Bool

def canPreserve (e : Evidence) : Bool :=
  (e.lossRisk || e.laterDifficult) && e.headApproved

theorem suspension_iff (i s) :
    (procedure i && grounds s) = true ↔
      2 ≤ i.officers ∧ i.credentialsShown = true ∧ s.necessary = true ∧
      (s.complexCase = true ∨ s.serious = true) ∧ s.heavierPenaltyPossible = true ∧
      s.violationWouldContinue = true ∧ s.factFindingAtRisk = true ∧
      s.alternativesInsufficient = true := by
  simp [procedure, grounds, and_assoc]

theorem preservation_iff (i e) :
    (procedure i && canPreserve e) = true ↔
      2 ≤ i.officers ∧ i.credentialsShown = true ∧
      (e.lossRisk = true ∨ e.laterDifficult = true) ∧ e.headApproved = true := by
  simp [procedure, canPreserve, and_assoc]

/-- 保存后截至某日结束时已过的工作日数，由外部历法核定。
仅检验七日上限，及时性另核。第 56 条的处理决定和部门规章第 35 条的
相关措施分别录入，不假定日期一致。 -/
inductive Clock where
  | pending | withinLimit | overdue
  deriving DecidableEq

def clock (elapsed : Nat) (decisionDay : Option Nat) : Option Clock :=
  match decisionDay with
  | none => some (if elapsed < 7 then .pending else .overdue)
  | some d =>
    if elapsed < d then none
    else some (if d ≤ 7 then .withinLimit else .overdue)

theorem future_iff (elapsed d) :
    clock elapsed d = none ↔ ∃ n, d = some n ∧ elapsed < n := by
  cases d <;> simp [clock]

theorem seventh_day (elapsed d) :
    clock elapsed (some d) = some .withinLimit ↔ d ≤ elapsed ∧ d ≤ 7 := by
  unfold clock
  split <;> simp_all <;> omega

theorem missed_iff (elapsed) :
    clock elapsed none = some .overdue ↔ 7 ≤ elapsed := by
  simp [clock]

/-- 已知未采取措施、效力仍待核、已核实当时存在有效措施。
紧急保存尚待补办批准等情形须另核措施效力。 -/
inductive Measure where
  | absent | unverified | confirmed
  deriving DecidableEq

inductive Result where
  | notTriggered
  | checkMeasure
  | checkAmount
  | interval (lower upper : Nat)
  deriving DecidableEq

/-- 第 43 条的算术区间。未知基数不可代入零，零区间也不等于准许开零元罚单。 -/
def assess (screen : Bool) (m : Measure) (act : Bool) (base : Option Nat) : Result :=
  if !act || m == .absent then .notTriggered
  else if !screen || m == .unverified then .checkMeasure
  else match base with
    | none => .checkAmount
    | some b => .interval b (3 * b)

theorem no_trigger_iff (screen m act base) :
    assess screen m act base = .notTriggered ↔ act = false ∨ m = .absent := by
  cases m <;> cases screen <;> cases act <;> cases base <;> simp [assess]

theorem review_measure_iff (screen m act base) :
    assess screen m act base = .checkMeasure ↔
      act = true ∧ m ≠ .absent ∧ (screen = false ∨ m = .unverified) := by
  cases m <;> cases screen <;> cases act <;> cases base <;> simp [assess]

theorem review_amount_iff (screen m act base) :
    assess screen m act base = .checkAmount ↔
      screen = true ∧ m = .confirmed ∧ act = true ∧ base = none := by
  cases m <;> cases screen <;> cases act <;> cases base <;> simp [assess]

theorem interval_iff (screen m act base lo hi) :
    assess screen m act base = .interval lo hi ↔
      screen = true ∧ m = .confirmed ∧ act = true ∧ base = some lo ∧ hi = 3 * lo := by
  cases m <;> cases screen <;> cases act <;> cases base <;> simp [assess] <;> grind

/-- 只问本条区间内是否存在一个正整数分金额。 -/
theorem positive_possible_iff (screen m act base) :
    (∃ lo hi n, assess screen m act base = .interval lo hi ∧
      0 < n ∧ lo ≤ n ∧ n ≤ hi) ↔
    screen = true ∧ m = .confirmed ∧ act = true ∧ ∃ b, base = some b ∧ 0 < b := by
  constructor
  · rintro ⟨lo, hi, n, h, hn, _, hhi⟩
    obtain ⟨hs, hm, ha, hb, rfl⟩ := (interval_iff ..).mp h
    exact ⟨hs, hm, ha, lo, hb, by omega⟩
  · rintro ⟨hs, hm, ha, b, hb, pos⟩
    exact ⟨b, 3 * b, b, (interval_iff ..).mpr ⟨hs, hm, ha, hb, rfl⟩, pos, Nat.le_refl _, by omega⟩

theorem collapse_iff (screen m act base x) :
    assess screen m act base = .interval x x ↔
      screen = true ∧ m = .confirmed ∧ act = true ∧ base = some 0 ∧ x = 0 := by
  rw [interval_iff]
  by_cases hx : x = 0
  · simp [hx]
  · have : x ≠ 3 * x := by omega
    simp [hx, this]

structure Operation where
  order : Measure
  continued : Bool
  income : Option Nat

structure Property where
  preservation : Measure
  moved : Bool
  hidden : Bool
  destroyed : Bool
  value : Option Nat

/-- 财物价值按本次所涉财物去重后核定，三个动作不叠加倍数。 -/
def evaluate (i : Inspection) (s : Suspension) (e : Evidence)
    (o : Operation) (p : Property) : Result × Result :=
  (assess (procedure i && grounds s) o.order o.continued o.income,
   assess (procedure i && canPreserve e) p.preservation (p.moved || p.hidden || p.destroyed) p.value)

theorem income_zero_iff (i s e o p) :
    (evaluate i s e o p).1 = .interval 0 0 ↔
      procedure i = true ∧ grounds s = true ∧ o.order = .confirmed ∧
      o.continued = true ∧ o.income = some 0 := by
  simp [evaluate, collapse_iff, and_assoc]

theorem property_iff (i s e o p lo hi) :
    (evaluate i s e o p).2 = .interval lo hi ↔
      procedure i = true ∧ canPreserve e = true ∧ p.preservation = .confirmed ∧
      (p.moved = true ∨ p.hidden = true ∨ p.destroyed = true) ∧
      p.value = some lo ∧ hi = 3 * lo := by
  simp [evaluate, interval_iff, and_assoc, or_assoc]

theorem bases_independent (i s e o p income value) :
    (evaluate i s e o {p with value := value}).1 = (evaluate i s e o p).1 ∧
    (evaluate i s e {o with income := income} p).2 = (evaluate i s e o p).2 := by
  exact ⟨rfl, rfl⟩

/-- 市监部门规章第 35 条。仅核此项保存措施，且无另行采取的新措施。
输入为截至观察日的首次相关措施，none 指经查未采取。只影响观察日结束后的行为。
未因逾期自动解除也不证明仍有效，须按其他处理的具体效果核实。 -/
def subsequent (elapsed : Nat) (firstAction : Option Nat) (otherwise : Measure) :
    Option Measure := do
  let status ← clock elapsed firstAction
  return if status = .overdue then .absent else otherwise

theorem lapse_iff (elapsed action) :
    subsequent elapsed action .confirmed = some .absent ↔
      (action = none ∧ 7 ≤ elapsed) ∨ (∃ d, action = some d ∧ 7 < d ∧ d ≤ elapsed) := by
  cases action with
  | none => simp [subsequent, clock]
  | some d =>
    by_cases future : elapsed < d
    · simp [subsequent, clock, future]
    · simp [subsequent, clock, future]; omega

theorem no_later_property_trigger (i s e o) (p : Property) (elapsed action expected)
    (late : clock elapsed action = some .overdue) :
    (subsequent elapsed action expected).map (fun m =>
      (evaluate i s e o {p with preservation := m}).2) = some .notTriggered := by
  simp [subsequent, late, evaluate, assess]

private def team : Inspection := ⟨2, true⟩
private def pauseCase : Suspension := ⟨true, true, false, true, true, true, true⟩
private def evidenceCase : Evidence := ⟨false, true, true⟩
private def business : Operation := ⟨.confirmed, true, some 0⟩
private def goods : Property := ⟨.confirmed, false, true, false, some 1⟩

example : evaluate team pauseCase evidenceCase business goods =
    (.interval 0 0, .interval 1 3) := by decide
example : evaluate team pauseCase evidenceCase {business with income := none} goods =
    (.checkAmount, .interval 1 3) := by decide
example : evaluate team pauseCase evidenceCase {business with order := .absent} goods =
    (.notTriggered, .interval 1 3) := by decide
example : evaluate team pauseCase evidenceCase business {goods with value := none} =
    (.interval 0 0, .checkAmount) := by decide
example : evaluate team pauseCase evidenceCase business {goods with moved := true} =
    (.interval 0 0, .interval 1 3) := by decide
example : evaluate ⟨1, true⟩ pauseCase evidenceCase business goods =
    (.checkMeasure, .checkMeasure) := by decide
example : evaluate team {pauseCase with alternativesInsufficient := false} evidenceCase business goods =
    (.checkMeasure, .interval 1 3) := by decide
example : evaluate team pauseCase {evidenceCase with headApproved := false} business goods =
    (.interval 0 0, .checkMeasure) := by decide
example : clock 6 none = some .pending := by decide
example : clock 7 none = some .overdue := by decide
example : clock 7 (some 7) = some .withinLimit := by decide
example : clock 8 (some 7) = some .withinLimit := by decide
example : clock 8 (some 8) = some .overdue := by decide
example : clock 7 (some 8) = none := by decide

example : subsequent 7 none .confirmed = some .absent := by decide
example : subsequent 8 (some 8) .confirmed = some .absent := by decide
example : subsequent 8 (some 7) .unverified = some .unverified := by decide

end CnLaw.Semantics.PriceInspection
