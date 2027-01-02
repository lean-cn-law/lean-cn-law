import CnLaw.Findings.AdminRegsZ3Discoveries
import CnLaw.Kernel.Organization

/-!
复核 1b920dd8fe22、c9141c8633ca、94b8b6999c17。两部条例自 2013 年 3 月 1 日
施行的修订文本保留“以上”和“以下”。按《著作权法》（2020 年修正，2021 年
6 月 1 日施行）第 53 条核对重合行为的可选罚款幅度。只比较普通幅度内的正数
金额，单位为分。是否并处罚款、减轻处罚、警告、没收及其他法律后果另查。
-/
namespace CnLaw.Findings.CopyrightFineOverlap

open CnLaw.Organization CnLaw.Findings.AdminRegsZ3Discoveries

inductive Clause where
  | network18 | network19 | implementation36
  deriving DecidableEq

/-- 条例所列行为与同一行为是否满足第 53 条列举项（含许可和例外）分别查明。
    比较两笔经营额还须确认二者口径相同。公共利益损害单列。 -/
structure Facts where
  clause : Clause
  regulationAct : FactStatus
  lawInTime : FactStatus
  sameActListed : FactStatus
  publicHarm : FactStatus
  sameMeasure : FactStatus

/-- 只核条例罚款段的行为和公共利益前提。第 19 条未明列公共利益条件。 -/
def regulationGate (f : Facts) : FactStatus :=
  match f.clause with
  | .network19 => f.regulationAct
  | .network18 | .implementation36 => f.regulationAct.and f.publicHarm

/-- 两套金额可直接比较的范围。范围外不推断任何一部法单独适用的结果。 -/
def comparable (f : Facts) : FactStatus :=
  FactStatus.all [regulationGate f, f.lawInTime, f.sameActListed, f.publicHarm, f.sameMeasure]

theorem comparison_bounds (f : Facts) :
    (comparable f = .established ↔
      f.regulationAct = .established ∧ f.lawInTime = .established ∧
      f.sameActListed = .established ∧ f.publicHarm = .established ∧ f.sameMeasure = .established) ∧
    (comparable f = .negated ↔
      f.regulationAct = .negated ∨ f.lawInTime = .negated ∨
      f.sameActListed = .negated ∨ f.publicHarm = .negated ∨ f.sameMeasure = .negated) := by
  cases h : f.clause <;>
    simp [comparable, regulationGate, h, FactStatus.all, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_negated_iff] <;> grind only

theorem comparison_pending (f : Facts) :
    comparable f = .undetermined ↔
      (∀ s ∈ [f.regulationAct, f.lawInTime, f.sameActListed, f.publicHarm, f.sameMeasure],
        s ≠ .negated) ∧
      (∃ s ∈ [f.regulationAct, f.lawInTime, f.sameActListed, f.publicHarm, f.sameMeasure],
        s = .undetermined) := by
  rw [← FactStatus.all_eq_undetermined_iff, FactStatus.eq_undetermined_iff_of_established_negated
    (comparison_bounds f).1 (comparison_bounds f).2, FactStatus.eq_undetermined_iff_not_established_and_not_negated]
  simp [FactStatus.all, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- “难以计算”已成立与目前尚未查清经营额分开。 -/
inductive Turnover where
  | known (fen : Nat)
  | absent | difficult | pending
  deriving DecidableEq

inductive Result where
  | outside | pending | capped | multiple (fen : Nat)
  deriving DecidableEq

def compareFine (f : Facts) (amount : Turnover) : Result :=
  match comparable f with
  | .negated => .outside
  | .undetermined => .pending
  | .established =>
    match amount with
    | .pending => .pending
    | .absent | .difficult => .capped
    | .known t => if 5_000_000 ≤ t then .multiple t else .capped

theorem scope_results (f : Facts) (a : Turnover) :
    (compareFine f a = .outside ↔ comparable f = .negated) ∧
    (compareFine f a = .pending ↔ comparable f = .undetermined ∨
      (comparable f = .established ∧ a = .pending)) := by
  cases h : comparable f <;> cases a <;> simp [compareFine, h] <;> split <;> simp

theorem cap_iff (f : Facts) (a : Turnover) :
    compareFine f a = .capped ↔ comparable f = .established ∧
      (a = .absent ∨ a = .difficult ∨ ∃ t < 5_000_000, a = .known t) := by
  cases h : comparable f <;> cases a <;> simp [compareFine, h] <;> split <;> simp_all

theorem multiple_iff (f : Facts) (a : Turnover) (n : Nat) :
    compareFine f a = .multiple n ↔
      comparable f = .established ∧ a = .known n ∧ 5_000_000 ≤ n := by
  cases h : comparable f <;> cases a <;> simp [compareFine, h] <;> split <;> simp_all <;> omega

/-- 旧条例两个分支中至少一档容纳该正数。下限记作 0 表示没有写出最低额。 -/
def literalFits (t p : Nat) : Prop :=
  0 < p ∧ ((copyrightRegLowLiteral t = true ∧ p ≤ copyrightRegLowFineRangeFen.2) ∨
    (copyrightRegHighBranch t = true ∧ (copyrightRegHighFineRangeFen t).1 ≤ p ∧
      p ≤ (copyrightRegHighFineRangeFen t).2))

/-- 仅问本次比较能确认的正数金额。缺少可比性时不提供金额。 -/
def confirms (r : Result) (p : Nat) : Prop :=
  0 < p ∧ match r with
    | .capped => p ≤ 25_000_000
    | .multiple t => t ≤ p ∧ p ≤ 5 * t
    | .outside | .pending => False

theorem matches_proposed_range (f : Facts) (h : comparable f = .established) (t p : Nat) :
    confirms (compareFine f (.known t)) p ↔
      0 < p ∧ (copyrightRegPatchedRangeFen t).1 ≤ p ∧ p ≤ (copyrightRegPatchedRangeFen t).2 := by
  by_cases ht : t < 5_000_000
  · simp [compareFine, h, confirms, copyrightRegPatchedRangeFen, ht, Nat.not_le.mpr ht,
      copyrightRegLowFineRangeFen]
  · simp [compareFine, h, confirms, copyrightRegPatchedRangeFen, ht, Nat.le_of_not_lt ht,
      copyrightRegHighFineRangeFen]

theorem no_new_amount (f : Facts) (h : comparable f = .established) (t p : Nat) :
    confirms (compareFine f (.known t)) p → literalFits t p := by
  rw [matches_proposed_range f h]
  simp only [literalFits, copyrightRegPatchedRangeFen, copyrightRegLowLiteral,
    copyrightRegHighBranch, copyrightRegHighFineRangeFen, copyrightRegLowFineRangeFen,
    decide_eq_true_eq]
  split <;> omega

/-- 对任意经营额和拟处罚款，精确刻画两个金额集合的差集。 -/
theorem removed_iff (f : Facts) (h : comparable f = .established) (t p : Nat) :
    literalFits t p ∧ ¬ confirms (compareFine f (.known t)) p ↔
      t = 5_000_000 ∧ 0 < p ∧ p < 5_000_000 := by
  rw [matches_proposed_range f h]
  simp only [literalFits, copyrightRegPatchedRangeFen, copyrightRegLowLiteral,
    copyrightRegHighBranch, copyrightRegHighFineRangeFen, copyrightRegLowFineRangeFen,
    decide_eq_true_eq]
  split <;> omega

theorem unique_break (f : Facts) (h : comparable f = .established) (t : Nat) :
    (∃ p, literalFits t p ∧ ¬ confirms (compareFine f (.known t)) p) ↔ t = 5_000_000 := by
  simp only [removed_iff f h]
  exact ⟨fun ⟨_, ht, _⟩ => ht, fun ht => ⟨1, ht, by decide, by decide⟩⟩

private def shared (c : Clause) : Facts :=
  ⟨c, .established, .established, .established, .established, .established⟩

theorem one_cent_controls (c : Clause) :
    compareFine (shared c) (.known 4_999_999) = .capped ∧
    compareFine (shared c) (.known 5_000_000) = .multiple 5_000_000 ∧
    compareFine (shared c) (.known 5_000_001) = .multiple 5_000_001 ∧
    compareFine (shared c) .absent = .capped ∧
    compareFine (shared c) .difficult = .capped ∧
    compareFine (shared c) .pending = .pending := by
  cases c <;> decide +kernel

theorem separate_public_harm :
    let noHarm := fun c => { shared c with publicHarm := .negated }
    regulationGate (noHarm .network18) = .negated ∧
    regulationGate (noHarm .implementation36) = .negated ∧
    regulationGate (noHarm .network19) = .established ∧
    compareFine (noHarm .network19) (.known 5_000_000) = .outside ∧
    compareFine { shared .network19 with publicHarm := .undetermined } (.known 5_000_000) = .pending ∧
    compareFine { shared .network19 with sameActListed := .undetermined } (.known 5_000_000) = .pending ∧
    compareFine { shared .implementation36 with sameMeasure := .undetermined } (.known 5_000_000) = .pending ∧
    compareFine { shared .network18 with lawInTime := .negated } (.known 5_000_000) = .outside := by
  decide +kernel

end CnLaw.Findings.CopyrightFineOverlap
