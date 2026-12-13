import CnLaw.Kernel.ThresholdChange

/-!
《中华人民共和国专利法实施细则》2010 年修订第七十七条第一款与
2024 年施行第九十三条第一款。比较被授予专利权的单位就每项职务发明创造
发给发明人、设计人的奖金最低额（分）。不判断版本适用、发放期限或实施报酬。
-/

namespace CnLaw.Semantics.PatentReward

inductive Patent where
  | invention | utilityModel | design

inductive Edition where
  | y2010 | y2024

def minimumFen : Edition → Patent → Nat
  | .y2010, .invention => 300000
  | .y2010, _ => 100000
  | .y2024, .invention => 400000
  | .y2024, _ => 150000

/-- 两项事实分别指约定、依法制定的规章制度是否规定奖励方式和数额。
由外部核定其效力及覆盖范围。none 表示本款默认金额标准不作判断。 -/
def check (v : Edition) (p : Patent) (agreed regulated : Bool) (fen : Nat) : Option Bool :=
  if agreed || regulated then none
  else some (ThresholdChange.holds .ge (minimumFen v p) fen)

theorem excluded_iff (v : Edition) (p : Patent) (a r : Bool) (x : Nat) :
    check v p a r x = none ↔ a = true ∨ r = true := by
  cases a <;> cases r <;> simp [check]

theorem boundary (v : Edition) (p : Patent) :
    check v p false false 0 = some false ∧
    check v p false false (minimumFen v p - 1) = some false ∧
    check v p false false (minimumFen v p) = some true := by
  cases v <;> cases p <;> decide

theorem new_implies_old (p : Patent) (a r : Bool) (x : Nat) :
    check .y2024 p a r x = some true → check .y2010 p a r x = some true := by
  cases a <;> cases r <;> cases p <;> simp [check, ThresholdChange.holds, minimumFen]
  all_goals
    intro h
    have := of_decide_eq_true h
    apply decide_eq_true
    omega

theorem exits_iff (p : Patent) (a r : Bool) (x : Nat) :
    (check .y2010 p a r x = some true ∧ check .y2024 p a r x = some false) ↔
      a = false ∧ r = false ∧
      match p with
      | .invention => 300000 ≤ x ∧ x < 400000
      | .utilityModel | .design => 100000 ≤ x ∧ x < 150000 := by
  cases a <;> cases r <;> cases p <;> simp [check, ThresholdChange.holds, minimumFen]
  all_goals
    constructor
    · rintro ⟨lo, hi⟩
      exact ⟨of_decide_eq_true lo, Nat.lt_of_not_ge (of_decide_eq_false hi)⟩
    · rintro ⟨lo, hi⟩
      exact ⟨decide_eq_true lo, decide_eq_false (Nat.not_le_of_lt hi)⟩

end CnLaw.Semantics.PatentReward
