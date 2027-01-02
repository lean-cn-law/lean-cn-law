import Base

/- A deletion from the set of available suppliers. A change to the roster,
   the legal grouping, the threshold, or the ranking is a different edit. -/
namespace S3Delta
open RuleGauge RuleGauge.Contest S2Route

def exclude (a : Alternatives) (xs : List Nat) : Alternatives :=
  {a with unavailable := a.unavailable ++ xs}

theorem counted (a : Alternatives) (xs : List Nat) :
    (exclude a xs).counted = a.counted.filter (fun n => decide (n ∉ xs)) := by
  simp only [exclude, Alternatives.counted,List.filter_filter]
  apply List.filter_congr
  intro n _
  simp [and_comm]

theorem pool (a : Alternatives) (xs : List Nat) :
    (exclude a xs).pool = a.pool.filter (fun n => decide (n ∉ xs)) := by
  simp only [exclude, Alternatives.pool,List.filter_filter]
  apply List.filter_congr
  intro n _
  apply Bool.eq_iff_iff.mpr
  simp [and_comm, and_left_comm]

theorem countOK_back (a : Alternatives) (xs : List Nat) :
    countOK (exclude a xs) → countOK a := by
  rintro ⟨pos,enough⟩
  rw [counted] at enough
  exact ⟨pos,Nat.le_trans enough (List.length_filter_le _ _)⟩

theorem poolOK_back (a : Alternatives) (xs : List Nat) :
    poolOK (exclude a xs) → poolOK a := by
  rintro ⟨n,h1,h2,h3,h4⟩
  exact ⟨n,h1,h2,h3,fun bad => h4 (List.mem_append.mpr (.inl bad))⟩

theorem monotone (a : Alternatives) (xs : List Nat) :
    (exclude a xs).replace = true → a.replace = true := by
  intro h
  have t := (eligible _).mp h
  exact (eligible _).mpr ⟨countOK_back a xs t.1,poolOK_back a xs t.2⟩

theorem survives (a : Alternatives) (xs : List Nat) :
    poolOK (exclude a xs) ↔ ∃ n ∈ a.pool, n ∉ xs := by
  simp [poolOK,exclude,pool_iff,and_assoc]

def crossed (a : Alternatives) (xs : List Nat) :=
  (exclude a xs).counted.length < a.threshold ∨ ∀ n ∈ a.pool, n ∈ xs

theorem lost (a : Alternatives) (xs : List Nat) (was : a.replace = true) :
    (exclude a xs).replace = false ↔ crossed a xs := by
  have p := ((eligible a).mp was).1.1
  rw [← Bool.not_eq_true,eligible,survives]
  simp [countOK,crossed,show (exclude a xs).threshold = a.threshold from rfl,p]
  by_cases q : a.threshold ≤ (exclude a xs).counted.length
  · simp [q,Nat.not_lt.mpr q]
  · simp [q,Nat.lt_of_not_ge q]

theorem option_changes (a : Alternatives) (xs : List Nat) :
    a.replace ≠ (exclude a xs).replace ↔ a.replace = true ∧ crossed a xs := by
  cases h : a.replace with
  | false =>
    have hn : (exclude a xs).replace ≠ true := fun d => by
      have := monotone a xs d
      simp [h] at this
    simp [Bool.eq_false_iff.mpr hn]
  | true => simp [← lost a xs h]

theorem outcome_changes (p : Phase) (b c loss : Bool) :
    outcome p b loss ≠ outcome p c loss ↔
      (p = .named ∨ p = .signed) ∧ b ≠ c := by
  cases p <;> cases b <;> cases c <;> simp [outcome]

theorem resolve_changes (s : Subject) (p : Phase) (i : Impact)
    (a b : Alternatives) (d : Bool) :
    resolve s p i a d ≠ resolve s p i b d ↔
      (s = .procedure ∨ s = .result) ∧ (p = .named ∨ p = .signed) ∧
        i ≠ .none ∧ a.replace ≠ b.replace := by
  by_cases h : i = .none
  · simp [resolve,h]
  · cases s <;> simp [resolve,h,outcome_changes]

theorem dispose_changes (e : Evidence) (s : Subject) (p : Phase) (i : Impact)
    (a b : Alternatives) (d : Bool) :
    dispose e s p i a d ≠ dispose e s p i b d ↔
      clearFor e ∧ (s = .procedure ∨ s = .result) ∧ (p = .named ∨ p = .signed) ∧
        i ≠ .none ∧ a.replace ≠ b.replace := by
  cases hw : e.withdrawalWritten <;> cases hr : rejectGround e <;>
    by_cases hf : e.findings = some true <;>
    simp [dispose,clearFor,hw,hr,hf,resolve_changes]

theorem exact_reopen (e : Evidence) (s : Subject) (p : Phase) (i : Impact)
    (a : Alternatives) (xs : List Nat) (d : Bool) :
    dispose e s p i a d ≠ dispose e s p i (exclude a xs) d ↔
      (∃ o, dispose e s p i a d = .upheld o ∧ o.replaces = true) ∧ crossed a xs := by
  rw [dispose_changes,option_changes,replacement_gate,eligible]
  simp only [and_assoc]

theorem supervision_changes (v : Irregularity) (p : Phase) (a : Alternatives)
    (xs : List Nat) (d : Bool) :
    supervise v p a d ≠ supervise v p (exclude a xs) d ↔
      v.triggered = true ∧ (p = .named ∨ p = .signed) ∧
      poolOK a ∧ ∀ n ∈ a.pool, n ∈ xs := by
  have sub := poolOK_back a xs
  have all : (∀ n ∈ a.pool, n ∈ xs) ↔ ¬poolOK (exclude a xs) := by
    rw [survives]; simp
  rw [all]
  simp only [← pool_nonempty] at sub ⊢
  cases h : v.triggered
  · simp [supervise,h]
  · simp only [supervise,h,ite_true, Option.some.injEq, ne_eq, true_and]
    have eq : ∀ b c : Bool, (c = false → b = false) →
        (outcome p (!b) d ≠ outcome p (!c) d ↔
        (p = .named ∨ p = .signed) ∧ b = false ∧ ¬ c = false) := by
      intro b c hh
      rw [outcome_changes]
      cases b <;> cases c <;> simp_all
    exact eq _ _ sub

-- The complaint and supervisory functions are not interchangeable.
def demo : Alternatives := ⟨[1,2,3,4],3,1,[1,2],[]⟩

theorem joint_loss :
    demo.replace = true ∧ (exclude demo [3]).replace = true ∧
    (exclude demo [4]).replace = true ∧
    (exclude demo [3,4]).replace = false ∧
    (exclude demo [3,4]).pool = [2] ∧
    (exclude demo [2]).meets = true ∧ (exclude demo [2]).pool = [] := by
  decide

theorem different_routes :
    let a := exclude demo [3,4]
    dispose {findings := some true} .result .named .possible a false =
      .upheld .invalidateRestart ∧
    supervise {article71or72 := true, remainingImpact := .possible} .named a false =
      some .invalidateReplace := by
  decide
end S3Delta
