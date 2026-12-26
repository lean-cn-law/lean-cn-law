namespace Limit16
open Bracket
variable {X Y : Type}
-- The variant can count unresolved equivalence classes, not all worlds.
theorem finiteProgress (f : X → Y) (lo hi : Nat → X → Prop)
    (target : X → Prop) (bounds : ∀ n, between (lo n) (hi n) target)
    (mono : shrinking lo hi) (fuel : Nat → Nat)
    (advance : ∀ n, ¬ exact f (lo n) (hi n) → fuel (n+1) < fuel n) :
    ∀ n, fuel 0 ≤ n → ∀ y, seen f (lo n) y ↔ seen f target y := by
  have inv (n : Nat) : exact f (lo n) (hi n) ∨ (n + fuel n ≤ fuel 0 ∧ 0 < fuel n) := by
    induction n with
    | zero =>
      by_cases a : exact f (lo 0) (hi 0)
      · exact .inl a
      · have d := advance 0 a; right; omega
    | succ n ih =>
      have u := mono n (n+1) (by omega)
      rcases ih with ok | ⟨le,_⟩
      · exact .inl (refine f ok u.1 u.2)
      · by_cases b : exact f (lo (n+1)) (hi (n+1))
        · exact .inl b
        · have now : ¬exact f (lo n) (hi n) := fun h => b (refine f h u.1 u.2)
          have d := advance n now
          have e := advance (n+1) b
          right; omega
  intro n hn y
  have e : exact f (lo n) (hi n) := by rcases inv n with v|v; exact v; omega
  exact ⟨imageMono (bounds n).1 f y,fun h => e y (imageMono (bounds n).2 f y h)⟩

-- A single *fixed* threshold k, queried by a truthful comparator.
def inside (p : Nat × Nat) (k : Nat) := p.1 ≤ k ∧ k ≤ p.2
def step (test : Nat → Bool) (p : Nat × Nat) :=
  let m := (p.1+p.2)/2
  if test m then (p.1,m) else (m+1,p.2)
def run (test : Nat → Bool) (p : Nat × Nat) : Nat → Nat × Nat
  | 0 => p
  | n+1 => step test (run test p n)

theorem halve (k : Nat) (test : Nat → Bool) (ok : ∀ m, test m = true ↔ k ≤ m)
    (p : Nat × Nat) (h : inside p k) :
    inside (step test p) k ∧
    2 * ((step test p).2 - (step test p).1) ≤ p.2 - p.1 := by
  simp only [inside,step,ok] at *
  split <;> omega
theorem rate (k : Nat) (test : Nat → Bool) (ok : ∀ m, test m = true ↔ k ≤ m)
    (p : Nat × Nat) (h : inside p k) (n : Nat) :
    inside (run test p n) k ∧
    2^n * ((run test p n).2 - (run test p n).1) ≤ p.2 - p.1 := by
  induction n with
  | zero => simpa [run] using h
  | succ n ih =>
    obtain ⟨a,b⟩ := halve k test ok _ ih.1
    rw [run,Nat.pow_succ,Nat.mul_assoc]
    exact ⟨a,Nat.le_trans (Nat.mul_le_mul_left _ b) ih.2⟩
theorem converged (k : Nat) (test : Nat → Bool) (ok : ∀ m, test m = true ↔ k ≤ m)
    (p : Nat × Nat) (h : inside p k) (n : Nat) (enough : p.2 - p.1 < 2^n) :
    run test p n = (k,k) := by
  obtain ⟨a,b⟩ := rate k test ok p h n
  have z : (run test p n).2 - (run test p n).1 = 0 := by
    apply Classical.byContradiction
    intro hne
    have d := Nat.mul_le_mul_left (2^n) (show 1 ≤ (run test p n).2 - (run test p n).1 by omega)
    rw [Nat.mul_one] at d
    omega
  unfold inside at a
  exact Prod.ext (by simp; omega) (by simp; omega)

-- When *many* thresholds are legally allowed, retain them. No oracle selecting one.
theorem thresholdImage (l h x : Nat) (a : l ≤ h) (b : Bool) :
    (∃ k, l ≤ k ∧ k ≤ h ∧ decide (k ≤ x) = b) ↔
      (b = true ∧ l ≤ x) ∨ (b = false ∧ x < h) := by
  constructor
  · rintro ⟨k,p,q,rfl⟩
    by_cases v : k ≤ x
    · exact .inl ⟨decide_eq_true v,by omega⟩
    · exact .inr ⟨decide_eq_false v,by omega⟩
  · rintro (⟨rfl,v⟩|⟨rfl,v⟩)
    · exact ⟨l,Nat.le_refl _,a,decide_eq_true v⟩
    · exact ⟨h,a,Nat.le_refl _,decide_eq_false (by omega)⟩
theorem hole :
    (∀ n : Nat, n = 0 ∨ n = 2 → n ≤ 2) ∧
    (∃ n : Nat, n ≤ 2 ∧ ¬(n = 0 ∨ n = 2)) := by
  exact ⟨by intros; omega,⟨1,by decide⟩⟩
theorem stuck :
    shrinking (fun _ _ : Nat => False) (fun _ x => x = 0) ∧
    ∀ _n : Nat, ¬exact id (fun _ : Nat => False) (fun x => x = 0) := by
  refine ⟨fun _ _ _ => ⟨fun _ h => h,fun _ h => h⟩,?_⟩
  intro _ e
  obtain ⟨_,bad,_⟩ := e 0 ⟨0,rfl,rfl⟩
  exact bad
end Limit16

#print axioms Limit16.finiteProgress
#print axioms Limit16.halve
#print axioms Limit16.rate
#print axioms Limit16.converged
#print axioms Limit16.thresholdImage
#print axioms Limit16.hole
#print axioms Limit16.stuck
