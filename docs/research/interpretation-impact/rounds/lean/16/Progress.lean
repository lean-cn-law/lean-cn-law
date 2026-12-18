namespace Progress16
open Bracket
variable {X Y : Type}
def gap (f : X → Y) (l h : X → Prop) (y : Y) := seen f h y ∧ ¬ seen f l y
noncomputable def remaining (p : Y → Prop) (ys : List Y) : Nat := by
  classical
  exact (ys.filter (fun y => decide (p y))).length
theorem bounded (p : Y → Prop) (ys : List Y) : remaining p ys ≤ ys.length :=
  List.length_filter_le _ _
theorem less (p q : Y → Prop) (h : sub q p) (ys : List Y) :
    remaining q ys ≤ remaining p ys ∧
    ((∃ y ∈ ys, p y ∧ ¬ q y) → remaining q ys < remaining p ys) := by
  classical
  induction ys with
  | nil => simp [remaining]
  | cons a t ih =>
    have step (s : Y → Prop) :
        remaining s (a :: t) = remaining s t + (if s a then 1 else 0) := by
      by_cases c : s a <;> simp [remaining,c]
    rw [step,step]
    obtain ⟨le,small⟩ := ih
    have order : (if q a then 1 else 0) ≤ (if p a then 1 else 0) := by
      split <;> split <;> first | omega | exact False.elim (by apply_assumption; apply h; assumption)
    refine ⟨by omega,?_⟩
    rintro ⟨y,hy,u,v⟩
    rcases List.mem_cons.mp hy with rfl | m
    · simp [u,v]; omega
    · have r := small ⟨y,m,u,v⟩
      omega

-- No oracle choosing a single outcome is required. Each step must settle a real gap.
theorem settle (f : X → Y) (l h : Nat → X → Prop) (mono : shrinking l h)
    (ys : List Y)
    (advance : ∀ i, ¬ Bracket.exact f (l i) (h i) →
      ∃ y ∈ ys, gap f (l i) (h i) y ∧ ¬ gap f (l (i+1)) (h (i+1)) y)
    (n : Nat) (enough : ys.length ≤ n) : Bracket.exact f (l n) (h n) := by
  let g := fun i => gap f (l i) (h i)
  apply End16.mustClose f l h mono (fun i => remaining (g i) ys) _ n
    (Nat.le_trans (bounded _ _) enough)
  intro i bad
  obtain ⟨ll,hh⟩ := mono i (i+1) (by omega)
  have incl : sub (g (i+1)) (g i) :=
    fun y v => ⟨imageMono hh _ _ v.1,fun e => v.2 (imageMono ll _ _ e)⟩
  exact (less _ _ incl ys).2 (advance i bad)
end Progress16

#print axioms Progress16.bounded
#print axioms Progress16.less
#print axioms Progress16.settle
