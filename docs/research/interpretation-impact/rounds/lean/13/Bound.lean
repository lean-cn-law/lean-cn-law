namespace FiniteLoop
open Loop
variable {N : Type}

def stage (f : Step N) : Nat → Region N
  | 0 => fun _ => False
  | k+1 => f (stage f k)
theorem climbs (f : Step N) (mf : Mono f) (n : Nat) :
    Sub (stage f n) (stage f (n+1)) := by
  induction n with
  | zero => exact fun _ h => False.elim h
  | succ k ih => exact mf _ _ ih

open Classical in
noncomputable def wt (x : Region N) : List N → Nat
  | [] => 0
  | i :: is => (if x i then 1 else 0) + wt x is

theorem bounded (x : Region N) (xs : List N) : wt x xs ≤ xs.length := by
  classical
  induction xs with
  | nil => simp [wt]
  | cons i is ih => simp only [wt,List.length_cons]; split <;> omega
theorem weak (x y : Region N) (h : Sub x y) (xs : List N) : wt x xs ≤ wt y xs := by
  classical
  induction xs with
  | nil => simp [wt]
  | cons i is ih =>
    by_cases xi : x i
    · simp only [wt,ite_eq_left xi,ite_eq_left (h _ xi)]; omega
    · simp only [wt,ite_eq_right xi]; split <;> omega

theorem strict (x y : Region N) (h : Sub x y) (xs : List N)
    (j : N) (mem : j ∈ xs) (new : y j) (old : ¬x j) : wt x xs < wt y xs := by
  classical
  induction xs with
  | nil => simp at mem
  | cons i is ih =>
    rcases List.mem_cons.mp mem with rfl|r
    · have := weak x y h is
      simp only [wt,ite_eq_left new,ite_eq_right old]
      omega
    · have u := ih r
      by_cases xi : x i
      · simp only [wt,ite_eq_left xi,ite_eq_left (h _ xi)]; omega
      · simp only [wt,ite_eq_right xi]; split <;> omega

theorem progress (f : Step N) (mf : Mono f) (xs : List N) (cover : ∀ i, i ∈ xs)
    (n : Nat) (diff : ¬Sub (stage f (n+1)) (stage f n)) :
    n+1 ≤ wt (stage f (n+1)) xs := by
  have rise (k : Nat) (d : ¬Sub (stage f (k+1)) (stage f k)) :
      wt (stage f k) xs < wt (stage f (k+1)) xs := by
    apply Classical.byContradiction
    intro no
    apply d
    intro j h
    exact Classical.byContradiction (fun neg =>
      no (strict _ _ (climbs f mf k) xs j (cover j) h neg))
  induction n with
  | zero => exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) (rise 0 diff)
  | succ k ih =>
    have prev := ih (fun q => diff (mf _ _ q))
    exact Nat.le_trans (Nat.succ_le_succ prev) (rise (k+1) diff)

theorem stops (f : Step N) (mf : Mono f) (xs : List N) (cover : ∀ i, i ∈ xs) :
    Sub (stage f (xs.length+1)) (stage f xs.length) := by
  apply Classical.byContradiction
  intro err
  have := Nat.le_trans (progress f mf xs cover xs.length err) (bounded _ xs)
  omega

theorem atBound (f : Step N) (mf : Mono f) (xs : List N) (cover : ∀ i, i ∈ xs) (j : N) :
    stage f xs.length j ↔ mu f j := by
  have small (k : Nat) : Sub (stage f k) (mu f) := by
    induction k with
    | zero => exact fun _ h => False.elim h
    | succ k ih => exact fun i u => (fixed f mf i).mp (mf _ _ ih i u)
  exact ⟨small _ j,least f _ (stops f mf xs cover) j⟩

theorem walkBound (g : Net N) (s : Region N) (xs : List N) (cover : ∀ i, i ∈ xs) (j : N) :
    stage (spread g s True) xs.length j ↔ Walk g s j :=
  (atBound _ (spreadMono g s True) xs cover j).trans (reachable g s j)

theorem selfSupport :
    (∃ x y : Region Unit, (∀ i, id x i ↔ x i) ∧ (∀ i, id y i ↔ y i) ∧
       ¬ (x () ↔ y ())) ∧ ¬mu (id : Step Unit) () := by
  exact ⟨⟨fun _ => False,fun _ => True,fun _ => Iff.rfl,fun _ => Iff.rfl,
    fun eq => eq.mpr trivial⟩,fun h => h (fun _ => False) (fun _ z => z)⟩

theorem negativeCycle : ¬∃ x : Region Unit, ∀ i, x i ↔ ¬x i := by
  rintro ⟨x,h⟩
  have k : ¬x () := fun t => (h ()).mp t t
  exact k ((h ()).mpr k)
end FiniteLoop

#print axioms FiniteLoop.climbs
#print axioms FiniteLoop.bounded
#print axioms FiniteLoop.weak
#print axioms FiniteLoop.strict
#print axioms FiniteLoop.progress
#print axioms FiniteLoop.stops
#print axioms FiniteLoop.atBound
#print axioms FiniteLoop.walkBound
#print axioms FiniteLoop.selfSupport
#print axioms FiniteLoop.negativeCycle
