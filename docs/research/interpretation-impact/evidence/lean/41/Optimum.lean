import Finite
namespace Min41
open Order41
variable {X : Type}
def same (f : Frame X) (x y : X) := f.le x y ∧ f.le y x
variable (f : Frame X) (r : X → Prop)
theorem rev {x y : X} (h : same f x y) : same f y x := ⟨h.2,h.1⟩
theorem chain {x y z : X} (h : same f x y) (k : same f y z) : same f x z :=
  ⟨f.trans h.1 k.1, f.trans k.2 h.2⟩

def spread (xs : List X) := xs.Pairwise (fun x y => ¬same f x y)
def cover (xs ys : List X) := ∀ x ∈ xs, ∃ y ∈ ys, same f x y
theorem budget (xs ys : List X) (diff : spread f xs) (c : cover f xs ys) :
    xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨n,d⟩ := List.pairwise_cons.mp diff
    obtain ⟨y,e,a⟩ := c x List.mem_cons_self
    let rest := ys.filter fun z => decide (¬same f x z)
    have k : rest.length < ys.length := by
      exact List.length_filter_lt_length_iff_exists.mpr ⟨y,e,by simp [a]⟩
    have stays : cover f xs rest := by
      intro t h
      obtain ⟨z,m,b⟩ := c t (List.mem_cons_of_mem _ h)
      have neg : ¬same f x z := fun u => n _ h (chain f u (rev f b))
      exact ⟨z,List.mem_filter.mpr ⟨m,decide_eq_true neg⟩,b⟩
    exact Nat.le_trans (Nat.succ_le_succ (ih rest d stays)) k

/- Finite list covering all possible holes with their top test. -/
variable (isTop : X → Bool) (eqv : X → X → Bool)
def select : List X → List X
  | [] => []
  | x::xs =>
    let ys := select xs
    if isTop x && !(ys.any (eqv x)) then x::ys else ys

theorem selectSpec (ht : ∀ x, isTop x = true ↔ top f r x)
    (he : ∀ x y, eqv x y = true ↔ same f x y) (xs : List X) :
    let ys := select isTop eqv xs
    (∀ y ∈ ys, top f r y) ∧ spread f ys ∧
    ∀ x ∈ xs, top f r x → ∃ y ∈ ys, same f x y := by
  induction xs with
  | nil => exact ⟨by simp [select],by simp [select,spread],by simp⟩
  | cons x xs ih =>
    dsimp only at ih ⊢
    rw [select]
    split
    · rename_i h
      obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp h
      refine ⟨?_,List.pairwise_cons.mpr ⟨?_,ih.2.1⟩,?_⟩
      · intro y m
        rcases List.mem_cons.mp m with e|k
        · exact e.symm ▸ (ht x).mp a
        · exact ih.1 y k
      · intro y m s
        have u := List.any_eq_true.mpr ⟨y,m,(he _ _).mpr s⟩
        simp [u] at b
      · intro y m t
        rcases List.mem_cons.mp m with e|k
        · subst y
          exact ⟨x,List.mem_cons_self,f.refl _,f.refl _⟩
        · obtain ⟨z,n,a⟩ := ih.2.2 _ k t
          exact ⟨z,List.mem_cons_of_mem _ n,a⟩
    · rename_i h
      refine ⟨ih.1,ih.2.1,?_⟩
      intro y m t
      rcases List.mem_cons.mp m with e|k
      · subst y
        have a := (ht x).mpr t
        have u : (select isTop eqv xs).any (eqv x) = true := by
          cases z : (select isTop eqv xs).any (eqv x) <;> simp_all
        obtain ⟨z,n,w⟩ := List.any_eq_true.mp u
        exact ⟨z,n,(he _ _).mp w⟩
      · exact ih.2.2 _ k t

/-- Certified minimum even against a passing transcript on the common adversary. -/
theorem optimum (ht : ∀ x, isTop x = true ↔ top f r x)
    (he : ∀ x y, eqv x y = true ↔ same f x y) (xs : List X)
    (all : ∀ x, hole f r x → x ∈ xs) (ok : good r f.low) :
    let ys := select isTop eqv xs
    decides f r (· ∈ ys) ∧
      ∀ qs : List X, (∀ t, model f t → (∀ z ∈ qs, safe f r z ↔ t z) → good r t) →
        ys.length ≤ qs.length := by
  obtain ⟨tops,diff,hits⟩ := selectSpec f r isTop eqv ht he xs
  have up := Pool41.finiteFrame f r xs all
  constructor
  · exact (Order41.exact _ _ _).mpr (.inr ((topIff _ _ _ up).mpr
      fun x h => hits _ (all _ h.1) h))
  · intro qs c
    have h := (sharp f r ok (· ∈ qs)).mp c
    exact budget f _ _ diff fun x m => (topIff f r _ up).mp h x (tops x m)
end Min41

#print axioms Min41.rev
#print axioms Min41.chain
#print axioms Min41.budget
#print axioms Min41.selectSpec
#print axioms Min41.optimum
