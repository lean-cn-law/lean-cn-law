import PartialGate
/- For a full Boolean product and a conjunction, a single order
   dominates every deterministic finite tree pointwise. Only the
   true-spine matters. Tests have fixed nonnegative individual costs.
   No probabilities, independence of probabilities or uniformity needed. -/
namespace ShortOrder
variable {I : Type}

inductive Tree (I : Type) where
  | tell (value : Bool)
  | ask (i : I) (no yes : Tree I)

def run (f : I → Bool) : Tree I → Bool
  | .tell t => t
  | .ask i no yes => if f i then run f yes else run f no
def cost (c : I → Nat) (f : I → Bool) : Tree I → Nat
  | .tell _ => 0
  | .ask i no yes => c i + if f i then cost c f yes else cost c f no
def spine : Tree I → List I
  | .tell _ => []
  | .ask i _ yes => i :: spine yes
def chain : List I → Tree I
  | [] => .tell true
  | i :: is => .ask i (.tell false) (chain is)
def Right (tree : Tree I) := ∀ f, run f tree = true ↔ ∀ i, f i = true

theorem onSpine (t : Tree I) (f : I → Bool) (h : ∀ i, i ∈ spine t → f i = true) :
    run f t = run (fun _ => true) t := by
  induction t with
  | tell => rfl
  | ask i no yes _ ih =>
    have a := h i (by simp [spine])
    have b : ∀ k, k ∈ spine yes → f k = true := fun k e => h k (by simp [spine,e])
    simp [run,a,ih b]

theorem complete (t : Tree I) (ok : Right t) (i : I) : i ∈ spine t := by
  classical
  apply Classical.byContradiction
  intro missing
  let f := fun k => decide (k ≠ i)
  have path : ∀ k, k ∈ spine t → f k = true := by
    intro k hk
    exact decide_eq_true (fun eq => missing (eq ▸ hk))
  have win := (ok f).1 ((onSpine t f path).trans ((ok _).2 (fun _ => rfl))) i
  simp [f] at win

theorem less (t : Tree I) (c : I → Nat) (f : I → Bool) :
    cost c f (chain (spine t)) ≤ cost c f t := by
  induction t with
  | tell => exact Nat.le_refl _
  | ask i no yes _ ih =>
    cases h : f i <;> simp [spine,chain,cost,h,ih]

theorem how (xs : List I) (f : I → Bool) :
    run f (chain xs) = true ↔ ∀ i ∈ xs, f i = true := by
  induction xs with
  | nil => simp [run,chain]
  | cons i l ih =>
    cases h : f i <;> simp [chain,run,h,ih]

variable [DecidableEq I]
-- Discard repeats after the first occurrence, never the first itself.
def once (seen : List I) : List I → List I
  | [] => []
  | i :: xs => if i ∈ seen then once seen xs else i :: once (i :: seen) xs

theorem retained (seen xs : List I) (i : I) :
    i ∈ once seen xs ↔ i ∈ xs ∧ i ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [once]
  | cons x xs ih =>
    by_cases h : x ∈ seen
    · by_cases eq : i = x
      · subst i; simp [once,h,ih]
      · simp [once,h,ih,eq]
    · by_cases eq : i = x
      · subst i; simp [once,h,ih]
      · simp [once,h,ih,eq]

theorem noRepeat (seen xs : List I) : (once seen xs).Nodup := by
  induction xs generalizing seen with
  | nil => simp [once]
  | cons x xs ih =>
    by_cases h : x ∈ seen
    · simpa only [once,ite_eq_left h] using ih seen
    · simp [once,h,retained,ih]

theorem cheaper (seen xs : List I) (c : I → Nat) (f : I → Bool)
    (yes : ∀ k ∈ seen, f k = true) :
    cost c f (chain (once seen xs)) ≤ cost c f (chain xs) := by
  induction xs generalizing seen with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    by_cases h : x ∈ seen
    · simp only [once,ite_eq_left h,chain,cost,yes x h,ite_true]
      exact Nat.le_trans (ih seen yes) (Nat.le_add_left _ _)
    · cases hx : f x with
      | false => simp [once,h,chain,cost,hx]
      | true =>
        have more : ∀ k ∈ x :: seen, f k = true := by
          intro k a
          rcases List.mem_cons.mp a with rfl|b
          · exact hx
          · exact yes k b
        simp [once,h,chain,cost,hx,ih _ more]

theorem dominance (t : Tree I) (ok : Right t) :
    ∃ xs : List I, xs.Nodup ∧ (∀ i, i ∈ xs) ∧ Right (chain xs) ∧
      ∀ c f, cost c f (chain xs) ≤ cost c f t := by
  let xs := once [] (spine t)
  have all : ∀ i, i ∈ xs := fun i => (retained _ _ _).mpr ⟨complete t ok i,by simp⟩
  refine ⟨xs,noRepeat _ _,all,?_,?_⟩
  · intro f
    rw [how]
    exact ⟨fun h i => h i (all i),fun h i _ => h i⟩
  · intro c f
    exact Nat.le_trans (cheaper [] (spine t) c f (by simp)) (less t c f)

open AgeCert
theorem agePolicy (t : Tree Axis)
    (ok : ∀ w, grid w → (run (slot w) t = true ↔
      ImpactAge.before w.1 w.2 ≠ ImpactAge.after w.1 w.2)) :
    ∃ xs : List Axis, xs.Nodup ∧ (∀ i, i ∈ xs) ∧ Right (chain xs) ∧
      ∀ c f, cost c f (chain xs) ≤ cost c f t := by
  apply dominance
  intro f
  obtain ⟨w,d,l⟩ := full f
  rw [← l]
  exact (ok w d).trans (bitMeaning w)

end ShortOrder
