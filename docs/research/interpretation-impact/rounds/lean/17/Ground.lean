import Std
namespace Ground17
variable {A : Type}
structure Rule (A : Type) where
  src : Nat
  need : List A
  give : A
  deriving Repr

-- A proof tree, with a specific rule from the given book at every node.
inductive Proved (book : List (Rule A)) : A → Prop where
  | via (r : Rule A) (inside : r ∈ book)
      (parents : ∀ a ∈ r.need, Proved book a) : Proved book r.give

def Incl {T : Type} (x y : List T) := ∀ a ∈ x, a ∈ y
theorem extend {u v : List (Rule A)} (le : Incl u v) (a : A)
    (h : Proved u a) : Proved v a := by
  induction h with
  | via r ins _ ih => exact .via r (le _ ins) ih

variable [DecidableEq A]
def ready (s : List A) (r : Rule A) : Bool := r.need.all (fun a => decide (a ∈ s))
def step (book : List (Rule A)) (s : List A) :=
  s ++ ((book.filter (ready s)).map Rule.give).filter (fun a => decide (a ∉ s))
def scan (book : List (Rule A)) : Nat → List A
  | 0 => []
  | n+1 => step book (scan book n)
def close (book : List (Rule A)) := scan book book.length

theorem stepIff (b : List (Rule A)) (s : List A) (a : A) :
    a ∈ step b s ↔ a ∈ s ∨ ∃ r ∈ b, r.give = a ∧ ∀ x ∈ r.need, x ∈ s := by
  simp only [step,List.mem_append,List.mem_filter,List.mem_map,ready,
    List.all_eq_true,decide_eq_true_eq]
  by_cases q : a ∈ s
  · simp [q]
  · simp [q]; grind

theorem scanUp (b : List (Rule A)) (n : Nat) :
    Incl (scan b n) (scan b (n+1)) :=
  fun a h => (stepIff b _ a).mpr (.inl h)
theorem grounded (b : List (Rule A)) (n : Nat) (a : A) (h : a ∈ scan b n) :
    Proved b a := by
  induction n generalizing a with
  | zero => simp [scan] at h
  | succ n ih =>
    rcases (stepIff _ _ _).mp h with old | ⟨r,m,rfl,good⟩
    · exact ih _ old
    · exact .via r m (fun x hx => ih _ (good x hx))

def Saturated (b : List (Rule A)) (s : List A) :=
  ∀ r ∈ b, (∀ a ∈ r.need, a ∈ s) → r.give ∈ s
omit [DecidableEq A] in
theorem least {b : List (Rule A)} {s : List A} (closed : Saturated b s)
    (a : A) (h : Proved b a) : a ∈ s := by
  induction h with
  | via r ins _ ih => exact closed r ins ih

def debt (b : List (Rule A)) (s : List A) :=
  (b.filter (fun r => decide (r.give ∉ s))).length
theorem drops (s t : List A) (le : Incl s t) (b : List (Rule A)) :
    debt b t ≤ debt b s ∧
    ((∃ r ∈ b, r.give ∈ t ∧ r.give ∉ s) → debt b t < debt b s) := by
  induction b with
  | nil => simp [debt]
  | cons r rs ih =>
    obtain ⟨u,v⟩ := ih
    have d (z : List A) : debt (r::rs) z = debt rs z + (if r.give ∈ z then 0 else 1) := by
      by_cases k : r.give ∈ z <;> simp [debt,k]
    rw [d,d]
    have w : (if r.give ∈ t then 0 else 1) ≤ (if r.give ∈ s then 0 else 1) := by
      by_cases k : r.give ∈ s
      · simp [k,le _ k]
      · simp [k]; split <;> omega
    refine ⟨by omega,?_⟩
    rintro ⟨x,h,y,z⟩
    rcases List.mem_cons.mp h with rfl | m
    · simp [y,z]; omega
    · have j := v ⟨x,m,y,z⟩
      omega

theorem bound (b : List (Rule A)) (n : Nat) (bad : ¬ Saturated b (scan b n)) :
    n + debt b (scan b n) ≤ b.length := by
  induction n with
  | zero => simpa [debt] using
      (List.length_filter_le (fun r : Rule A => decide (r.give ∉ scan b 0)) b)
  | succ n ih =>
    have prev : ¬Saturated b (scan b n) := by
      intro c
      apply bad
      exact fun r m p => scanUp b n _ (c r m
        (fun a u => least c a (grounded b _ a (p a u))))
    have h := ih prev
    have witness : ∃ r ∈ b, r.give ∈ scan b (n+1) ∧ r.give ∉ scan b n := by
      apply Classical.byContradiction
      intro no
      exact prev (fun r m k => Classical.byContradiction (fun neg =>
        no ⟨r,m,(stepIff _ _ _).mpr (.inr ⟨r,m,rfl,k⟩),neg⟩))
    have less := (drops _ _ (scanUp b n) b).2 witness
    omega
theorem fixed (b : List (Rule A)) : Saturated b (close b) := by
  intro r m p
  apply Classical.byContradiction
  intro no
  have inv := bound b b.length (fun ok => no (ok r m p))
  have small := (drops _ _ (scanUp b b.length) b).2
    ⟨r,m,(stepIff _ _ _).mpr (.inr ⟨r,m,rfl,p⟩),no⟩
  omega
theorem closeIff (b : List (Rule A)) (a : A) :
    a ∈ close b ↔ Proved b a :=
  ⟨grounded b _ a,least (fixed b) a⟩
theorem firstSource (b : List (Rule A)) (a : A) (h : a ∈ close b) :
    ∃ r ∈ b, r.need = [] := by
  have u := (closeIff _ _).mp h
  clear h
  induction u with
  | via r m _ ih =>
    cases e : r.need with
    | nil => exact ⟨r,m,e⟩
    | cons x xs => exact ih x (by simp [e])
end Ground17

#print axioms Ground17.extend
#print axioms Ground17.stepIff
#print axioms Ground17.scanUp
#print axioms Ground17.grounded
#print axioms Ground17.least
#print axioms Ground17.drops
#print axioms Ground17.bound
#print axioms Ground17.fixed
#print axioms Ground17.closeIff
#print axioms Ground17.firstSource
