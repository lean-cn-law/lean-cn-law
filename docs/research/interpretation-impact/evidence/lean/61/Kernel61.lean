import Derive61
/-! Compute the least positive rule closure in at most one round per listed head.
Negative literals can test facts; this is not negation by failure on a derived goal. -/
namespace Kernel61
open Derive61
variable {A G : Type} [DecidableEq G]
abbrev Book (A G : Type) := List (G × Rule A G)
def law (book : Book A G) : Norm A G := fun g r => (g,r) ∈ book

def ready (x : A → Bool) (p : G → Bool) (r : Rule A G) : Bool :=
  r.tests.all (fun l => x l.1 == l.2) && (List.finRange r.n).all (fun i => p (r.sub i))

def step (book : Book A G) (x : A → Bool) (p : G → Bool) (g : G) : Bool :=
  p g || book.any (fun m => decide (g = m.1) && ready x p m.2)

variable {book : Book A G} {x : A → Bool} {p q : G → Bool} {g : G}

omit [DecidableEq G] in
theorem ready_iff {r : Rule A G} :
    ready x p r = true ↔ (∀ t ∈ r.tests, x t.1 = t.2) ∧ (∀ i, p (r.sub i) = true) := by
  simp [ready,List.all_eq_true]

theorem step_iff :
    step book x p g = true ↔
    p g = true ∨ ∃ r, law book g r ∧ ready x p r = true := by
  simp only [step,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro (h | ⟨⟨j,r⟩,m,e,t⟩)
    · exact .inl h
    · change g = j at e
      subst j
      exact .inr ⟨r,m,t⟩
  · rintro (h|⟨r,m,t⟩)
    · exact .inl h
    · exact .inr ⟨(g,r),m,rfl,t⟩

def run (book : Book A G) (x : A → Bool) : Nat → G → Bool
 | 0 => fun _ => false
 | n+1 => step book x (run book x n)

theorem sound {n : Nat} (h : run book x n g = true) : Derives (law book) x g := by
  induction n generalizing g with
  | zero => contradiction
  | succ n ih =>
    rcases step_iff.mp h with old|⟨r,m,k⟩
    · exact ih old
    · obtain ⟨lit,sub⟩ := ready_iff.mp k
      exact .step m lit (fun i => ih (sub i))

theorem fixed_complete (stable : step book x p = p)
    (h : Derives (law book) x g) : p g = true := by
  induction h with
  | step m ok _ ih =>
    rw [← stable]
    exact step_iff.mpr (.inr ⟨_,m,ready_iff.mpr ⟨ok,ih⟩⟩)

def remaining (p : G → Bool) : Book A G → Nat
 | [] => 0
 | a::b => remaining p b + (if p a.1 then 0 else 1)

omit [DecidableEq G] in
theorem progress (b : Book A G) (up : ∀ j, p j = true → q j = true) :
    remaining q b ≤ remaining p b ∧
    (remaining q b = remaining p b → ∀ t ∈ b, q t.1 = p t.1) := by
  induction b with
  | nil => simp [remaining]
  | cons a b ih =>
    obtain ⟨le,eq⟩ := ih
    have one := up a.1
    have inc : (if q a.1 then 0 else 1 : Nat) ≤ (if p a.1 then 0 else 1 : Nat) := by
      revert one
      cases p a.1 <;> cases q a.1 <;> simp
    simp only [remaining]
    constructor
    · omega
    · intro h t ht
      rcases List.mem_cons.mp ht with e|e
      · subst t
        have i : (if q a.1 then 0 else 1 : Nat) = (if p a.1 then 0 else 1 : Nat) := by omega
        revert i
        cases p a.1 <;> cases q a.1 <;> simp
      · exact eq (by omega) t e

theorem drops (unstable : step book x p ≠ p) :
    remaining (step book x p) book < remaining p book := by
  obtain ⟨le,eq⟩ := progress (p:=p) (q:=step book x p) book
    (fun _ z => step_iff.mpr (.inl z))
  apply Nat.lt_of_le_of_ne le
  intro h
  apply unstable
  funext j
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro a
    rcases step_iff.mp a with ok|⟨r,m,_⟩
    · exact ok
    · exact (eq h (j,r) m).symm.trans a
  · exact fun a => step_iff.mpr (.inl a)

theorem budget (book : Book A G) (x : A → Bool) (n : Nat) :
    step book x (run book x n) = run book x n ∨
    remaining (run book x n) book + n ≤ book.length := by
  induction n with
  | zero =>
    right
    suffices h : remaining (fun _ => false) book = book.length by simp [run,h]
    induction book with
    | nil => rfl
    | cons a b ih => simp [remaining,ih]
  | succ n ih =>
    by_cases h : step book x (run book x n) = run book x n
    · left; rw [run,h,h]
    · have lt := drops h
      have le := ih.resolve_left h
      right; rw [run]; omega

theorem stable (book : Book A G) (x : A → Bool) :
    step book x (run book x book.length) = run book x book.length := by
  rcases budget book x book.length with ok|h
  · exact ok
  · apply Classical.byContradiction
    intro no
    have lt := drops no
    omega

def answer (book : Book A G) (x : A → Bool) : G → Bool := run book x book.length

theorem exact_result :
    answer book x g = true ↔ Derives (law book) x g :=
  ⟨sound,fixed_complete (stable book x)⟩

theorem exact_tree :
    answer book x g = true ↔ ∃ t : Tree (law book) g, Fits x t :=
  exact_result.trans characterize

theorem explain_drop {y : A → Bool} (k : A → Prop)
    (same : ∀ a, k a → x a = y a) (yes : answer book x g = true)
    (no : answer book y g = false) :
    (∃ t : Tree (law book) g, Fits x t) ∧
    ∀ t : Tree (law book) g, Fits x t →
      ∃ l p, Path l t p ∧ ¬k l.1 ∧ x l.1 = l.2 ∧ y l.1 ≠ l.2 := by
  refine ⟨exact_tree.mp yes, fun t u => missing t u ?_ k same⟩
  intro d
  exact Bool.false_ne_true (no.symm.trans (exact_result.mpr d))

def loop : Book Bool Bool := [(true,⟨[],1,fun _ => true⟩)]
theorem no_self_seed (x : Bool → Bool) : ¬ Derives (law loop) x true := by
  intro h
  have t := exact_result.mpr h
  change false = true at t
  contradiction
end Kernel61
