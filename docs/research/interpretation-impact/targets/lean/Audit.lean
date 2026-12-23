import Joint

namespace Audit
open Discover Joint
variable {W A K : Type}

variable [DecidableEq K] (k : W → K) (allow : W → A → Bool)
  (rows : List W) (answers : List A) (i : K)

/-- Obstruction is local to one observed key. Empty answer catalogue or
    inconsistent independent rows must be screened separately. -/
def rejects (xs : List W) : Bool :=
  xs.all (fun x => decide (k x = i)) &&
    answers.all (fun a => xs.any (fun x => !(allow x a)))

def failures := (menus rows).filter (rejects k allow answers i)
def least := best List.length (failures k allow rows answers i)

theorem rejects_iff (full : ∀ a, a ∈ answers) (xs : List W) :
    rejects k allow answers i xs = true ↔ Obstruction k (fun x a => allow x a = true) i xs := by
  simp only [rejects,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.any_eq_true,
    Bool.not_eq_true', Obstruction, Bool.not_eq_true]
  constructor
  · intro h
    exact ⟨h.1,fun a => h.2 a (full a)⟩
  · intro h
    exact ⟨h.1,fun a _ => h.2 a⟩

theorem least_iff (full : ∀ a, a ∈ answers) (xs : List W) :
    xs ∈ failures k allow rows answers i ↔ xs ∈ menus rows ∧
      Obstruction k (fun x a => allow x a = true) i xs := by
  simp only [failures,List.mem_filter,rejects_iff k allow answers i full]

theorem minimum (full : ∀ a, a ∈ answers) (xs : List W)
    (found : least k allow rows answers i = some xs) :
    (xs ∈ menus rows ∧ Obstruction k (fun x a => allow x a = true) i xs) ∧
      ∀ ys ∈ menus rows, Obstruction k (fun x a => allow x a = true) i ys →
        xs.length ≤ ys.length := by
  have b := best_min List.length _ xs found
  exact ⟨(least_iff k allow rows answers i full xs).mp b.1,
     fun ys m o => b.2 _ ((least_iff k allow rows answers i full ys).mpr ⟨m,o⟩)⟩

theorem none_iff (full : ∀ a, a ∈ answers) :
    least k allow rows answers i = none ↔
      ∃ a : A, ∀ x ∈ rows, k x = i → allow x a = true := by
  rw [least,best_none]
  constructor
  · intro empty
    apply Classical.byContradiction
    intro bad
    let ys := rows.filter fun x => decide (k x = i)
    have h : Obstruction k (fun x a => allow x a = true) i ys := by
      refine ⟨fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2,?_⟩
      intro a
      apply Classical.byContradiction
      intro no
      exact bad ⟨a,fun x mem eq => Classical.byContradiction (fun n =>
        no ⟨x,List.mem_filter.mpr ⟨mem,decide_eq_true eq⟩,n⟩)⟩
    have mem := (least_iff k allow rows answers i full ys).mpr ⟨every_selection _ _,h⟩
    simp [empty] at mem
  · rintro ⟨a,h⟩
    cases e : failures k allow rows answers i with
    | nil => rfl
    | cons xs rest =>
      obtain ⟨m,s,ob⟩ := (least_iff k allow rows answers i full xs).mp (by simp [e])
      obtain ⟨x,hx,n⟩ := ob a
      exact (n (h x (only_declared m x hx) (s x hx))).elim

theorem archive_iff (full : ∀ a, a ∈ answers) (domain : ∀ x, x ∈ rows) :
    (∀ j, least k allow rows answers j = none) ↔
    Fits k (fun x a => allow x a = true) := by
  rw [fits_iff]
  constructor
  · intro clear j
    obtain ⟨a,h⟩ := (none_iff k allow rows answers j full).mp (clear j)
    exact ⟨a,fun x => h x (domain x)⟩
  · intro h j
    obtain ⟨a,ha⟩ := h j
    exact (none_iff k allow rows answers j full).mpr ⟨a,fun x _ => ha x⟩

end Audit

#print axioms Audit.rejects_iff
#print axioms Audit.least_iff
#print axioms Audit.minimum
#print axioms Audit.none_iff
#print axioms Audit.archive_iff
