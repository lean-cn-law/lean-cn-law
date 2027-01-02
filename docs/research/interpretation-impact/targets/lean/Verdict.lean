import Audit

namespace Verdict
open Joint
inductive Status where
  | empty | inconsistent | forced | mixed | safe
  deriving DecidableEq, Repr

variable {W A K : Type} [DecidableEq W] [DecidableEq A] [DecidableEq K]
variable (k : W → K) (r : W → A → Bool) (ws : List W) (ys : List A)

def live (f : W → A → Bool) (xs : List W) (as' : List A) :=
  xs.all fun x => as'.any fun a => f x a

def feasible := ws.all fun x => ys.any fun a =>
  ws.all fun z => !(decide (k z = k x)) || r z a

def uniform := ws.all fun x => ws.all fun y =>
  decide (x = y) || !(decide (k x = k y)) ||
  ys.all fun a => ys.all fun b => !r x a || !r y b || decide (a = b)

def classify : Status :=
  if ws.isEmpty then .empty
  else if !live r ws ys then .inconsistent
  else if !feasible k r ws ys then .forced
  else if uniform k r ws ys then .safe else .mixed

variable (dw : ∀ w, w ∈ ws) (da : ∀ a, a ∈ ys)

include dw da in
omit [DecidableEq W] [DecidableEq A] in
theorem live_iff :
    live r ws ys = true ↔ ∃ f, Supports (fun x a => r x a = true) f := by
  simp only [live,List.all_eq_true,List.any_eq_true]
  constructor
  · intro h
    exact ⟨fun x => Classical.choose (h x (dw x)),fun x => (Classical.choose_spec (h x (dw x))).2⟩
  · rintro ⟨f,h⟩ x _
    exact ⟨f x,da _,h x⟩

include dw da in
omit [DecidableEq W] [DecidableEq A] in
theorem feasible_iff (fallback : A) :
    feasible k r ws ys = true ↔ Fits k (fun x a => r x a = true) := by
  simp only [feasible,List.all_eq_true,List.any_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',decide_eq_false_iff_not]
  rw [fits_iff]
  constructor
  · intro g i
    by_cases occ : ∃ x, k x = i
    · obtain ⟨x,rfl⟩ := occ
      obtain ⟨a,_,pa⟩ := g x (dw x)
      exact ⟨a,fun z eq => (pa z (dw z)).resolve_left (fun n => n eq)⟩
    · exact ⟨fallback,fun x e => (occ ⟨x,e⟩).elim⟩
  · intro h x _
    obtain ⟨a,ok⟩ := h (k x)
    refine ⟨a,da a,fun z _ => ?_⟩
    by_cases e : k z = k x
    · exact .inr (ok z e)
    · exact .inl e

include dw da in
theorem uniform_iff (sat : ∃ f, Supports (fun x a => r x a = true) f) :
    uniform k r ws ys = true ↔
      ∀ f, Supports (fun x a => r x a = true) f → Exact k f := by
  rw [robust _ _ sat]
  simp only [uniform,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    Bool.not_eq_true',decide_eq_false_iff_not]
  constructor
  · intro g x y ne e a b ra rb
    have h := (g x (dw x) y (dw y)).resolve_left
      (fun z => z.elim ne (fun q => q e))
    simpa [ra,rb] using h a (da a) b (da b)
  · intro g x _ y _
    by_cases xy : x = y
    · exact .inl (.inl xy)
    by_cases e : k x = k y
    · refine .inr (fun a _ b _ => ?_)
      by_cases ra : r x a = true
      · by_cases rb : r y b = true
        · exact .inr (g x y xy e a b ra rb)
        · exact .inl (.inr (by simpa using rb))
      · exact .inl (.inl (by simpa using ra))
    · exact .inl (.inr e)

def Matches (key : W → K) (R : W → A → Prop) : Status → Prop
  | .empty => ¬ Nonempty W
  | .inconsistent => Nonempty W ∧ ¬ ∃ f, Supports R f
  | .forced => Nonempty W ∧ (∃ f, Supports R f) ∧ ∀ f, Supports R f → ¬ Exact key f
  | .mixed => Nonempty W ∧ (∃ f, Supports R f ∧ Exact key f) ∧ (∃ f, Supports R f ∧ ¬ Exact key f)
  | .safe => Nonempty W ∧ (∃ f, Supports R f) ∧ ∀ f, Supports R f → Exact key f

include dw da in
theorem classify_sound (fallback : A) :
    Matches k (fun x a => r x a = true) (classify k r ws ys) := by
  unfold classify
  by_cases e : ws.isEmpty = true
  · rw [ite_eq_left e]
    rintro ⟨x⟩
    have m := dw x
    simp [List.isEmpty_iff.mp e] at m
  rw [ite_eq_right e]
  have present : Nonempty W := by
    cases ws with
    | nil => simp at e
    | cons x _ => exact ⟨x⟩
  by_cases l : live r ws ys = true
  · rw [ite_eq_right (by simp [l])]
    have sat := (live_iff r ws ys dw da).mp l
    have ok := (feasible_iff k r ws ys dw da fallback).trans
      (possible k (fun x a => r x a = true) fallback)
    by_cases f : feasible k r ws ys = true
    · rw [ite_eq_right (by simp [f])]
      have un := uniform_iff k r ws ys dw da sat
      by_cases u : uniform k r ws ys = true
      · rw [ite_eq_left u]
        exact ⟨present,sat,un.mp u⟩
      · rw [ite_eq_right u]
        refine ⟨present,ok.mp f,?_⟩
        apply Classical.byContradiction
        intro no
        exact u (un.mpr (fun z hz => Classical.byContradiction (fun n => no ⟨z,hz,n⟩)))
    · rw [ite_eq_left (by simpa using f)]
      exact ⟨present,sat,fun z hz h => f (ok.mpr ⟨z,hz,h⟩)⟩
  · rw [ite_eq_left (by simpa using l)]
    exact ⟨present,fun s => l ((live_iff r ws ys dw da).mpr s)⟩

omit [DecidableEq W] [DecidableEq A] [DecidableEq K] in
theorem unique (key : W → K) (R : W → A → Prop) {s t : Status}
    (hs : Matches key R s) (ht : Matches key R t) : s = t := by
  cases s <;> cases t <;> first | rfl | (simp only [Matches] at hs ht; grind)

include dw da in
theorem complete (fallback : A) (s : Status) :
    classify k r ws ys = s ↔ Matches k (fun x a => r x a = true) s := by
  have h := classify_sound k r ws ys dw da fallback
  exact ⟨fun e => e ▸ h,fun m => unique _ _ h m⟩

end Verdict

#print axioms Verdict.live_iff
#print axioms Verdict.feasible_iff
#print axioms Verdict.uniform_iff
#print axioms Verdict.classify_sound
#print axioms Verdict.unique
#print axioms Verdict.complete
