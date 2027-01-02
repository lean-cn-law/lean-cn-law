import Question58
namespace Reduct58
open Local58 Decide58
variable {F V : Type} [DecidableEq F]

def Pivotal (run : Env F → V) (a : F) :=
  ∃ u, run (setAt a false u) ≠ run (setAt a true u)

theorem atSame {a : F} {u : Env F} {b : Bool} (h : u a = b) : setAt a b u = u := by
  funext c
  by_cases k : c = a
  · subst c
    simp [setAt,h]
  · simp [setAt,k]

theorem harmless {run : Env F → V} {a : F} (no : ¬ Pivotal run a) (u : Env F) (v : Bool) :
    run u = run (setAt a v u) := by
  have e : run (setAt a false u) = run (setAt a true u) :=
    Classical.byContradiction fun h => no ⟨u,h⟩
  cases h : u a <;> cases v
  · rw [atSame h]
  · rw [← e,atSame h]
  · rw [e,atSame h]
  · rw [atSame h]

-- Hybrid inputs are legitimate here because the domain is a product.
theorem necessarySufficient (run : Env F → V) (all kept : List F) (dep : Depends all run) :
    Depends kept run ↔ ∀ a ∈ all, Pivotal run a → a ∈ kept := by
  constructor
  · rintro safe a _ ⟨u,diff⟩
    apply Classical.byContradiction
    intro miss
    apply diff
    apply safe
    intro b hb
    have ne : b ≠ a := fun e => miss (e ▸ hb)
    simp [setAt,ne]
  · intro h u v agree
    suffices ∀ rest : List F, ∀ w : Env F, SameOn kept w v →
        (∀ a ∈ all, a ∉ rest → w a = v a) → run w = run v from
      this all u agree (fun _ m n => False.elim (n m))
    intro rest
    induction rest with
    | nil =>
      intro w _ eq
      exact dep _ _ (fun a m => eq a m (by simp))
    | cons a t ih =>
      intro w old eq
      have step : run w = run (setAt a (v a) w) := by
        by_cases ma : a ∈ all
        · by_cases piv : Pivotal run a
          · rw [atSame (old a (h a ma piv))]
          · exact harmless piv w _
        · apply dep
          intro b mb
          have ne : b ≠ a := fun e => ma (e ▸ mb)
          simp [setAt,ne]
      apply step.trans
      apply ih
      · intro b mb
        by_cases e : b = a
        · simp [setAt,e]
        · simp [setAt,e,old b mb]
      · intro b mb miss
        by_cases e : b = a
        · simp [setAt,e]
        · simp [setAt,e,eq b mb (by simp [e,miss])]

variable [DecidableEq V]
def useful (run : Env F → V) (xs : List F) (a : F) :=
  (tables xs).any fun u => decide (run (setAt a false u) ≠ run (setAt a true u))

def reduce (run : Env F → V) (xs : List F) :=
  xs.eraseDups.filter (useful run xs.eraseDups)

theorem usefulIff (run : Env F → V) (xs : List F) (dep : Depends xs run) (a : F) :
    useful run xs a = true ↔ Pivotal run a := by
  rw [useful,List.any_eq_true]
  constructor
  · rintro ⟨u,_,m⟩
    exact ⟨u,of_decide_eq_true m⟩
  · rintro ⟨u,diff⟩
    obtain ⟨v,m,e⟩ := covers xs u
    have shared (b : Bool) : run (setAt a b u) = run (setAt a b v) := by
      apply dep
      intro c mc
      simp [setAt,e c mc]
    refine ⟨v,m,decide_eq_true ?_⟩
    exact fun bad => diff ((shared false).trans (bad.trans (shared true).symm))

theorem minimum (run : Env F → V) (xs : List F) (dep : Depends xs run) (kept : List F) :
    Depends kept run ↔ reduce run xs ⊆ kept := by
  have h : Depends xs.eraseDups run :=
    fun u v eq => dep u v (fun a m => eq a (by simpa using m))
  rw [necessarySufficient run xs.eraseDups kept h]
  constructor
  · intro must a m
    obtain ⟨i,p⟩ := List.mem_filter.mp m
    exact must a i ((usefulIff run _ h a).mp p)
  · intro incl a i p
    exact incl (List.mem_filter.mpr ⟨i,(usefulIff run _ h a).mpr p⟩)

def fromGuard (p : Question58.Q F) := reduce (fun w => Question58.answer w p) (Question58.support p)

theorem guardIff (p : Question58.Q F) (kept : List F) :
    Depends kept (fun w => Question58.answer w p) ↔ fromGuard p ⊆ kept :=
  minimum _ _ (fun u v h => Question58.congr u v p h) kept

-- In a constrained domain two different single columns can both be minimal.
def ok (x : Env Bool) := x false = x true
def enough (kept : List Bool) :=
  ∀ x y, ok x → ok y → SameOn kept x y → x false = y false
theorem notProduct : enough [false] ∧ enough [true] ∧ ¬ enough [] := by
  refine ⟨fun _ _ _ _ e => e _ (by simp),fun _ _ h g e =>
    h.trans ((e _ (by simp)).trans g.symm),?_⟩
  intro h
  have c : false = true := h (fun _ => false) (fun _ => true) rfl rfl (by simp [SameOn])
  cases c
end Reduct58
#print axioms Reduct58.atSame
#print axioms Reduct58.harmless
#print axioms Reduct58.necessarySufficient
#print axioms Reduct58.usefulIff
#print axioms Reduct58.minimum
#print axioms Reduct58.guardIff
#print axioms Reduct58.notProduct
