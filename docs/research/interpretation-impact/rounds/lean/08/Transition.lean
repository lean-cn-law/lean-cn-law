namespace Transition
open Realizable
variable {S I : Type}
def put (a : S → Prop) (s : S) (on : Prop) (x : S) :=
  (x = s ∧ on) ∨ (x ≠ s ∧ a x)

def leastBefore (needs : Req I S) (p q : I → Prop) (s : S) (x : S) :=
  must needs p x ∨ (x ≠ s ∧ must needs q x)

def possible (needs : Req I S) (preYes preNo postYes postNo : I → Prop)
    (s : S) (on : Prop) (a : S → Prop) :=
  conforms needs preYes preNo a ∧ conforms needs postYes postNo (put a s on)

theorem priorBound (needs : Req I S) (p n q m : I → Prop) (s : S) (on : Prop)
    (a : S → Prop) (h : possible needs p n q m s on a) :
    sub (leastBefore needs p q s) a := by
  rintro x (b|⟨ne,b⟩)
  · exact (minimal _ _ _).mp h.1.1 x b
  · rcases (minimal _ _ _).mp h.2.1 x b with direct | other
    · exact False.elim (ne direct.1)
    · exact other.2

theorem eventExact (needs : Req I S) (p n q m : I → Prop) (s : S) (on : Prop)
    (cap : (S → Prop) → Prop) (mono : downward cap) :
    (∃ a, cap a ∧ possible needs p n q m s on a) ↔
      cap (leastBefore needs p q s) ∧ possible needs p n q m s on (leastBefore needs p q s) := by
  constructor
  · rintro ⟨a,ok,h⟩
    have least := priorBound _ _ _ _ _ _ _ _ h
    have post : sub (put (leastBefore needs p q s) s on) (put a s on) := by
      rintro x (now|⟨ne,old⟩)
      · exact .inl now
      · exact .inr ⟨ne,least x old⟩
    refine ⟨mono _ a least ok,⟨?_,?_⟩,⟨?_,?_⟩⟩
    · exact fun i hi x hx => .inl ⟨i,hi,hx⟩
    · exact fun i hi active => h.1.2 i hi (fun x hx => least x (active x hx))
    · intro i hi x hx
      rcases h.2.1 i hi x hx with now|⟨ne,_⟩
      · exact .inl now
      · exact .inr ⟨ne,.inr ⟨ne,i,hi,hx⟩⟩
    · exact fun i hi active => h.2.2 i hi (fun x hx => post x (active x hx))
  · exact fun h => ⟨_,h⟩

open External Dependency
def step (d : Susp Risk) (s : Risk) (off : Bool) : Susp Risk :=
  fun x => if x = s then off else d x

theorem stepBridge (d : Susp Risk) (s : Risk) (off : Bool) :
    available (step d s off) = put (available d) s (off = false) := by
  funext x
  apply propext
  by_cases e : x = s <;> simp [e,available,step,put]

def observed (u : Chart) (d : Susp Risk) := pack (check u d)
theorem twoHistories :
    observed star (paused 1) = observed star (paused 3) ∧
    observed star (step (paused 1) 0 false) = 7 ∧
    observed star (step (paused 3) 0 false) = 6 ∧
    observed star (paused 15) = observed star (paused 1) ∧
    observed star (step (paused 15) 0 false) = 0 := by decide

theorem cannotUpdate :
    ¬ ∃ t : Nat → Nat, ∀ d : Susp Risk, t (observed star d) = observed star (step d 0 false) := by
  rintro ⟨t,h⟩
  have wrong := (h (paused 1)).symm.trans ((congrArg t twoHistories.1).trans (h (paused 3)))
  rw [twoHistories.2.1,twoHistories.2.2.1] at wrong
  contradiction
end Transition

#print axioms Transition.priorBound
#print axioms Transition.eventExact
#print axioms Transition.stepBridge
#print axioms Transition.twoHistories
#print axioms Transition.cannotUpdate
