import FastTrace
namespace Trial
open Trace46 Audit46 OpenExt
abbrev Q := Fin 3
def roots : List Q := [0,1,2]
def allOne : List (List Q) := [[],[0],[1],[2]]
def direct (i e : Q) : Prop := i = e
def duplicates (i _e : Q) : Prop := i = 0
instance : DecidableRel direct := fun i e => inferInstanceAs (Decidable (i = e))
instance : DecidableRel duplicates := fun i _ => inferInstanceAs (Decidable (i = 0))
instance covered (d : Q → Q → Prop) [DecidableRel d] (l : List Q) (q : Q) :
    Decidable (Groups48.hit d l q) := inferInstanceAs (Decidable (∃ i ∈ l, d i q))

open Classical in
noncomputable def answer (x : State Unit) := decide (x ())
def place (w : Bool) : State Unit := fun _ => w = true
noncomputable def sample (held : Q → Bool) (checks : List Bool) :
    Packet Unit Unit Bool Q Bool where
  domain := fun _ => True
  source := fun _ p => p = ⟨[()],[]⟩
  truth := answer
  seen := fun w _ => answer w
  kind := fun v _ => v = true
  heads := [()]
  model := ⟨fun b _ => b,id,roots,fun _ => 1⟩
  rows := [false,true]
  atRow := place
  held := held
  history := checks

theorem typed (held : Q → Bool) (checks : List Bool) :
    Evidence (sample held checks) := by
  classical
  have eq (x : State Unit) : place (answer x) = x := by
    funext a
    cases a
    simp [place,answer]
  have legit (b : Bool) : answer (place b) = b := by cases b <;> simp [answer,place]
  have ref (w : State Unit) (j : Unit ⊕ Q) :
      Gives (sample held checks).source j w ↔ answer w = true := by
    change Gives (JointRows.mirror Unit) () w ↔ _
    rw [JointRows.reflects]
    simp [answer]
  refine ⟨⟨1,0,?_,?_,?_⟩,?_,?_,fun _ _ => trivial,?_⟩
  · intro j p h
    change p = ⟨[()],[]⟩ at h
    subst p
    exact Nat.le_refl _
  · intro j w h
    exact (JointRows.simple Unit).2 () w h
  · intro x _ _ _ a
    exact ⟨x,trivial,a,fun _ z => z,answer x,by
      change answer x ∈ [false,true]
      cases answer x <;> simp,eq x⟩
  · intro x y h
    have := h () (by simp [sample])
    cases x <;> cases y <;> simp_all [sample]
  · intro w _ j _
    rw [ref]
    cases j <;> exact Iff.rfl
  · intro w _ j _
    rw [ref]
    change _ ↔ answer (place w) = true
    rw [legit]
    cases j <;> exact Iff.rfl

theorem allMasks (held : Q → Bool) (checks : List Bool) (d : Q → Q → Prop) :
    catalog (sample held checks) d 1 allOne := by
  refine ⟨by decide,?_⟩
  intro xs h
  have m : xs ∈ allOne := by
    match xs with
    | [] => simp [allOne]
    | [a] => exact (show ∀ z : Q, [z] ∈ allOne by decide) a
    | a::b::t => simp at h
  exact ⟨xs,m,fun _ _ u => u⟩

def allOn : Q → Bool := fun _ => true
def loseThird : Q → Bool := fun i => i != 2

theorem contrast :
    quick (sample allOn [true]) direct allOne = true ∧
    quick (sample allOn [true]) duplicates allOne = false ∧
    quick (sample loseThird [true]) direct allOne = false ∧
    quick (sample allOn [false,true]) direct allOne = false := by decide

theorem realizable : gate (sample allOn [true]) direct allOne = true :=
  (sameDecision _ direct 1 (typed allOn [true]) _ (allMasks _ _ _)).mp contrast.1

theorem obstructed : ¬ unique (sample allOn [true]) (damage duplicates 1) := by
  intro h
  have t := (fast _ duplicates 1 (typed allOn [true]) _ (allMasks _ _ _)).mpr h
  have n : pairTest (sample allOn [true]) duplicates allOne = false := by decide
  exact Bool.noConfusion (n.symm.trans t)
end Trial
