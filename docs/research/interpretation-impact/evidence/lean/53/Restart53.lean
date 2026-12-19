import Spine53
namespace Restart53
open Rank53 Spine53
variable {X Y K C : Type} [DecidableEq K] (k : X → K) (f : X → Y) (xs : List X)
    (code : X → C) (choose : C → X) (cs : List C)

structure Contracts : Prop where
  cover : ∀ x ∈ xs, code x ∈ cs
  valid : ∀ c ∈ cs, choose c ∈ xs
  identity : ∀ x ∈ xs, k (choose (code x)) = k x
  carried : ∀ x ∈ xs, f (choose (code x)) = f x

theorem shrink (e : Contracts k f xs code choose cs) :
    agree (edges (k ∘ choose) cs) (f ∘ choose) ↔ stable xs k f := by
  rw [accurate]
  constructor
  · intro s x mx y my eq
    have d : k (choose (code x)) = k (choose (code y)) :=
      (e.identity x mx).trans (eq.trans (e.identity y my).symm)
    exact (e.carried x mx).symm.trans
      ((s _ (e.cover _ mx) _ (e.cover _ my) d).trans (e.carried y my))
  · exact fun s a ma b mb => s _ (e.valid _ ma) _ (e.valid _ mb)

variable {Z F : Type}
def reusable (old : Z → F) (oldKey : Z → C) (evidence : X → Z) (mapOut : F → Y) :=
  ∀ x ∈ xs, ∀ y ∈ xs, code x = code y →
    oldKey (evidence x) = oldKey (evidence y) ∧
    f x = mapOut (old (evidence x)) ∧ f y = mapOut (old (evidence y))

omit [DecidableEq K] in
theorem transport (old : Z → F) (oldKey : Z → C) (evidence : X → Z) (mapOut : F → Y)
    (previous : ∀ a b, oldKey a = oldKey b → old a = old b)
    (change : reusable f xs code old oldKey evidence mapOut) :
    stable xs code f := by
  intro x mx y my e
  obtain ⟨eq,h,g⟩ := change x mx y my e
  exact h.trans ((congrArg mapOut (previous _ _ eq)).trans g.symm)

def fail [DecidableEq Y] := (edges k xs).find? fun p => decide (f p.1 ≠ f p.2)
theorem noFailure [DecidableEq Y] : fail k f xs = none ↔ stable xs k f := by
  rw [fail,List.find?_eq_none,← accurate]
  simp [agree]

theorem localized [DecidableEq Y] (p : X × X) (h : fail k f xs = some p) :
    p.1 ∈ xs ∧ p.2 ∈ xs ∧ k p.1 = k p.2 ∧ f p.1 ≠ f p.2 := by
  have m : p ∈ edges k xs := List.mem_of_find?_eq_some h
  have ne : f p.1 ≠ f p.2 :=
    of_decide_eq_true (List.find?_some (p := fun u : X × X => decide (f u.1 ≠ f u.2))
      (a := p) (l := edges k xs) h)
  have st : stable xs k k := fun _ _ _ _ e => e
  have eq := (accurate k xs k).mpr st p m
  refine ⟨?_,?_,eq,ne⟩
  · clear h eq st
    induction xs with
    | nil => cases m
    | cons a xs ih =>
      rw [edges] at m
      split at m
      · exact List.mem_cons_of_mem _ (ih m)
      · rcases List.mem_cons.mp m with rfl|u
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih u)
  · clear h eq st
    induction xs with
    | nil => cases m
    | cons a xs ih =>
      rw [edges] at m
      split at m
      · exact List.mem_cons_of_mem _ (ih m)
      · rename_i y e
        rcases List.mem_cons.mp m with rfl|u
        · exact List.mem_cons_of_mem _ (someCase k a xs y e).1
        · exact List.mem_cons_of_mem _ (ih u)

/-- One known field being stable does not license omitting another. -/
theorem invalidContraction :
    let sameKey := fun _ : Bool => ()
    let kept := fun _ : Bool => false
    let ids := [true,false]
    agree (edges (sameKey ∘ kept) [false]) (id ∘ kept) ∧
      ¬stable ids sameKey (id : Bool → Bool) := by
  intro k c l
  exact ⟨fun _ h => (List.not_mem_nil h).elim,fun h => Bool.false_ne_true
    (h false (by simp [l]) true (by simp [l]) rfl)⟩
end Restart53

#print axioms Restart53.shrink
#print axioms Restart53.transport
#print axioms Restart53.noFailure
#print axioms Restart53.localized
#print axioms Restart53.invalidContraction
