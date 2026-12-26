namespace Audit
open Register Robust Ground Complete Expansion
-- If n readings each depart from the target at just one private point, no shorter
-- witness works. This is a lower bound for a single shared identifier query.
def isolated {n : Nat} (i : Option (Fin n)) (x : Fin n) : Bool := decide (i = some x)

theorem tightExact (n : Nat) (xs : List (Fin n)) :
    ¬ realizes isolated ((List.finRange n).map some) none xs ↔
      ∀ x : Fin n, x ∈ xs := by
  constructor
  · intro no x
    apply Classical.byContradiction
    intro miss
    apply no
    refine ⟨some x,List.mem_map.mpr ⟨x,List.mem_finRange x,rfl⟩,?_⟩
    intro y hy
    have ne : x ≠ y := fun eq => miss (eq.symm ▸ hy)
    simp [isolated,ne]
  · rintro all ⟨i,hi,h⟩
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
    have bad := h x (all x)
    simp [isolated] at bad

theorem tightLower (n : Nat) (xs : List (Fin n))
    (h : ¬ realizes isolated ((List.finRange n).map some) none xs) :
    n ≤ xs.length := by
  have sub : List.finRange n ⊆ xs := fun x _ => (tightExact n xs).mp h x
  simpa only [List.length_finRange] using (List.nodup_finRange n).length_le_of_subset sub

theorem tightAttained (n : Nat) :
    ¬ realizes isolated ((List.finRange n).map some) none (List.finRange n) :=
  (tightExact n _).mpr List.mem_finRange

-- Quantification over signed traces. A joint certificate includes inapplicability
-- and uncertainty when those are present in Y.
variable {I F Y : Type}
def accepts (eval : I → F → Y) (r : List I) (xs : List F) (target : F → Y) : Prop :=
  ∃ i ∈ r, ∀ f ∈ xs, eval i f = target f

theorem tracePreserved (eval : I → F → Y) (scope : F → Prop) (old : List I) (r : I) :
    covered eval scope old r ↔
      ∀ xs : List F, (∀ f ∈ xs, scope f) → ∀ t : F → Y,
        accepts eval (r::old) xs t ↔ accepts eval old xs t := by
  constructor
  · rintro ⟨i,hi,h⟩ xs inc t
    constructor
    · rintro ⟨j,hj,hj'⟩
      rcases List.mem_cons.mp hj with e | m
      · subst j
        exact ⟨i,hi,fun f hf => (h f (inc f hf)).trans (hj' f hf)⟩
      · exact ⟨j,m,hj'⟩
    · rintro ⟨j,m,w⟩
      exact ⟨j,List.mem_cons_of_mem _ m,w⟩
  · intro keep
    apply (boundedComplete ..).mpr
    intro xs _ inc
    exact (keep xs inc (eval r)).mp ⟨r,by simp,fun _ _ => rfl⟩

-- A single binary experiment cannot expose two distinct omissions in a registry
-- of at least three readings. Here observer i is the output's Boolean value.
def uniqueAt (obs : I → Bool) (x : I) : Prop := ∀ y, y ≠ x → obs y ≠ obs x
theorem oneAtMost (obs : I → Bool) (x y z : I) (xy : x ≠ y) (zx : z ≠ x) (zy : z ≠ y) :
    ¬ (uniqueAt obs x ∧ uniqueAt obs y) := by
  rintro ⟨u,v⟩
  have a := v x xy
  have b := u z zx
  have c := v z zy
  revert a b c
  cases obs x <;> cases obs y <;> cases obs z <;> decide

-- Individually available entries can still be incompatible as one version.
def joint : Problem Bool Bool 0 :=
  ⟨[false,true],fun _ => [false],fun _ _ => chain 0,fun _ i _ => i⟩
def side (x f : Bool) := if f == x then [true] else []
theorem unionTrap :
    (∀ x, check (add joint (side x)) .every .some .every = some false) ∧
    check (add joint (fun _ => [true])) .every .some .every = some true := by decide

theorem replacement :
    robust {joint with readings := fun _ => [false]} false ∧
    robust {joint with readings := fun _ => [true]} true := by
  constructor
  · refine ⟨by simp [valid,joint],?_⟩
    rintro f i s ⟨_,hi,_⟩
    simpa [joint] using (List.mem_singleton.mp hi)
  · refine ⟨by simp [valid,joint],?_⟩
    rintro f i s ⟨_,hi,_⟩
    simpa [joint] using (List.mem_singleton.mp hi)
end Audit

#print axioms Audit.tightExact
#print axioms Audit.tightLower
#print axioms Audit.tightAttained
#print axioms Audit.tracePreserved
#print axioms Audit.oneAtMost
#print axioms Audit.unionTrap
#print axioms Audit.replacement
