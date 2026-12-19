namespace Box23
open Bound23 Kernel23
variable {X Y α : Type} {mix : X → X → X → Bool}
structure Region {Z : Type} (m : Z → Z → Z → Bool) where
  test : Z → Bool
  closed : ∀ x y z, test x = true → test y = true → m x y z = true → test z = true

def conj (p q : Region mix) : Region mix where
  test x := p.test x && q.test x
  closed := by
    intro x y z a b h
    simp only [Bool.and_eq_true] at a b ⊢
    exact ⟨p.closed x y z a.1 b.1 h,q.closed x y z a.2 b.2 h⟩

def anyRow (m : X → X → X → Bool) : Region m := ⟨fun _ => true,fun _ _ _ _ _ _ => rfl⟩

def field [DecidableEq α] (m : X → X → X → Bool) (atField : X → α)
    (proj : ∀ x y z, m x y z = true → allowed (atField x) (atField y) (atField z) = true)
    (vs : List α) : Region m where
  test x := decide (atField x ∈ vs)
  closed x y z a b h := combine _ _ _ (fun t => decide (t ∈ vs)) (proj x y z h) a b

def results (r : List (Region mix × Y)) (x : X) :=
  r.map (fun p => (p.1.test x,p.2))

theorem certify [DecidableEq Y] (f : X → Y) (r : List (Region mix × Y))
    (ok : ∀ x, verified (f x) (results r x) = true) :
    valid f mix r (fun p x => p.1.test x = true) Prod.snd := by
  refine ⟨?_,?_,?_⟩
  · intro x
    have e := (Kernel23.exact _ _).mp (ok x) (f x)
    obtain ⟨p,m,k⟩ := List.mem_map.mp (e.mpr rfl)
    exact ⟨p,m,congrArg Prod.fst k⟩
  · intro p m x h
    apply Eq.symm
    apply ((Kernel23.exact _ _).mp (ok x) p.2).mp
    exact List.mem_map.mpr ⟨p,m,by simp [h]⟩
  · exact fun p _ x y z a b h => p.1.closed x y z a b h
end Box23

#print axioms Box23.certify
