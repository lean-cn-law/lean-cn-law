namespace Align34
variable {A : Type} [DecidableEq A]
def inject (a t : List A) (i : Nat) := a.take i ++ t ++ a.drop i
def sites (a t b : List A) :=
  (List.range (a.length + 1)).filter fun i => decide (inject a t i = b)
theorem exactSites (a t b : List A) (i : Nat) :
    i ∈ sites a t b ↔ i ≤ a.length ∧ inject a t i = b := by
  simp [sites,Nat.lt_succ_iff]
theorem keepsAll (l t r : List A) :
    l.length ∈ sites (l ++ r) t (l ++ t ++ r) := by
  rw [exactSites]
  simp [inject]
theorem allExplained (a t b : List A) (i : Nat) :
    i ∈ sites a t b ↔ ∃ l r, a = l ++ r ∧ b = l ++ t ++ r ∧ i = l.length := by
  constructor
  · intro h
    obtain ⟨le,k⟩ := (exactSites _ _ _ _).mp h
    exact ⟨a.take i,a.drop i,(List.take_append_drop _ _).symm,k.symm,
      by simp [List.length_take,Nat.min_eq_left le]⟩
  · rintro ⟨l,r,rfl,rfl,rfl⟩
    exact keepsAll l t r
theorem noWrongLength (a t b : List A) (i : Nat) (m : i ∈ sites a t b) :
    b.length = a.length + t.length := by
  obtain ⟨l,r,rfl,rfl,rfl⟩ := (allExplained _ _ _ _).mp m
  simp only [List.length_append]
  omega
theorem ambiguity (w : A) : sites [w] [w] [w,w] = [0,1] := by
  simp [sites,List.range_succ,inject]
omit [DecidableEq A] in
theorem noLocator (w : A) :
    ¬∃ f : List A → List A → Nat, ∀ l r, f (l ++ r) (l ++ [w] ++ r) = l.length := by
  rintro ⟨f,h⟩
  have p := h [] [w]
  have q := h [w] []
  simp at p q
  exact Nat.zero_ne_one (p.symm.trans q)
theorem wrongMarker : sites [false] [true] [false,false] = [] := by decide
theorem original : sites [true,false] [true] [true,false] = [] := by decide
end Align34

#print axioms Align34.exactSites
#print axioms Align34.keepsAll
#print axioms Align34.allExplained
#print axioms Align34.noWrongLength
#print axioms Align34.ambiguity
#print axioms Align34.noLocator
#print axioms Align34.wrongMarker
#print axioms Align34.original
