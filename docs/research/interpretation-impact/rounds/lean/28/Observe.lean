namespace Observe30
open CnLaw.Interpretation CnLaw.Interpretation.NodeObservation
def may (value : Option Bool) (x : Bool) : Prop := value = none ∨ value = some x
def reduce : List (Option Bool) → Option Bool
  | [] => some true
  | a::xs => andKnown a (reduce xs)
def extend : List (Option Bool) → List Bool → Prop
  | [], [] => True
  | a::xs,b::ys => may a b ∧ extend xs ys
  | _,_ => False
def all : List Bool → Bool
  | [] => true
  | x::xs => x && all xs

theorem pair (a b : Option Bool) (out : Bool) :
    may (andKnown a b) out ↔ ∃ x y, may a x ∧ may b y ∧ (x && y) = out := by
  rcases a with _|(_|_) <;> rcases b with _|(_|_) <;> cases out <;> simp only [may] <;> decide

theorem exact (xs : List (Option Bool)) (b : Bool) :
    may (reduce xs) b ↔ ∃ ys, extend xs ys ∧ all ys = b := by
  induction xs generalizing b with
  | nil =>
    constructor
    · intro p
      exact ⟨[],trivial,by simpa [may,reduce,all] using p⟩
    · rintro ⟨ys,m,e⟩
      cases ys with
      | nil => exact .inr (congrArg some e)
      | cons => exact False.elim m
  | cons a xs ih =>
    rw [reduce,pair]
    constructor
    · rintro ⟨x,y,p,q,rfl⟩
      obtain ⟨ys,h,rfl⟩ := (ih y).mp q
      exact ⟨x::ys,⟨p,h⟩,rfl⟩
    · rintro ⟨ys,h,rfl⟩
      cases ys with
      | nil => exact False.elim h
      | cons x ys => exact ⟨x,all ys,h.1,(ih _).mpr ⟨ys,h.2,rfl⟩,rfl⟩

theorem known (xs : List (Option Bool)) (b : Bool) (h : reduce xs = some b)
    (ys : List Bool) (r : extend xs ys) : all ys = b := by
  have p := (exact xs _).mpr ⟨ys,r,rfl⟩
  simp [may,h] at p
  exact p.symm

theorem openBoth (xs : List (Option Bool)) (h : reduce xs = none) (b : Bool) :
    ∃ ys, extend xs ys ∧ all ys = b := (exact xs b).mp (.inl h)

theorem correlated :
    reduce [none,none] = none ∧ (∀ b : Bool, all [b,!b] = false) := by
  exact ⟨rfl,by decide⟩
theorem noCase (d : Nat) (P : Prop) : ¬ConclusionAt ([] : List (Candidate Unit)) d () P := by
  simp [ConclusionAt]
theorem emptyChain : reduce [] = some true := rfl
end Observe30

#print axioms Observe30.pair
#print axioms Observe30.exact
#print axioms Observe30.known
#print axioms Observe30.openBoth
#print axioms Observe30.correlated
#print axioms Observe30.noCase
#print axioms Observe30.emptyChain
