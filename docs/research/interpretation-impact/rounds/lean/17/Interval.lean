namespace Interval17
open Ground17 Space17
variable {A I : Type} [DecidableEq A] [DecidableEq I]
variable (tag : A → Option I) (keys : List I) (vs : List (Veto A))
variable (lo hi : List (Rule A)) (xs : List A)

theorem sandwich {b : List (Rule A)} (l : Incl lo b) (h : Incl b hi) :
    (xs ∈ proposals tag keys vs lo hi → xs ∈ generate tag keys vs b) ∧
    (xs ∈ generate tag keys vs b → xs ∈ proposals tag keys vs hi lo) := by
  simp only [generate,proposalsIff]
  exact ⟨more (extend l) (extend h),more (extend h) (extend l)⟩

-- With both extreme books feasible, robust membership needs exactly two tests.
theorem endpoints (le : Incl lo hi) :
    xs ∈ proposals tag keys vs lo hi ↔
      xs ∈ generate tag keys vs lo ∧ xs ∈ generate tag keys vs hi := by
  constructor
  · intro p
    exact ⟨(sandwich tag keys vs lo hi xs (fun _ m => m) le).1 p,
      (sandwich tag keys vs lo hi xs le (fun _ m => m)).1 p⟩
  · rintro ⟨m,n⟩
    have a := (exactSpace _ _ _ _ _).mp m
    have z := (exactSpace _ _ _ _ _).mp n
    exact (proposalsIff _ _ _ _ _ _).mpr ⟨a.1,a.2.1,z.2.2⟩

theorem robust (le : Incl lo hi) :
    xs ∈ proposals tag keys vs lo hi ↔
      ∀ b, Incl lo b → Incl b hi → xs ∈ generate tag keys vs b := by
  constructor
  · exact fun a _ l h => (sandwich tag keys vs lo hi xs l h).1 a
  · intro h
    exact (endpoints tag keys vs lo hi xs le).mpr
      ⟨h lo (fun _ m => m) le,h hi le (fun _ m => m)⟩

-- Arbitrary external correlations are enforced before taking unions.
def joint (worlds : List (List (Rule A))) :=
  worlds.flatMap (generate tag keys vs)
theorem jointIff (worlds : List (List (Rule A))) :
    xs ∈ joint tag keys vs worlds ↔
    ∃ b ∈ worlds, LegalIn tag keys vs b xs := by
  simp only [joint,List.mem_flatMap,exactSpace]

-- A single optional source provides both the positive and the ban.
def slot (a : Bool) : Option Unit := if a then some () else none
def veto : List (Veto Bool) := [⟨false,[true]⟩]
def mixed : List (Rule Bool) := [⟨1,[],true⟩,⟨2,[true],false⟩]
def locked : List (Rule Bool) := [⟨2,[true],false⟩]
theorem spurious :
    [true] ∈ proposals slot [()] veto mixed locked ∧
    [true] ∉ joint slot [()] veto [locked,mixed] := by decide
-- Even allowing any book containing the mandatory rule cannot rescue the reading.
theorem impossible (b : List (Rule Bool)) (h : Incl locked b) :
    [true] ∉ generate slot [()] veto b := by
  intro m
  have v := (exactSpace _ _ _ _ _).mp m
  have good := v.2.1 true (by simp)
  have cut : Proved b false := Proved.via ⟨2,[true],false⟩
    (h _ (by simp [locked])) (by simpa using good)
  exact v.2.2 ⟨⟨false,[true]⟩,by simp [veto],cut,by simp⟩

-- May-membership can be invisible from BOTH endpoints.
def middle : List (Rule Bool) := [⟨1,[],true⟩]
theorem interior :
    [true] ∉ generate slot [()] veto [] ∧
    [true] ∈ generate slot [()] veto middle ∧
    [true] ∉ generate slot [()] veto mixed ∧
    [true] ∈ joint slot [()] veto [[],middle,locked,mixed] := by decide

-- With mutually exclusive sources the apparent lower bound need not be tight.
theorem linked :
    [true] ∉ proposals slot [()] [] [] [⟨1,[],true⟩,⟨2,[],true⟩] ∧
    [true] ∈ generate slot [()] [] [⟨1,[],true⟩] ∧
    [true] ∈ generate slot [()] [] [⟨2,[],true⟩] := by decide
end Interval17

#print axioms Interval17.sandwich
#print axioms Interval17.endpoints
#print axioms Interval17.robust
#print axioms Interval17.jointIff
#print axioms Interval17.spurious
#print axioms Interval17.impossible
#print axioms Interval17.interior
#print axioms Interval17.linked
