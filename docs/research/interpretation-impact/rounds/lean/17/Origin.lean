namespace Origin17
open Ground17 Space17
variable {A I : Type}
-- The independent predicate P may also contain credentials that are not output slots.
def Preserves (b : List (Rule A)) (P : A → Prop) :=
  ∀ r ∈ b, (∀ a ∈ r.need, P a) → P r.give
def Entry (b : List (Rule A)) (P U : A → Prop) :=
  ∃ r ∈ b, U r.give ∧ P r.give ∧ ∀ a ∈ r.need, P a ∧ ¬U a
def NoIslands (b : List (Rule A)) (P : A → Prop) :=
  ∀ U : A → Prop, (∃ x, P x ∧ U x) → Entry b P U

theorem sound {b : List (Rule A)} {P : A → Prop} (localOK : Preserves b P)
    (x : A) (proof : Proved b x) : P x := by
  induction proof with
  | via r m _ ih => exact localOK _ m ih

theorem external (b : List (Rule A)) (U : A → Prop) (x : A)
    (h : Proved b x) (u : U x) : Entry b (Proved b) U := by
  induction h with
  | via r m p ih =>
    by_cases inside : ∃ a ∈ r.need, U a
    · obtain ⟨a,t,v⟩ := inside
      exact ih a t v
    · exact ⟨r,m,u,.via r m p,fun a k => ⟨p a k,fun v => inside ⟨a,k,v⟩⟩⟩

theorem obstruction (b : List (Rule A)) (P : A → Prop) :
    ¬ Entry b P (fun z => ¬Proved b z) := by
  rintro ⟨r,m,out,_,ok⟩
  exact out (.via r m (fun a h => Classical.byContradiction (ok a h).2))

theorem characterize (b : List (Rule A)) (P : A → Prop) :
    (∀ a, Proved b a ↔ P a) ↔ Preserves b P ∧ NoIslands b P := by
  constructor
  · intro eq
    constructor
    · exact fun r m p => (eq _).mp (.via r m (fun a k => (eq _).mpr (p _ k)))
    · rintro U ⟨a,ok,w⟩
      obtain ⟨r,m,k,h,e⟩ := external b U a ((eq a).mpr ok) w
      exact ⟨r,m,k,(eq _).mp h,fun x i => ⟨(eq _).mp (e x i).1,(e x i).2⟩⟩
  · rintro ⟨valid,entry⟩ a
    exact ⟨sound valid _,fun pa => Classical.byContradiction (fun h =>
      obstruction b P (entry (fun z => ¬Proved b z) ⟨a,pa,h⟩))⟩

-- A lower rank for each premise is an alternative sufficient certificate.
theorem rankEnough (b : List (Rule A)) (P : A → Prop) (rank : A → Nat)
    (src : ∀ a, P a → ∃ r ∈ b, r.give = a ∧ ∀ x ∈ r.need, P x ∧ rank x < rank a) :
    ∀ a, P a → Proved b a := by
  have aux (n : Nat) (a : A) (h : P a) (e : rank a < n) : Proved b a := by
    induction n generalizing a with
    | zero => omega
    | succ n ih =>
      obtain ⟨r,m,rfl,d⟩ := src a h
      exact .via r m (fun x k => ih x (d x k).1 (Nat.lt_of_lt_of_le (d x k).2 (by omega)))
  exact fun a h => aux (rank a+1) a h (Nat.lt_succ_self _)

variable [DecidableEq A] [DecidableEq I]
theorem independent (tag : A → Option I) (keys : List I) (vs : List (Veto A))
    (b : List (Rule A)) (P : A → Prop) (valid : Preserves b P) (entry : NoIslands b P)
    (xs : List A) : xs ∈ generate tag keys vs b ↔ Fits tag keys vs P P xs := by
  have eq := (characterize b P).mpr ⟨valid,entry⟩
  rw [exactSpace]
  exact ⟨more (fun a => (eq a).mp) (fun a => (eq a).mpr),
    more (fun a => (eq a).mpr) (fun a => (eq a).mp)⟩

-- Without an external premise both sides of a cycle can point at one another.
def loop : List (Rule Bool) := [⟨1,[true],false⟩,⟨2,[false],true⟩]
theorem cyclic :
    (∀ x, ∃ r ∈ loop, r.give = x) ∧ close loop = [] ∧
    ¬NoIslands loop (fun _ => True) := by
  refine ⟨?_,by decide,?_⟩
  · intro x
    cases x
    · exact ⟨⟨1,[true],false⟩, by simp [loop],rfl⟩
    · exact ⟨⟨2,[false],true⟩, by simp [loop],rfl⟩
  · intro n
    have e := (characterize loop (fun _ => True)).mpr ⟨fun _ _ _ => trivial,n⟩
    have m := (closeIff loop true).mpr ((e true).mpr trivial)
    exact (by decide : true ∉ close loop) m
theorem seeded (x : Bool) : x ∈ close (⟨3,[],true⟩ :: loop) := by
  cases x <;> decide
end Origin17

#print axioms Origin17.sound
#print axioms Origin17.external
#print axioms Origin17.obstruction
#print axioms Origin17.characterize
#print axioms Origin17.rankEnough
#print axioms Origin17.independent
#print axioms Origin17.cyclic
#print axioms Origin17.seeded
