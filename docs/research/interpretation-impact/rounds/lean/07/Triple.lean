-- A compression theorem for a rich Boolean family.
-- Closure under "which old observations agree on both rows" suffices.
namespace Triple
variable {I F : Type}
def completeRows (old : List I) (obs : I → F → Bool) (scope : F → Prop) : Prop :=
  ∀ v : I → Bool, ∃ x, scope x ∧ ∀ i ∈ old, obs i x = v i

def combines (old : List I) (obs : I → F → Bool) (scope : F → Prop)
    (target : F → Bool) : Prop :=
  ∀ x, scope x → ∀ y, scope y → ∃ z, scope z ∧ ∀ i ∈ old,
    obs i z = true ↔ (obs i x = target x ∧ obs i y = target y)

def triples (old : List I) (obs : I → F → Bool) (scope : F → Prop)
    (target : F → Bool) : Prop :=
  ∀ x, scope x → ∀ y, scope y → ∀ z, scope z → ∃ i ∈ old,
    obs i x = target x ∧ obs i y = target y ∧ obs i z = target z

theorem sufficientClosure {old : List I} {obs : I → F → Bool} {scope : F → Prop}
    (rich : completeRows old obs scope) (target : F → Bool) :
    combines old obs scope target := by
  intro x _ y _
  obtain ⟨z,hz,h⟩ := rich (fun i => (obs i x == target x) && (obs i y == target y))
  exact ⟨z,hz,fun i hi => by rw [h i hi]; simp⟩

theorem compress {old : List I} {obs : I → F → Bool} {scope : F → Prop}
    {target : F → Bool} (one : ∃ f, scope f) (closed : combines old obs scope target)
    (pass : triples old obs scope target) (xs : List F) (inside : ∀ x ∈ xs, scope x) :
    ∃ z, scope z ∧ ∀ i ∈ old, obs i z = target z → ∀ x ∈ xs, obs i x = target x := by
  induction xs with
  | nil =>
    obtain ⟨z,hz⟩ := one
    exact ⟨z,hz,by simp⟩
  | cons x tail ih =>
    have hx := inside x (by simp)
    obtain ⟨y,hy,sy⟩ := ih (fun f mf => inside f (by simp [mf]))
    obtain ⟨z,hz,h⟩ := closed x hx y hy
    obtain ⟨k,hk,hxk,hyk,hzk⟩ := pass x hx y hy z hz
    have yes : target z = true := hzk.symm.trans ((h k hk).mpr ⟨hxk,hyk⟩)
    refine ⟨z,hz,?_⟩
    intro i hi eq f hf
    obtain ⟨ex,ey⟩ := (h i hi).mp (eq.trans yes)
    rcases List.mem_cons.mp hf with e|m
    · exact e.symm ▸ ex
    · exact sy i hi ey f m

theorem tripleExact {old : List I} {obs : I → F → Bool} {scope : F → Prop}
    {target : F → Bool} (one : ∃ f, scope f) (closed : combines old obs scope target) :
    triples old obs scope target ↔ ∃ i ∈ old, ∀ f, scope f → obs i f = target f := by
  constructor
  · intro pass
    apply Classical.byContradiction
    intro ne
    let extended : Option I → F → Bool := fun i f =>
      match i with | some j => obs j f | none => target f
    have sep : ∀ i ∈ old.map some, ∃ f, scope f ∧ extended i f ≠ extended none f := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      apply Classical.byContradiction
      intro no
      exact ne ⟨j,hj,fun f hf => Classical.byContradiction (fun bad => no ⟨f,hf,bad⟩)⟩
    obtain ⟨xs,_,inc,miss⟩ := Register.shortWitness extended scope none (old.map some) sep
    obtain ⟨z,hz,h⟩ := compress one closed pass xs inc
    obtain ⟨i,hi,yes,_⟩ := pass z hz z hz z hz
    exact miss ⟨some i,List.mem_map.mpr ⟨i,hi,rfl⟩,h i hi yes⟩
  · rintro ⟨i,hi,h⟩ x hx y hy z hz
    exact ⟨i,hi,h x hx,h y hy,h z hz⟩

def vote (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

theorem majorityPairs : ∀ a b c x y z : Bool,
    (a = vote a b c ∧ x = vote x y z) ∨ (b = vote a b c ∧ y = vote x y z) ∨
    (c = vote a b c ∧ z = vote x y z) := by decide
end Triple

namespace FullMeeting
open Matrix Meeting Triple
def fromVector (b : Id6 → Bool) : RecallCase :=
  { charterWitness with
    councilConvenes := .ofBool (b 0)
    charterConvenes := .ofBool (b 1)
    supervisoryConvenes := .ofBool (b 2)
    orderedConvenes := .ofBool (b 3)
    membersSelfConvene := .ofBool (b 4)
    selfConvocationQualified := .established
    representativeAssembly := .established
    charterConfersRecall := .established
    representativesConvene := .ofBool (b 5)
    representativeCount := 60
    representativeYes := 40 }


theorem bits (b : Id6 → Bool) (i : Id6) : bit (fromVector b) i = b i := by
  match i with
  | ⟨0,_⟩ =>
    change decide (value (fromVector b) 0 = .established) = b 0
    unfold fromVector
    cases b 0 <;> rfl
  | ⟨1,_⟩ =>
    change decide (value (fromVector b) 1 = .established) = b 1
    unfold fromVector
    cases b 1 <;> rfl
  | ⟨2,_⟩ =>
    change decide (value (fromVector b) 2 = .established) = b 2
    unfold fromVector
    cases b 2 <;> rfl
  | ⟨3,_⟩ =>
    change decide (value (fromVector b) 3 = .established) = b 3
    unfold fromVector
    cases b 3 <;> rfl
  | ⟨4,_⟩ =>
    change decide (value (fromVector b) 4 = .established) = b 4
    unfold fromVector
    cases b 4 <;> rfl
  | ⟨5,_⟩ =>
    change decide (value (fromVector b) 5 = .established) = b 5
    unfold fromVector
    cases b 5 <;> rfl

def pool (c : RecallCase) : Prop := ∃ b, c = fromVector b
def column (i : Id6) (c : RecallCase) : Bool := bit c i
def six := List.finRange 6

theorem rich : completeRows six column pool := by
  intro b
  exact ⟨fromVector b,⟨b,rfl⟩,fun i _ => bits b i⟩

theorem completeTest (t : RecallCase → Bool) :
    triples six column pool t ↔ ∃ i ∈ six, ∀ c, pool c → column i c = t c :=
  tripleExact ⟨fromVector (fun _ => false),funIntro⟩ (sufficientClosure rich t)
  where funIntro : pool (fromVector (fun _ => false)) := ⟨_,rfl⟩

def synthetic (c : RecallCase) : Bool := vote (bit c 0) (bit c 1) (bit c 2)

theorem majorityHidden (x y : RecallCase) :
    ∃ i ∈ six, column i x = synthetic x ∧ column i y = synthetic y := by
  rcases majorityPairs (bit x 0) (bit x 1) (bit x 2) (bit y 0) (bit y 1) (bit y 2)
    with one|two|three
  · exact ⟨0,List.mem_finRange _,one⟩
  · exact ⟨1,List.mem_finRange _,two⟩
  · exact ⟨2,List.mem_finRange _,three⟩

theorem switchesInPool (k : Nat) : pool (switches k) :=
  ⟨fun i => k.testBit i.val,rfl⟩

theorem majorityExposed : ¬ triples six column pool synthetic := by
  intro all
  obtain ⟨i,_,h⟩ := (completeTest synthetic).mp all
  have mismatch : ∀ j : Id6,
      column j (switches (2^j.val)) ≠ synthetic (switches (2^j.val)) := by decide
  exact mismatch i (h _ (switchesInPool _))
end FullMeeting

#print axioms Triple.sufficientClosure
#print axioms Triple.compress
#print axioms Triple.tripleExact
#print axioms Triple.majorityPairs
#print axioms FullMeeting.bits
#print axioms FullMeeting.rich
#print axioms FullMeeting.completeTest
#print axioms FullMeeting.majorityHidden
#print axioms FullMeeting.switchesInPool
#print axioms FullMeeting.majorityExposed
