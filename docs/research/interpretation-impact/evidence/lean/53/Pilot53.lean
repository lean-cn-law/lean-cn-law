import Signal53
namespace Pilot53
open Anchor50 Syntax50 Text31 Books51 Lex31 Source48 Verify51 Grid49 Compact30 Limit49
open CnLaw.Examples.GuidingCases Signal53 Joint51 Lookup51

def bothRows (_ : Nat) := [[true],[false]]
def state (x : Bool) := fun _ : Nat => x
def material (x : Bool) : Unit → Bool := fun _ => x
theorem feasible : nested (domain p) := fun _ _ _ _ _ => rfl

theorem gates :
    check p (vector book z [h]) obs 1 1 = true ∧
    check p (vector book z [h]) hidden 1 1 = false ∧
    Lookup51.stop p (vector book z [h]) hidden (transcript hidden (state false)) radius bothRows 0 = true := by
  have v : vector book z [h] = fun x => [!(x 0)] := funext singleBit
  rw [v]
  decide

theorem specific (x : Encounter) :
    release Signal53.all book v R live () (material x.signal) (compiled book x) ∧
    (compiled book x h ↔ stopDuty x = true) ∧
    ∀ y, admits Signal53.all v R live y () (material x.signal) → answer law y = compiled book x := by
  have m : admits Signal53.all v R live x () (material x.signal) :=
    ⟨trivial,rfl,material x.signal,fun _ => rfl,fun _ _ => rfl⟩
  have a := observed _ _ _ _ _ _ _ _ _ _ radius fit registered logged
    (fun n => (widths n).1) feasible ⟨1,gates.1⟩ () _ x m
  exact ⟨a.1,(calibrated x).2,a.2.2⟩

theorem known : reliable Signal53.all (answer law) v R live := by
  apply (whole _ _ _ _ _ _ fit).mpr
  exact (finiteGate _ _ _ _ _ _ _ _ _ _ radius fit registered logged
    (fun n => (widths n).1) feasible).mp ⟨1,gates.1⟩

theorem unknown : ¬reliable Signal53.all (answer law) v R off := by
  intro t
  have g := (transfer _ _ _ _ _ _ _ _ _ _ fit registered missing).mp t
  have e := g (state false) (state true) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  rw [singleBit,singleBit] at e
  cases e

theorem witnessed : ∀ n, ∀ a ∈ bothRows n,
    external Signal53.all law v R off [h] (z (state false)) a := by
  intro n a m
  apply (interpret _ _ _ _ _ _ _ _ _ [h] fit missing (state false) (fun _ => rfl) _).mp
  simp only [bothRows,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact ⟨state false,⟨fun _ => rfl,fun _ => rfl⟩,singleBit _⟩
  · exact ⟨state true,⟨fun _ => rfl,fun _ => rfl⟩,singleBit _⟩

theorem twoComplete :
    ∀ a, listed [h] (bothRows 0) a ↔
      ∃ w, valid Signal53.all R w ∧ packet v off w = packet v off (z (state false)) ∧
        answer law w.1 = a :=
  fullSets _ _ _ _ _ _ _ _ _ _ radius bothRows fit missing registered
    (fun i => (widths i).2) (state false) (fun _ => rfl) witnessed 0 gates.2.2

/-- Acceptance of the subset test alone would also accept malformed data. -/
def inflated (_ : Nat) := [[true],[false],[true,true]]
theorem fakeInner :
    Lookup51.stop p (vector book z [h]) hidden (transcript hidden (state false)) radius inflated 0 = true ∧
    ¬external Signal53.all law v R off [h] (z (state false)) [true,true] := by
  constructor
  · rw [show vector book z [h] = fun x => [!(x 0)] from funext singleBit]
    decide
  · intro e
    obtain ⟨u,_,t⟩ := (interpret _ _ _ _ _ _ _ _ _ [h] fit missing (state false)
      (fun _ => rfl) _).mpr e
    rw [singleBit] at t
    have absurd := congrArg List.length t
    cases absurd

def key (x : Ledger51.Entry Signal53.all R [h]) := x.1.val.1.signal
def rep (a : Bool) : Receipt51.State Signal53.all R := ⟨z (state a),trivial,fun _ => rfl⟩

theorem goodKeys : Ledger51.keys Signal53.all v R live [h] key := by
  intro x y
  have one : x.2 = y.2 := Subtype.ext ((List.mem_singleton.mp x.2.property).trans
    (List.mem_singleton.mp y.2.property).symm)
  constructor
  · intro e
    refine ⟨(Separate47.sameKey _ _ _ _ _).mpr ⟨rfl,?_⟩,one⟩
    exact fun q _ => (x.1.property.2 q).trans (e.trans (y.1.property.2 q).symm)
  · rintro ⟨e,_⟩
    have d := ((Separate47.sameKey _ _ _ _ _).mp e).2 () trivial
    exact (x.1.property.2 ()).symm.trans (d.trans (y.1.property.2 ()))

theorem twoKeys : Ledger51.reps Signal53.all v R live := by
  refine ⟨[rep false,rep true],?_⟩
  intro x
  refine ⟨rep x.val.1.signal,?_,?_⟩
  · cases x.val.1.signal <;> simp
  · exact (Separate47.sameKey _ _ _ _ _).mpr ⟨rfl,fun q _ => x.property.2 q⟩

theorem recordable : Ledger51.certified Signal53.all law R [h] key false [] :=
  (Ledger51.realizable _ _ _ _ _ _ _ _ _ _ fit registered goodKeys
    ⟨h,List.mem_cons_self⟩).mpr ⟨known,twoKeys⟩

theorem rows :
    (Ledger51.rows Signal53.all book R [h] [rep false,rep true]).map (fun r => (key r.1,r.2)) =
       [(false,true),(true,false)] := by decide

def six := [Motion.walking,Motion.haltedByCar,Motion.waiting].flatMap fun m =>
  [false,true].map fun s => (Encounter.mk m s,material s)

theorem minimum :
    (Bridge52.optimize book [h] [()] (fun _ => 1) six).map Prod.fst = some 1 ∧
    (Bridge52.optimize book [h] [] (fun _ => 1) six).isSome = false := by decide
end Pilot53

#print axioms Pilot53.feasible
#print axioms Pilot53.gates
#print axioms Pilot53.specific
#print axioms Pilot53.known
#print axioms Pilot53.unknown
#print axioms Pilot53.witnessed
#print axioms Pilot53.twoComplete
#print axioms Pilot53.fakeInner
#print axioms Pilot53.goodKeys
#print axioms Pilot53.twoKeys
#print axioms Pilot53.recordable
#print axioms Pilot53.rows
#print axioms Pilot53.minimum
