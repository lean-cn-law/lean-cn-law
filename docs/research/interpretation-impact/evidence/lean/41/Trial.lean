import Crossing
import Applications
import Optimum
namespace Trial41
open CnLaw.Examples.GuidingCases Crossing41 Min41 CnLaw.Semantics.LiquidatedDamagesAdjustment
def eqv (x y : Encounter) := x.signal == y.signal
def sample := select Encounter.signal eqv six
theorem least90 :
    sample = [invited] ∧ Order41.decides relation (fun x => stopDuty x = true) (· ∈ sample) ∧
      ∀ qs : List Encounter, Order41.decides relation (fun x => stopDuty x = true)
        (· ∈ qs) → sample.length ≤ qs.length := by
  let r := fun x => stopDuty x = true
  have t (x : Encounter) : x.signal = true ↔ Order41.top relation r x := by
    constructor
    · intro h
      exact ⟨⟨trivial,by unfold r stopDuty; cases x.motion <;> simp [h]⟩,
        fun _ _ e => Eq.symm e⟩
    · intro a
      by_cases e : x.signal = true
      · exact e
      · exact (a.1.2 (by unfold r stopDuty; cases x.motion <;> simp [e])).elim
  have b (x y : Encounter) : eqv x y = true ↔ Min41.same relation x y := by
    simp [eqv,Min41.same,relation]
    exact Eq.symm
  have low : Order41.good r relation.low := fun _ h => h.elim
  have c := optimum relation r Encounter.signal eqv t b six
    (by rintro ⟨m,s⟩ _; cases m <;> cases s <;> decide) low
  exact ⟨by decide,c.1,fun qs q => c.2 qs fun y ok e =>
    (q _ y (Order41.safeModel _ _ low).1 ok e).mp (Order41.safeModel _ _ low).2⟩

def trit : Nat → Option Bool
  | 0 => none
  | 1 => some false
  | _ => some true
def digit (i j : Nat) := trit ((i / 3^j) % 3)
def input (i : Nat) : Stream189 :=
  ⟨digit i 0,digit i 1,digit i 2,digit i 3,digit i 4,digit i 5⟩
def letter : Route189 → Char
  | .missing => 'M'
  | .outside => 'O'
  | .breachOnly => 'B'
  | .benefitEvidenceNeeded => 'E'
  | .mayConsiderBenefit => 'A'
def bit (b : Bool) := if b then '1' else '0'
def ld (i : Nat) : LdAdjustmentInput :=
  ⟨some 130,100,match i%3 with | 0 => .none | 1 => .increase | _ => .decrease,
    i ≥ 6, i % 6 ≥ 3,none⟩

#eval IO.println ("traffic=" ++ String.ofList (six.map fun x => bit (stopDuty x)))
#eval IO.println ("stream=" ++ String.ofList ((List.range 729).map fun i => letter (route189 (input i))))
#eval IO.println ("cut=" ++ String.ofList ((List.range 5).flatMap fun l =>
  (List.range 4).map fun s => bit (isExcessiveLd (13*(l+1)+s-1) (10*(l+1)))))
#eval IO.println ("denial=" ++ String.ofList ((List.range 12).map fun i => bit (ordinarilyDenyReduction (ld i))))
end Trial41

#print axioms Trial41.least90
