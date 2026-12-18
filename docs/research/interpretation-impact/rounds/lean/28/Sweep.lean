namespace Sweep30
open Observe30 CnLaw.Examples.GuidingCases CnLaw.Interpretation
def vals : List (Option Bool) := [none,some false,some true]
def inputs : Nat → List (List (Option Bool))
  | 0 => [[]]
  | n+1 => vals.flatMap fun a => (inputs n).map (a :: ·)
def code : Option Bool → Nat
  | none => 3
  | some false => 1
  | some true => 2
def mapWidth (n : Nat) := (inputs n).map fun row => code (reduce row)
def feed (x : Stream189) : List (Option Bool) := [x.activeExclusive,x.similarElsewhere,
  x.consent.map Bool.not,x.reductionRequested,x.lossHardToDetermine,x.benefitEstablished]
def project (r : Stream189) := route189 r == .mayConsiderBenefit
def complete (xs : List (Option Bool)) := xs.map fun x => x == some true
theorem current (r : Stream189) :
    project r = true ↔ all (complete (feed r)) = true := by
  rw [show (project r = true) ↔ _ from
     (show project r = true ↔ route189 r = .mayConsiderBenefit by simp [project])]
  rw [Bridge27.benefit]
  rcases r with ⟨a,b,c,d,e,f⟩
  rcases c with _|(_|_) <;> simp [all,complete,feed]

theorem incomplete :
    let r := {sample189 with benefitEstablished := none}
    project r = false ∧ reduce (feed r) = none ∧
    route189 r = .benefitEvidenceNeeded := by decide
theorem decisive :
    let r := {sample189 with consent := some true, benefitEstablished := none}
    project r = false ∧ reduce (feed r) = some false ∧ route189 r = .outside := by decide

def widths : List Nat := [5,5,6,1,6,3]
#eval "possible:" ++ reprStr (widths.map mapWidth)
end Sweep30

#print axioms Sweep30.current
#print axioms Sweep30.incomplete
#print axioms Sweep30.decisive
