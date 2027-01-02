namespace Tests18
open Independent18 CnLaw.Semantics.PropertyOvercharge CnLaw.Examples.GuidingCases
open AdjustmentReading Evidence
-- The left input has no authorizing vote, the right one has unknown vote.
def options : List (List Evidence) := [[.yes,.no],[.unknown,.no]]
def consistent : List Evidence → Bool
  | [x,y] => decide ((x = .no) ↔ (y = .no))
  | _ => false
def oracle := make options consistent
def fee (a : AdjustmentReading) :=
  [illegalCharge a Fee.witness, illegalCharge a {Fee.witness with collectiveDecision := .unknown}]
theorem property (xs : List Evidence) :
    xs ∈ oracle ↔ ∃ a : AdjustmentReading, fee a = xs := by
  have pair : oracle = [fee strict,fee existingTerm] := by decide
  rw [pair]
  constructor
  · intro h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    exact h.elim (fun v => ⟨strict,v.symm⟩) (fun v => ⟨existingTerm,v.symm⟩)
  · rintro ⟨a,rfl⟩
    cases a <;> decide
theorem feeGap :
    diff oracle [fee strict] [fee strict] = [[.no,.no]] ∧
    diff [fee strict] [fee strict] [fee strict] = [] ∧
    diff (grid options) [fee strict] [fee existingTerm] = [[.yes,.no],[.no,.unknown]] := by decide

-- A yes/no trace alone loses the distinctions inside the routes.
def road (s : Option Bool) := assess90 s
def settlement (p : Bool) := fits166 {gc166 with badFaithFound := p}
def water (n : Nat) := range42 .enclosureOrReclamation base178 (n*base178)
def benefit (c : Option Bool) := route189 {sample189 with consent := c}
theorem case90gap :
    diff [some true,some false,none] [road (some false),road (some true)]
      [road (some true),road (some false)] = [none] := by decide
theorem case166gap :
    diff [true,false] [settlement true] [settlement true] = [settlement false] ∧
    settlement false = false := by decide
theorem case178gap :
    diff [[Check.inRange,Check.inRange]]
      [[range42 .ordinaryIllegalOccupation base178 fine178,
        range42 .ordinaryIllegalOccupation base178 (16*base178)]]
      [[.inRange,.outOfRange]] = [[water 15,water 16]] ∧
    range42 .ordinaryIllegalOccupation base178 fine178 = water 15 ∧
    range42 .ordinaryIllegalOccupation base178 (16*base178) ≠ water 16 := by decide
theorem case189gap :
    diff [.mayConsiderBenefit,.outside,.missing]
      [benefit (some false),benefit (some true)] [.mayConsiderBenefit,.outside]
      = [benefit none] ∧ benefit none = .missing := by decide

-- A positive signal alone cannot define the duty. The exception must be represented.
open Synthesis18
def observed (s : Bool) (_ : Unit) := s
def explicitAbsence (s : Bool) (_ : Unit) := !s
def duty (s : Bool) := stopDuty ⟨.waiting,s⟩
theorem wrongPolarity :
    ¬ ∃ e, ∀ s ∈ [false,true], eval observed s e = duty s := by
  apply (obstruction observed [()] (by simp) duty [false,true]).mpr
  exact ⟨false,true,by simp,by simp,fun _ p => by simp [observed] at p,rfl,rfl⟩
theorem repaired : ∃ e, ∀ s ∈ [false,true], eval explicitAbsence s e = duty s :=
  ⟨.atom (),fun _ _ => rfl⟩

-- Knowing only the agreement of both fee bands at 15 cannot identify the 16-fold decision.
def ladder (n : Nat) (_ : Unit) := decide (n ≤ 15)
def at15 (_n : Nat) := true
theorem newProbe :
    ∃ p q, Frontier18.agrees ladder at15 [15] p ∧ Frontier18.agrees ladder at15 [15] q ∧
      eval ladder 16 p ≠ eval ladder 16 q := by
  apply Frontier18.two ladder [()] (by simp) at15 [15] (fun _ _ _ _ _ _ => rfl) 16
  · rintro ⟨x,h,_,v⟩
    rw [List.mem_singleton.mp h] at v
    have := v () rfl
    contradiction
  · exact fun _ _ _ => rfl
end Tests18

#print axioms Tests18.property
#print axioms Tests18.feeGap
#print axioms Tests18.case90gap
#print axioms Tests18.case166gap
#print axioms Tests18.case178gap
#print axioms Tests18.case189gap
#print axioms Tests18.wrongPolarity
#print axioms Tests18.repaired
#print axioms Tests18.newProbe
