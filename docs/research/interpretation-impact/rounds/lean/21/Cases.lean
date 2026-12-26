namespace Case21
open Link21 Score21 Risk21
open CnLaw.Semantics.TortLiabilityBoundaries CnLaw.Semantics.PropertyOvercharge
open CnLaw.Examples.GuidingCases

theorem entry (c r f h a : Bool) :
    recourseAgainstThirdParty (safetyObligationOutcome c r f h a) =
      (c && r && f && h && a) := by
  cases c <;> cases r <;> cases f <;> cases h <;> cases a <;> rfl

def gate := safetyObligationOutcome true true true true true
def supported (o : LiabilityOutcome) (k : Key Bool Bool) (t : Nat)
    (r : Record Bool Bool) :=
  recourseAgainstThirdParty o = true ∧ linked k t r
def claim : Key Bool Bool := ⟨false,true,false⟩

theorem requiresEvent :
    recourseAgainstThirdParty gate = true ∧
    supported gate claim 2 ⟨claim,1⟩ ∧
    ¬supported gate claim 2 ⟨claim,2⟩ ∧
    ¬supported gate claim 2 ⟨⟨false,true,true⟩,1⟩ ∧
    ¬supported gate claim 2 ⟨⟨true,false,false⟩,1⟩ := by
  exact ⟨rfl,⟨rfl,rfl,by decide⟩,fun h => (Link21.after claim 2).1 h.2,
    fun h => incident claim true (by decide) 1 2 h.2,
    fun h => swapped claim (by decide) 1 2 h.2⟩

theorem typeAlone :
    ¬ ∃ classify : LiabilityOutcome → Prop,
      ∀ r, classify gate ↔ supported gate claim 2 r := by
  rintro ⟨c,h⟩
  exact requiresEvent.2.2.1 ((h _).mp ((h _).mpr requiresEvent.2.1))

def exempt (g : Bool) := selfRiskParticipantOutcome true true true false g
theorem otherParty (g : Bool) :
    exempt g ≠ exempt (!g) := by cases g <;> decide

def signal (sender receiver : Bool) := (!sender) && receiver
theorem direction90 :
    stopDuty ⟨.waiting,signal false true⟩ ≠ stopDuty ⟨.waiting,signal true false⟩ ∧
    assess90 none = none := by decide

def consent (platform contract : Bool) : Option Bool := some (platform || contract)
def routeAt (p c : Bool) := route189 {sample189 with consent := consent p c}
theorem provenance189 :
    routeAt false false = .mayConsiderBenefit ∧ routeAt false true = .outside ∧
    routeAt true false = .outside ∧
    route189 {sample189 with consent := none} = .missing := by decide

open AdjustmentReading Evidence
def panel : List (Evidence × Evidence) :=
  [(.no,.no),(.no,.unknown),(.no,.yes),(.unknown,.no),(.unknown,.unknown),(.unknown,.yes),
   (.yes,.no),(.yes,.unknown),(.yes,.yes)]
def fee (i : AdjustmentReading) (p : Evidence × Evidence) :=
  illegalCharge i {Fee.witness with collectiveDecision := p.1, existingTermImplementation := p.2}
def mixed (p : Evidence × Evidence) :=
  if p == (.no,.yes) then fee existingTerm p else fee strict p
def matchRow (i : AdjustmentReading) (p : Evidence × Evidence) :=
  decide (fee i p = mixed p)
def bothReadings := [strict,existingTerm]
def agree (i : AdjustmentReading) := points panel (matchRow i)
theorem pairGap :
    errors panel (fee strict) (fee existingTerm) = 3 ∧
    errors panel mixed (fee strict) = 1 ∧ errors panel mixed (fee existingTerm) = 2 := by decide

theorem noPerfect (f : Evidence × Evidence → Evidence) :
    1 < errors panel f (fee strict) ∨ 1 < errors panel f (fee existingTerm) :=
  forced panel _ _ f 1 (by rw [pairGap.1]; decide)

theorem score :
    points panel (fun x => bothReadings.all (fun i => matchRow i x)) = 6 ∧
    lo bothReadings agree 9 = 7 ∧ hi bothReadings agree = 8 ∧
    points panel (fun x => bothReadings.any (fun i => matchRow i x)) = 9 := by decide

theorem conflict :
    (∀ p, ∃ i, fee i p = mixed p) ∧ ¬∃ i, ∀ p ∈ panel, fee i p = mixed p := by
  constructor
  · intro p
    unfold mixed
    split
    · exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
  · rintro ⟨i,h⟩
    have e := (zero panel (fee i) mixed).mpr h
    cases i <;> revert e <;> decide
end Case21

#print axioms Case21.entry
#print axioms Case21.requiresEvent
#print axioms Case21.typeAlone
#print axioms Case21.otherParty
#print axioms Case21.direction90
#print axioms Case21.provenance189
#print axioms Case21.pairGap
#print axioms Case21.noPerfect
#print axioms Case21.score
#print axioms Case21.conflict
