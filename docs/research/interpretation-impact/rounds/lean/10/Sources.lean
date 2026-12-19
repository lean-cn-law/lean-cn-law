namespace CnLaw.Semantics.ConsumerFraud
def additionalFen (priceFen : Nat) : Nat := max (3 * priceFen) 50000
end CnLaw.Semantics.ConsumerFraud

namespace CnLaw.Semantics.AnnualLeave
inductive AnnualLeaveBand where
  | five
  | ten
  | fifteen

def AnnualLeaveBand.days : AnnualLeaveBand → Nat
  | .five => 5
  | .ten => 10
  | .fifteen => 15
end CnLaw.Semantics.AnnualLeave

namespace CnLaw.Semantics.AnnualLeaveExclusion
open CnLaw.Semantics.AnnualLeave

def bandFor (years : Nat) : Option AnnualLeaveBand :=
  if years = 0 then none else if years < 10 then some .five
  else if years < 20 then some .ten else some .fifteen

def sickLimit : AnnualLeaveBand → Nat
  | .five => 2
  | .ten => 3
  | .fifteen => 4

structure Leave where
  personalDays : Nat
  sickMonths : Nat

def currentGround (b : AnnualLeaveBand) (holiday : Nat) (noDeduction : Bool)
    (total : Leave) : Bool :=
  decide (b.days < holiday ∨ (20 ≤ total.personalDays ∧ noDeduction = true) ∨
    sickLimit b ≤ total.sickMonths)
end CnLaw.Semantics.AnnualLeaveExclusion

namespace CnLaw.Semantics.CriminalProbation
structure Term where
  pronounced : Nat
  finalAt : Nat
  last : Nat
  ordered : pronounced ≤ finalAt
  duration : finalAt < last

def inside (t : Term) (i : Nat) : Bool :=
  decide (t.finalAt ≤ i ∧ i ≤ t.last)

inductive Rule where
  | law | administrativeRegulation | departmentSupervision | judgmentProhibition
  deriving DecidableEq, Repr

/-- A verified offence. Unadjudicated status at discovery concerns the earlier offence. -/
structure Crime where
  act : Nat
  found : Nat
  unadjudicated : Bool
  chronology : act ≤ found

inductive Event where
  | crime (c : Crime)
  | breach (rule : Rule) (act : Nat) (serious : Bool)
  | clearRecord

inductive Ground where
  | newOffence | omittedOffence
  deriving DecidableEq, Repr

inductive Outcome where
  | revokeJudgeCombine69 (ground : Ground)
  | revokeExecuteOriginal
  | communityCorrection
  | announceNonExecution
  | outsideScope
  deriving DecidableEq, Repr

def assess (t : Term) (expired : Bool) : Event → Outcome
  | .crime c =>
    if inside t c.act then .revokeJudgeCombine69 .newOffence
    else if c.act < t.pronounced ∧ c.unadjudicated ∧ inside t c.found then
      .revokeJudgeCombine69 .omittedOffence
    else .outsideScope
  | .breach _ act serious =>
    if !inside t act then .outsideScope
    else if serious then .revokeExecuteOriginal
    else if expired then .announceNonExecution else .communityCorrection
  | .clearRecord => if expired then .announceNonExecution else .communityCorrection
end CnLaw.Semantics.CriminalProbation
