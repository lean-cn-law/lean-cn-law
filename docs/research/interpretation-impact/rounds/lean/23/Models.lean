namespace CnLaw.Semantics.LiquidatedDamagesAdjustment
def isExcessiveLd (agreedFen actualLossFen : Nat) : Bool :=
  10 * agreedFen > 13 * actualLossFen
end CnLaw.Semantics.LiquidatedDamagesAdjustment
namespace CnLaw.Examples.GuidingCases
inductive Motion where
  | walking | haltedByCar | waiting
  deriving DecidableEq, Repr
structure Encounter where
  motion : Motion
  signal : Bool
  deriving DecidableEq, Repr

def moving (e : Encounter) : Bool := decide (e.motion = .walking)
def stopDuty (e : Encounter) : Bool :=
  match e.motion with
  | .walking | .haltedByCar | .waiting => !e.signal
def gc90 : Encounter := ⟨.haltedByCar, false⟩
def invited : Encounter := ⟨.waiting, true⟩
structure Stream189 where
  activeExclusive : Option Bool
  similarElsewhere : Option Bool
  consent : Option Bool
  reductionRequested : Option Bool
  lossHardToDetermine : Option Bool
  benefitEstablished : Option Bool

inductive Route189 where
  | missing | outside | breachOnly | benefitEvidenceNeeded | mayConsiderBenefit
  deriving DecidableEq, Repr

def route189 (r : Stream189) : Route189 :=
  match r.activeExclusive, r.similarElsewhere, r.consent with
  | some false, _, _ | _, some false, _ | _, _, some true => .outside
  | some true, some true, some false =>
    match r.reductionRequested, r.lossHardToDetermine with
    | some false, _ | _, some false => .breachOnly
    | some true, some true =>
      if r.benefitEstablished = some true then .mayConsiderBenefit else .benefitEvidenceNeeded
    | _, _ => .missing
  | _, _, _ => .missing
def sample189 : Stream189 := ⟨some true, some true, some false, some true, some true, some true⟩
end CnLaw.Examples.GuidingCases
