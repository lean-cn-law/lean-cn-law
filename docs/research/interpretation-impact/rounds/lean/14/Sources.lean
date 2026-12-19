namespace CnLaw.Semantics.AnimalLiabilityLadder
inductive AnimalTier where
  | general
  | safetyViolation
  | prohibitedDangerous
  deriving Repr, DecidableEq

inductive VictimFault where
  | none
  | grossNegligence
  | intent
  deriving Repr, DecidableEq

inductive LiabilityEffect where
  | exemptOrMitigated
  | mitigatedOnly
  | strictFull
  deriving Repr, DecidableEq

def evaluateAnimalLiability (tier : AnimalTier) (victimFault : VictimFault) (faultProven : Bool) :
    LiabilityEffect :=
  match tier with
  | .general =>
    if faultProven then
      match victimFault with
      | .intent => .exemptOrMitigated
      | .grossNegligence => .exemptOrMitigated
      | .none => .strictFull
    else
      .strictFull
  | .safetyViolation =>
    if faultProven then
      match victimFault with
      | .intent => .mitigatedOnly
      | .grossNegligence => .strictFull
      | .none => .strictFull
    else
      .strictFull
  | .prohibitedDangerous =>
    .strictFull
end CnLaw.Semantics.AnimalLiabilityLadder

namespace CnLaw.Semantics.WorkInjuryFortyEightHours
inductive InjuryKind where
  | suddenIllness
  | commuteAccident
  deriving Repr, DecidableEq

inductive CommutePattern where
  | homeDormitory
  | familyResidence
  | dailyLifeErrand
  | otherReasonableRoute
  deriving Repr, DecidableEq

structure CommuteAccidentCase where
  pattern : CommutePattern
  withinReasonableTime : Bool
  onReasonableRoute : Bool
  trafficAccident : Bool
  notPrimarilyAtFault : Bool
  deriving Repr, DecidableEq

def commuteOnWay (pattern : CommutePattern) (withinReasonableTime onReasonableRoute : Bool) : Bool :=
  match pattern with
  | .homeDormitory => withinReasonableTime && onReasonableRoute
  | .familyResidence => withinReasonableTime && onReasonableRoute
  | .dailyLifeErrand => withinReasonableTime && onReasonableRoute
  | .otherReasonableRoute => withinReasonableTime && onReasonableRoute

def recognizedCommuteAccident (kind : InjuryKind) (c : CommuteAccidentCase) : Bool :=
  match kind with
  | .commuteAccident =>
    commuteOnWay c.pattern c.withinReasonableTime c.onReasonableRoute &&
      c.trafficAccident && c.notPrimarilyAtFault
  | .suddenIllness => false
end CnLaw.Semantics.WorkInjuryFortyEightHours

namespace CnLaw.Semantics.CriminalRecidivism
inductive ListedCrime where
  | nationalSecurity | terrorism | mafiaTypeOrganization
  deriving DecidableEq, Repr

inductive Penalty where
  | belowFixed | fixed | life | death
  deriving DecidableEq, Repr

structure Crime where
  ageAtOffense : Nat
  intentional : Bool
  listed : Option ListedCrime -- none 表示已确认不属于三类
  deriving Repr

structure Pair where
  prior : Crime
  subsequent : Crime
  imposed : Penalty
  warranted : Penalty
  deriving Repr

inductive Execution where
  | unfinished
  | completed (elapsed : Nat)
  | pardoned (elapsed : Nat)
  | paroleExpired (probationPred elapsed : Nat)
  deriving Repr

def elapsedSinceStart : Execution → Option Nat
  | .unfinished => none
  | .completed t | .pardoned t | .paroleExpired _ t => some t

def adultIntent (p : Pair) : Bool :=
  18 ≤ p.prior.ageAtOffense && p.prior.intentional &&
  18 ≤ p.subsequent.ageAtOffense && p.subsequent.intentional

def general (p : Pair) (e : Execution) (scale : Nat) : Bool :=
  adultIntent p && p.imposed != .belowFixed && p.warranted != .belowFixed &&
    (elapsedSinceStart e).any (· ≤ 5 * (scale + 1))
end CnLaw.Semantics.CriminalRecidivism
