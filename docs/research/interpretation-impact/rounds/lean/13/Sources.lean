namespace CnLaw.Semantics.SpousalJointDebt
inductive CommonIntent where
  | jointSignature
  | subsequentRatification
  | otherEstablishedIntent
  deriving DecidableEq

inductive EvidenceStatus where
  | proven
  | notProven
  | pending
  deriving DecidableEq

structure CreditorProof where
  jointLife : EvidenceStatus
  jointBusiness : EvidenceStatus
  commonIntent : EvidenceStatus
  deriving DecidableEq

inductive Article1064Facts where
  | commonIntent (intent : CommonIntent)
  | individualDailyNeeds
  | individualBeyondDailyNeeds (proof : CreditorProof)
  | individualNeedsScopeUnresolved
  deriving DecidableEq

inductive Article34Ground where
  | collusiveFabrication
  | debtFromIllegalOrCriminalActivity
  deriving DecidableEq

inductive Article34Review where
  | noExclusion
  | unresolved
  | applies (ground : Article34Ground)
  deriving DecidableEq

inductive ClaimAssessment where
  | supported
  | basisNotEstablished
  | evidencePending
  | needsScopeUnresolved
  | article34Unresolved
  | excluded (ground : Article34Ground)
  deriving DecidableEq

def assess (facts : Article1064Facts) (review : Article34Review) : ClaimAssessment :=
  match review with
  | .applies ground => .excluded ground
  | .unresolved => .article34Unresolved
  | .noExclusion =>
    match facts with
    | .commonIntent _ | .individualDailyNeeds => .supported
    | .individualBeyondDailyNeeds proof =>
      match proof.jointLife, proof.jointBusiness, proof.commonIntent with
      | .proven, _, _ | _, .proven, _ | _, _, .proven => .supported
      | .notProven, .notProven, .notProven => .basisNotEstablished
      | _, _, _ => .evidencePending
    | .individualNeedsScopeUnresolved => .needsScopeUnresolved
end CnLaw.Semantics.SpousalJointDebt

namespace CnLaw.Semantics.WorkInjuryDisabilityGrant
inductive Grade where
  | seven | eight | nine | ten
  deriving DecidableEq, Repr

def Grade.number : Grade → Nat
  | .seven => 7
  | .eight => 8
  | .nine => 9
  | .ten => 10

def Grade.months : Grade → Nat
  | .seven => 13
  | .eight => 11
  | .nine => 9
  | .ten => 7

def baseFifths (w a : Nat) : Nat := min (15 * a) (max (3 * a) (5 * w))

def grantFifths (g : Grade) (w a : Nat) : Nat := g.months * baseFifths w a

def assess (grade : Option Grade) (wageFen areaFen : Option Nat) : Option Nat :=
  match grade, wageFen, areaFen with
  | some g, some w, some a =>
    if w = 0 ∨ a = 0 then none else some (grantFifths g w a)
  | _, _, _ => none
end CnLaw.Semantics.WorkInjuryDisabilityGrant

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
