namespace CnLaw.Semantics.PropertyRenewal
inductive Evidence where
  | yes
  | no
  | unknown
  deriving DecidableEq, Repr

def both : Evidence → Evidence → Evidence
  | .no, _ => .no
  | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .unknown

inductive Phase where
  | before
  | atExpiry
  | after
  | unknown
  deriving DecidableEq, Repr

def beforeE : Phase → Evidence
  | .before => .yes
  | .unknown => .unknown
  | _ => .no

def beforeOrAtE : Phase → Evidence
  | .before => .yes
  | .atExpiry => .yes
  | .after => .no
  | .unknown => .unknown

def leadCheck (lead required : Option Int) : Evidence :=
  match lead, required with
  | some l, some r =>
      if r ≤ l then .yes else .no
  | _, _ => .unknown

inductive NoticePeriodBasis where
  | statutory | agreed
  deriving DecidableEq, Repr

inductive NoticePeriod where
  | statutory
  | agreed (days : Nat)
  | unknown
  deriving DecidableEq, Repr

def NoticePeriod.basis : NoticePeriod → Option NoticePeriodBasis
  | .statutory => some .statutory
  | .agreed _ => some .agreed
  | .unknown => none

def refusalDays (p : NoticePeriod) : Option Int :=
  match p.basis with
  | some .statutory => some 90
  | some .agreed =>
    match p with
    | .agreed days => some (Int.ofNat days)
    | _ => none
  | none => none

structure RefusalCase where
  providerRefuses : Evidence
  refusalPhase : Phase
  writtenNotice : Evidence
  ownersOrCommittee : Evidence
  noticePhase : Phase
  noticeLeadDays : Option Int
  period : NoticePeriod
  deriving Repr

def refusalDuty (c : RefusalCase) : Evidence :=
  both c.providerRefuses (beforeE c.refusalPhase)

def refusalNoticeCore (c : RefusalCase) : Evidence :=
  both c.writtenNotice
    (both c.ownersOrCommittee
      (leadCheck c.noticeLeadDays (refusalDays c.period)))

def refusalNotice (c : RefusalCase) : Evidence :=
  both (refusalDuty c)
    (both (beforeE c.noticePhase) (refusalNoticeCore c))

def refusalNoticeAlternative (c : RefusalCase) : Evidence :=
  if c.period = .agreed 0 ∧ c.noticeLeadDays = some 0 then
    both (refusalDuty c)
      (both (beforeOrAtE c.noticePhase) (refusalNoticeCore c))
  else
    refusalNotice c

def refusalBase : RefusalCase :=
  { providerRefuses := .yes
    refusalPhase := .before
    writtenNotice := .yes
    ownersOrCommittee := .yes
    noticePhase := .before
    noticeLeadDays := some 90
    period := .statutory }

def zeroDayEndpoint : RefusalCase :=
  { refusalBase with
    period := .agreed 0
    noticeLeadDays := some 0
    noticePhase := .atExpiry }

def agreedNoticeDomain (c : RefusalCase) : Prop :=
  refusalDuty c = .yes ∧ ∃ days, c.period = .agreed days
end CnLaw.Semantics.PropertyRenewal

namespace Freight
inductive Finding (α : Type) where
  | known (value : α)
  | unavailable
  | missing
  | conflict
  deriving DecidableEq, Repr

inductive Basis where
  | agreement
  | supplementary
  | reasonable
  | destinationMarket
  | specialRule
  deriving DecidableEq, Repr

inductive Selection where
  | selected (basis : Basis) (value : Nat)
  | missing
  | conflict
  deriving DecidableEq, Repr

def resolve (basis : Basis) : Finding Nat → Selection
  | .known n => .selected basis n
  | .unavailable => .missing
  | .missing => .missing
  | .conflict => .conflict

def prefer (basis : Basis) (fact : Finding Nat)
    (fallback : Selection) : Selection :=
  match fact with
  | .known n => .selected basis n
  | .unavailable => fallback
  | .missing => .missing
  | .conflict => .conflict

def ordinaryAmount
    (agreed supplemented market : Finding Nat) : Selection :=
  prefer .agreement agreed
    (prefer .supplementary supplemented
      (resolve .destinationMarket market))

def amountBasis (special agreed supplemented market : Finding Nat) :
    Selection :=
  prefer .specialRule special
    (ordinaryAmount agreed supplemented market)

structure AmountAssessment where
  basis : Selection
  specialLimit : Finding Nat
  deriving DecidableEq, Repr

def assessAmount
    (special agreed supplemented market limit : Finding Nat) :
    AmountAssessment :=
  ⟨amountBasis special agreed supplemented market, limit⟩

def boundedAmount (a : AmountAssessment) : Finding Nat :=
  match a.basis, a.specialLimit with
  | .conflict, _ => .conflict
  | _, .conflict => .conflict
  | .selected _ n, .known cap => .known (min n cap)
  | .selected _ n, .unavailable => .known n
  | _, _ => .missing
end Freight

namespace GC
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
def stoppedByApproach (e : Encounter) := {e with motion := .haltedByCar}
end GC
