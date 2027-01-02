namespace Meeting
inductive FactStatus where
  | established
  | negated
  | undetermined
  deriving DecidableEq, Repr, Inhabited

namespace FactStatus

def ofBool : Bool → FactStatus
  | true => .established
  | false => .negated

def and : FactStatus → FactStatus → FactStatus
  | .negated, _ => .negated
  | _, .negated => .negated
  | .established, .established => .established
  | _, _ => .undetermined

def all : List FactStatus → FactStatus
  | [] => .established
  | x :: xs => and x (all xs)
end FactStatus

def noticeStatus (daysBefore : Nat) (delivered : FactStatus) : FactStatus :=
  if 10 ≤ daysBefore then delivered else .negated

def twoThirdsReached (total count : Nat) : Bool :=
  decide (2 * total ≤ 3 * count)

structure Attendance where
  eligible : Nat
  onsite : Nat
  online : Nat
  proxied : Nat
  proxiesQualify : FactStatus

def basePresence (a : Attendance) : Nat :=
  a.onsite + a.online

def fullPresence (a : Attendance) : Nat :=
  a.onsite + a.online + a.proxied

def presenceStatus (a : Attendance) : FactStatus :=
  if a.eligible < basePresence a then .undetermined
  else if 2 * a.eligible ≤ 3 * basePresence a then .established
  else
    match a.proxiesQualify with
    | .established =>
        if fullPresence a ≤ a.eligible then
          .ofBool (decide (2 * a.eligible ≤ 3 * fullPresence a))
        else .undetermined
    | .negated => .negated
    | .undetermined => .undetermined

structure RecallCase where
  attendance : Attendance
  noticeDays : Nat
  noticeDelivered : FactStatus
  councilConvenes : FactStatus
  authorizedPresider : FactStatus
  oneVotePerMember : FactStatus
  yes : Nat
  charterConvenes : FactStatus
  supervisoryConvenes : FactStatus
  orderedConvenes : FactStatus
  membersSelfConvene : FactStatus
  selfConvocationQualified : FactStatus
  representativeAssembly : FactStatus
  charterConfersRecall : FactStatus
  representativesConvene : FactStatus
  representativeCount : Nat
  representativeYes : Nat

def councilSession (c : RecallCase) : FactStatus :=
  FactStatus.all [noticeStatus c.noticeDays c.noticeDelivered,
    presenceStatus c.attendance, c.councilConvenes, c.authorizedPresider]

def decisionPasses (total yes : Nat) : FactStatus :=
  if yes ≤ total then .ofBool (twoThirdsReached total yes) else .undetermined

def literalRecall (c : RecallCase) : FactStatus :=
  FactStatus.all [councilSession c, c.oneVotePerMember,
    decisionPasses c.attendance.eligible c.yes]

def alternativeSession (c : RecallCase) (convened : FactStatus) : FactStatus :=
  FactStatus.all [noticeStatus c.noticeDays c.noticeDelivered,
    presenceStatus c.attendance, convened, c.authorizedPresider]

def alternativeRecall (c : RecallCase) (convened qualified : FactStatus) : FactStatus :=
  FactStatus.all [alternativeSession c convened, qualified,
    c.oneVotePerMember, decisionPasses c.attendance.eligible c.yes]

def representativeRecall (c : RecallCase) : FactStatus :=
  FactStatus.all [c.representativeAssembly, c.charterConfersRecall,
    c.representativesConvene, c.oneVotePerMember,
    decisionPasses c.representativeCount c.representativeYes]

def charterWitness : RecallCase where
  attendance := { eligible := 60, onsite := 40, online := 0, proxied := 0, proxiesQualify := .negated }
  noticeDays := 10
  noticeDelivered := .established
  councilConvenes := .negated
  authorizedPresider := .established
  oneVotePerMember := .established
  yes := 40
  charterConvenes := .established
  supervisoryConvenes := .negated
  orderedConvenes := .negated
  membersSelfConvene := .negated
  selfConvocationQualified := .negated
  representativeAssembly := .negated
  charterConfersRecall := .negated
  representativesConvene := .negated
  representativeCount := 0
  representativeYes := 0

def compactWitnessA : RecallCase :=
  { charterWitness with
    councilConvenes := .established
    charterConvenes := .negated
    membersSelfConvene := .established
    selfConvocationQualified := .established
    representativeAssembly := .established
    charterConfersRecall := .established
    representativesConvene := .established
    representativeCount := 60
    representativeYes := 40 }

def compactWitnessB : RecallCase :=
  { charterWitness with
    orderedConvenes := .established
    representativeAssembly := .established
    charterConfersRecall := .established
    representativesConvene := .established
    representativeCount := 60
    representativeYes := 40 }

def compactWitnessC : RecallCase :=
  { charterWitness with
    charterConvenes := .negated
    supervisoryConvenes := .established
    orderedConvenes := .established
    membersSelfConvene := .established
    selfConvocationQualified := .established }

def outputs (c : RecallCase) : List FactStatus :=
  [literalRecall c,
   alternativeRecall c c.charterConvenes .established,
   alternativeRecall c c.supervisoryConvenes .established,
   alternativeRecall c c.orderedConvenes .established,
   alternativeRecall c c.membersSelfConvene c.selfConvocationQualified,
   representativeRecall c]
end Meeting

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

namespace External
variable {I S : Type}
abbrev Risk := Fin 4
abbrev Item := Fin 3
abbrev Chart := Item → Risk → Bool
def masks (a b c : Nat) : Chart := fun i s =>
  (if i.val = 0 then a else if i.val = 1 then b else c).testBit s.val

def count (p : Risk → Bool) : Nat :=
  (p 0).toNat + (p 1).toNat + (p 2).toNat + (p 3).toNat
def overlap (u : Chart) (i j : Item) := count (fun s => u i s && u j s)

def star := masks 3 5 9
def triangle := masks 3 5 6

abbrev Susp (S : Type) := S → Bool
abbrev Blocks (I S : Type) := I → S → Bool

def snapshot (u : Blocks I S) (d : Susp S) : Blocks I S :=
  fun i s => u i s && d s

def live (b : Blocks I S) (i : I) := ∀ s, b i s = false
end External
