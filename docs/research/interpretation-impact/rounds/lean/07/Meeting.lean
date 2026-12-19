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
