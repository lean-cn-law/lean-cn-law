namespace CnLaw.Organization
inductive FactStatus where
  | established
  | negated
  | undetermined
  deriving DecidableEq, Repr, Inhabited

namespace FactStatus

def ofBool : Bool → FactStatus
  | true => .established
  | false => .negated

/-- Strong Kleene conjunction: `negated` dominates `undetermined`. -/
def and : FactStatus → FactStatus → FactStatus
  | .negated, _ => .negated
  | _, .negated => .negated
  | .established, .established => .established
  | _, _ => .undetermined

/-- Strong Kleene disjunction: `established` dominates `undetermined`. -/
def or : FactStatus → FactStatus → FactStatus
  | .established, _ => .established
  | _, .established => .established
  | .negated, .negated => .negated
  | _, _ => .undetermined

/-- Strong Kleene negation. -/
def not : FactStatus → FactStatus
  | .established => .negated
  | .negated => .established
  | .undetermined => .undetermined

def all : List FactStatus → FactStatus
  | [] => .established
  | x :: xs => and x (all xs)
end FactStatus
end CnLaw.Organization

namespace CnLaw.Semantics.WillPriority
open CnLaw.Organization
structure Rival where
  operative : FactStatus
  conflicts : FactStatus
  order : Option Ordering
  deriving DecidableEq, Repr

structure Assessment where
  applies : FactStatus
  strictlyLast : FactStatus
  deriving DecidableEq, Repr

def priority : FactStatus → List Rival → Assessment :=
   fun active rivals =>
     let relevant := fun r : Rival => r.operative.and r.conflicts
     let applies := active.and (rivals.foldr (fun r rest => (relevant r).or rest) .negated)
     let passes := fun r : Rival =>
       (relevant r).not.or (match r.order with
         | none => .undetermined
         | some ord => FactStatus.ofBool (ord == .gt))
     ⟨applies, applies.and (FactStatus.all (rivals.map passes))⟩
end CnLaw.Semantics.WillPriority

namespace CnLaw.Semantics.CriminalRecidivism
inductive ListedCrime where
  | nationalSecurity | terrorism | mafiaTypeOrganization
  deriving DecidableEq, Repr

/-- 只区分第 65 条所需的主刑档次。 -/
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

/-- 再犯时的状态。时间为同一尺度上的法定期间，单位为 1/(scale+1) 年。
假释顺利期满时分别输入考验期长度（正数）和期满后经过的期间。 -/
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

/-- 第 66 条未明列第 65 条的例外。双列举且已执行完毕或赦免时，
超出成年故意范围的组合保留待核。 -/
def special (p : Pair) (e : Execution) : Option Bool :=
  if (elapsedSinceStart e).isSome && p.prior.listed.isSome && p.subsequent.listed.isSome then
    if adultIntent p then some true else none
  else some false

def recidivist (p : Pair) (e : Execution) (scale : Nat) : Option Bool :=
  (special p e).map (fun s => general p e scale || s)
end CnLaw.Semantics.CriminalRecidivism

namespace CnLaw.Semantics.LaborArbitrationLimitation
structure Calendar where
  oneYearEnd : Nat → Option Nat
  effectiveEnd : Nat → Option Nat

inductive Claim where
  | ordinary (knowledgeDay : Nat)
  | wagesWhileEmployed (arrearsDay : Nat)
  | wagesAfterTermination (arrearsDay terminationDay : Nat)
  deriving Repr, DecidableEq

inductive InterruptionGround where
  | assertedToOtherParty | soughtRelief | otherPartyAgreedToPerform
  deriving Repr, DecidableEq

/-- Events concern the same claim and have already been established on the
facts. A suspension is a complete interval of inability to apply, from the
start of the first paused day to the start of the first resumed day. On an
effective last day an interruption requires a verified cutoff comparison. -/
inductive Event where
  | interruption (ground : InterruptionGround) (day : Nat) (afterClosing : Option Bool)
  | suspension (firstPaused firstResumed : Nat)
  deriving Repr, DecidableEq

structure Window where
  seenThrough : Nat
  nominalEnd : Nat
  expiredSeen : Bool
  deriving Repr, DecidableEq

inductive Result where
  | notLimitedWhileEmployed | withinPeriod | expired
  deriving Repr, DecidableEq

private def newWindow (cal : Calendar) (start : Nat) : Option Window := do
  let last ← cal.oneYearEnd start
  if start < last then some ⟨start, last, false⟩ else none

/-- At the verified cutoff itself, supply `some false` for `afterClosing`.
Without that evidence on the last day the comparison stays open. -/
def isLate (cal : Calendar) (w : Window) (day : Nat) (afterClosing : Option Bool) : Option Bool := do
  let last ← cal.effectiveEnd w.nominalEnd
  if day < w.seenThrough ∨ last < w.nominalEnd then none
  else if w.expiredSeen then
    if last < day ∨ day = last ∧ afterClosing ≠ some false then some true else none
  else if day = last then afterClosing
  else some (decide (last < day))

/-- A timely Art. 27(2) event starts a new year. A late one advances the
  chronology but cannot revive this period. Under Art. 27(3), a whole-day
  suspension carries only the nominal time remaining at its start. The first
  paused day must follow the date already processed: a day-start pause cannot
  follow an event later that same day. Pauses beginning only in a holiday
  extension are outside this model. -/
def advance (cal : Calendar) (w : Window) : Event → Option Window
  | .interruption _ day clock => do
      let late ← isLate cal w day clock
      if late then some ⟨day, w.nominalEnd, true⟩ else newWindow cal day
  | .suspension paused resumed =>
      if w.expiredSeen = false ∧ w.seenThrough < paused ∧ paused < resumed ∧ paused ≤ w.nominalEnd then
        some ⟨resumed, resumed + (w.nominalEnd - paused), false⟩
      else none

private def timeLimited (cal : Calendar) (start day : Nat) (clock : Option Bool)
    (events : List Event) : Option Result := do
  let initial ← newWindow cal start
  let final ← events.foldlM (advance cal) initial
  (isLate cal final day clock).map fun late => if late then .expired else .withinPeriod

/-- For qualifying wage arrears, use the employment status at application.
The ordinary clock and its events are irrelevant while employment continues.
In the terminated branch the arrears date is when the unpaid wages arose,
not when someone first raised the dispute. Supply only events from the
termination anchor onward, in established chronological order. -/
def assess (cal : Calendar) (claim : Claim) (day : Nat) (clock : Option Bool)
    (events : List Event) : Option Result :=
  match claim with
  | .ordinary known => timeLimited cal known day clock events
  | .wagesWhileEmployed arrears =>
      if arrears ≤ day then some .notLimitedWhileEmployed else none
  | .wagesAfterTermination arrears terminated =>
      if arrears ≤ terminated then timeLimited cal terminated day clock events else none
end CnLaw.Semantics.LaborArbitrationLimitation
