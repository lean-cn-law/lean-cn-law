namespace CnLaw.Semantics.ContractDeposit
def effectiveDepositFifthFen (principalFen deliveredFen : Nat) : Nat :=
  min (5 * deliveredFen) principalFen

def excessFifthFen (principalFen deliveredFen : Nat) : Nat :=
  5 * deliveredFen - effectiveDepositFifthFen principalFen deliveredFen

def receiverDefaultReturnFifthFen (principalFen deliveredFen : Nat) : Nat :=
  2 * effectiveDepositFifthFen principalFen deliveredFen

def depositNetReliefFifthFen (depositFifthFen lossFen : Nat) : Nat :=
  depositFifthFen + (5 * lossFen - depositFifthFen)

inductive RemedyChoice where
  | deposit
  | liquidatedDamages
  deriving DecidableEq, Repr

def chosenNetReliefFifthFen (choice : RemedyChoice)
    (depositFifthFen lossFen damagesFen : Nat) : Nat :=
  match choice with
  | .deposit => depositNetReliefFifthFen depositFifthFen lossFen
  | .liquidatedDamages => 5 * damagesFen
end CnLaw.Semantics.ContractDeposit

namespace CnLaw.Semantics.AdministrativePenaltyLimitation
def limitationVerdict (otherLawProvides involvesLifeHealthFinanceSafety hasHarmfulConsequence : Bool)
    (occurrenceDay discoveryDay : Nat) : Option Bool :=
  if otherLawProvides then none
  else if discoveryDay ≤ occurrenceDay then none
  else if discoveryDay ≤
      occurrenceDay + (if involvesLifeHealthFinanceSafety && hasHarmfulConsequence then 1825 else 730) then
    some true
  else some false

def limitationVerdictContinuous (otherLawProvides involvesLifeHealthFinanceSafety hasHarmfulConsequence : Bool)
    (occurrenceDay endDay discoveryDay : Nat) : Option Bool :=
  if otherLawProvides then none
  else if endDay < occurrenceDay then none
  else if discoveryDay ≤ occurrenceDay then none
  else if discoveryDay ≤
      endDay + (if involvesLifeHealthFinanceSafety && hasHarmfulConsequence then 1825 else 730) then
    some true
  else some false

inductive ApplicableRule where
  | old | new
  deriving Repr, DecidableEq

def newRuleLenient (oldFine : Nat) (newFine : Option Nat) : Bool :=
  match newFine with
  | none => true
  | some newPenalty => newPenalty < oldFine

def applicableRule (modifiedOrRepealed : Bool) (oldFine : Nat) (newFine : Option Nat) : ApplicableRule :=
  if modifiedOrRepealed && newRuleLenient oldFine newFine then .new else .old
end CnLaw.Semantics.AdministrativePenaltyLimitation

namespace CnLaw.Semantics.CriminalCommutationParole
inductive SentenceKind where
  | surveillance (origMonths : Nat) : SentenceKind
  | detention (origMonths : Nat) : SentenceKind
  | fixedTerm (origMonths : Nat) : SentenceKind
  | life : SentenceKind
  | deathReprieveRestrictedToLife : SentenceKind
  | deathReprieveRestrictedTo25y : SentenceKind
  deriving Repr, DecidableEq

structure ParoleInput where
  sentence : SentenceKind
  servedMonths : Option Nat
  isRecidivist : Bool
  isEnumeratedViolentCrime : Bool
  spcSpecialApproval : Bool
  deriving Repr, DecidableEq

def isParoleAbsolutelyBarred (inp : ParoleInput) : Option Bool :=
  match inp.sentence with
  | .fixedTerm m => some (inp.isRecidivist || (inp.isEnumeratedViolentCrime && 120 ≤ m))
  | .life => some (inp.isRecidivist || inp.isEnumeratedViolentCrime)
  | _ => none

def activeFixedTerm (original served : Nat) : Prop :=
  6 ≤ original ∧ original ≤ 300 ∧ served < original

instance (original served : Nat) : Decidable (activeFixedTerm original served) :=
  inferInstanceAs (Decidable (6 ≤ original ∧ original ≤ 300 ∧ served < original))

def paroleStatutoryEligible (inp : ParoleInput) : Option Bool :=
  match inp.sentence, inp.servedMonths with
  | .fixedTerm m, some s =>
      if ¬ activeFixedTerm m s then none
      else if isParoleAbsolutelyBarred inp == some true then some false
      else if inp.spcSpecialApproval then some true
      else some (2 * s ≥ m)
  | .life, some s =>
      if isParoleAbsolutelyBarred inp == some true then some false
      else if inp.spcSpecialApproval then some true
      else some (s ≥ 156)
  | _, _ => none
end CnLaw.Semantics.CriminalCommutationParole

namespace CnLaw.Semantics.CriminalRecidivism
open CriminalCommutationParole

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

/-- 仅替换第 81 条输入中的累犯标志。 -/
def parole (p : Pair) (e : Execution) (scale : Nat) (i : ParoleInput) : Option Bool :=
  (recidivist p e scale).bind fun r => paroleStatutoryEligible { i with isRecidivist := r }
end CnLaw.Semantics.CriminalRecidivism
