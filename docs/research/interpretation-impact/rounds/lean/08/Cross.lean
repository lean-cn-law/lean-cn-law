import Init

namespace CnLaw.Semantics.AdministrativePenaltyCapacity
inductive Ability where
  | absent
  | impaired
  | intact
  deriving DecidableEq, Repr

inductive State where
  | outsideArt31
  | lucidInterval
  | covered (recognition control : Ability)
  deriving Repr

inductive Effect where
  | noPenalty
  | mustLessen
  | mayLessen
  | mustPenalize
  | noRule
  deriving DecidableEq, Repr

def assess (age : Nat) (s : State) : Effect :=
  if age < 14 then .noPenalty
  else match s with
    | .covered .absent _ | .covered _ .absent => .noPenalty
    | _ =>
      if age < 18 then .mustLessen
      else match s with
        | .covered .impaired _ | .covered _ .impaired => .mayLessen
        | .lucidInterval => .mustPenalize
        | _ => .noRule
end CnLaw.Semantics.AdministrativePenaltyCapacity

namespace CnLaw.Semantics.CriminalLaw
structure SentenceRange where
  lowerMonths : Nat
  upperMonths : Nat
  deriving Repr, DecidableEq

private def ordinaryFixedTerm (months : Nat) : Bool :=
  decide (6 ≤ months ∧ months ≤ 180)

def art69CapMonths (totalMonths : Nat) : Nat :=
  if totalMonths < 420 then 240 else 300

def art69FixedTermRange (terms : List Nat) : Option SentenceRange :=
  if 2 ≤ terms.length ∧ terms.all ordinaryFixedTerm = true then
    some ⟨terms.foldr Nat.max 0, min terms.sum (art69CapMonths terms.sum)⟩
  else none
end CnLaw.Semantics.CriminalLaw

namespace CnLaw.Semantics.CivilAppealPeriods
inductive FirstInstanceDocumentKind where
  | judgment
  | ruling
  deriving DecidableEq, Repr

def statutoryAppealDays : FirstInstanceDocumentKind → Nat
  | .judgment => 15
  | .ruling => 10

structure AppealPeriodInput where
  documentKind : FirstInstanceDocumentKind
  /-- 裁判文书送达日（日序号）；缺失时为 `none`。 -/
  serviceDay : Option Nat
  /-- 当事人提起上诉或交邮上诉状之日（日序号）；缺失时为 `none`。 -/
  filingOrMailingDay : Option Nat
  /-- 若通过邮寄提交，实际到达法院之日（可选，仅用于核验第八十五条第四款在途时间不计入）。 -/
  courtArrivalDay : Option Nat
  /-- 第八十五条第三款法定休假日顺延天数（末日非法定休假日时为 0；为法定休假日时为顺延至休假日后第一日的天数）。 -/
  holidayExtensionDays : Nat
  deriving DecidableEq, Repr

inductive AppealTimeliness where
  | excludedStartOrPrior
  | timely
  | expired
  deriving DecidableEq, Repr

def baseDeadline (kind : FirstInstanceDocumentKind) (serviceDay : Nat) : Nat :=
  serviceDay + statutoryAppealDays kind

def effectiveDeadline (kind : FirstInstanceDocumentKind) (serviceDay holidayExtensionDays : Nat) : Nat :=
  baseDeadline kind serviceDay + holidayExtensionDays

def evalAppealTimeliness (inp : AppealPeriodInput) : Option AppealTimeliness :=
  match inp.serviceDay, inp.filingOrMailingDay with
  | some sDay, some fDay =>
    if fDay ≤ sDay then
      some .excludedStartOrPrior
    else if fDay ≤ effectiveDeadline inp.documentKind sDay inp.holidayExtensionDays then
      some .timely
    else
      some .expired
  | _, _ => none
end CnLaw.Semantics.CivilAppealPeriods

namespace Cross
open CnLaw.Semantics.AdministrativePenaltyCapacity
def coarse (e : Effect) := e == .mustLessen || e == .mayLessen
theorem dutySplit :
    let s := State.covered .impaired .intact
    coarse (assess 17 s) = coarse (assess 18 s) ∧
    assess 17 s = .mustLessen ∧ assess 18 s = .mayLessen := by decide

open CnLaw.Semantics.CriminalLaw
theorem twoCannotReach (a b : Nat) (ok : (art69FixedTermRange [a,b]).isSome = true) :
    a + b < 420 ∧ art69CapMonths (a+b) = 240 := by
  by_cases h : a ≤ 180 ∧ b ≤ 180
  · have hb : a+b < 420 := by omega
    exact ⟨hb,ite_eq_left hb⟩
  · simp [art69FixedTermRange,ordinaryFixedTerm] at ok
    omega
theorem thirdTermMatters :
    art69FixedTermRange [180,180,59] = some ⟨180,240⟩ ∧
    art69FixedTermRange [180,180,60] = some ⟨180,300⟩ := by decide

open CnLaw.Semantics.CivilAppealPeriods
def mail (day arrival : Option Nat) : AppealPeriodInput :=
  ⟨.judgment,some 100,day,arrival,0⟩
theorem arrivalBlind (d r t : Option Nat) :
    evalAppealTimeliness (mail d r) = evalAppealTimeliness (mail d t) := rfl
theorem filingNeeded :
    evalAppealTimeliness (mail (some 115) (some 117)) = some .timely ∧
    evalAppealTimeliness (mail (some 116) (some 117)) = some .expired ∧
    evalAppealTimeliness (mail none (some 117)) = none := by decide
end Cross

#print axioms Cross.dutySplit
#print axioms Cross.twoCannotReach
#print axioms Cross.thirdTermMatters
#print axioms Cross.arrivalBlind
#print axioms Cross.filingNeeded
