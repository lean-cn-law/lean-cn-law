import AgeBridge
import Certificate
import Emit

namespace AgeCert
open ImpactAge CnLaw.Semantics.CriminalApplicability

inductive Axis where
  | years | conduct | harm | egregious | approval
  deriving DecidableEq

abbrev State := Nat × AgeFacts

def slot (w : State) : Axis → Bool
  | .years => decide (12 ≤ w.1 ∧ w.1 < 14)
  | .conduct => match w.2.conduct with
    | .intentionalHomicide | .intentionalInjury => true
    | _ => false
  | .harm => match w.2.harm with
    | .death => true
    | .seriousInjury d c => d && c
    | .other => false
  | .egregious => w.2.circumstancesEgregious
  | .approval => w.2.sppApproved

def grid (w : State) := 11 ≤ w.1 ∧ w.1 ≤ 16

theorem coverage (f : AgeFacts) :
    f.conduct ∈ AgeRun.acts.map Prod.snd ∧ f.harm ∈ AgeRun.outcomes.map Prod.snd := by
  constructor
  · cases f.conduct <;> decide
  · cases f.harm with
    | death => decide
    | other => decide
    | seriousInjury d c => cases d <;> cases c <;> decide

theorem full : GateCert.Full grid slot := by
  intro p
  let f : AgeFacts := ⟨if p .conduct then .intentionalHomicide else .other,
    if p .harm then .death else .other,p .egregious,p .approval⟩
  refine ⟨(if p .years then 12 else 11,f),?_,?_⟩
  · cases hy : p .years <;> simp [grid]
  · funext i
    cases i with
    | years => cases h : p .years <;> rfl
    | conduct => unfold f; cases h : p .conduct <;> rfl
    | harm => unfold f; cases h : p .harm <;> rfl
    | egregious => rfl
    | approval => rfl

theorem bitMeaning (w : State) :
    (before w.1 w.2 ≠ after w.1 w.2) ↔ GateCert.Win slot w := by
  rw [band]
  have crit : exceptionalAtTwelve w.2 = true ↔
      slot w .conduct = true ∧ slot w .harm = true ∧
      slot w .egregious = true ∧ slot w .approval = true := by
    simp only [exceptionalAtTwelve,slot,Bool.and_eq_true,and_assoc]
    cases w.2.conduct <;> rfl
  rw [crit]
  constructor
  · rintro ⟨l,u,c,h,e,a⟩ i
    cases i with
    | years => exact decide_eq_true ⟨l,u⟩
    | conduct => exact c
    | harm => exact h
    | egregious => exact e
    | approval => exact a
  · intro win
    obtain ⟨l,u⟩ := of_decide_eq_true (show decide (12 ≤ w.1 ∧ w.1 < 14) = true from win .years)
    exact ⟨l,u,win .conduct,win .harm,win .egregious,win .approval⟩

def Determines (s : Axis → Prop) (w : State) :=
  ∀ v, grid v → GateCert.Agree slot s w v →
    ((before w.1 w.2 ≠ after w.1 w.2) ↔ (before v.1 v.2 ≠ after v.1 v.2))

theorem tight (s : Axis → Prop) (w : State) :
    Determines s w ↔ (∀ i, s i) ∨ ∃ i, s i ∧ slot w i = false := by
  simpa only [Determines,GateCert.Fixes,bitMeaning] using GateCert.fixes_iff grid slot full s w

-- Gridded ages suffice for these predicates, not for other downstream laws.
def clip (n : Nat) : Nat := if n < 11 then 11 else if 16 < n then 16 else n

theorem representative (n : Nat) (f : AgeFacts) :
    grid (clip n,f) ∧ before (clip n) f = before n f ∧ after (clip n) f = after n f ∧
    (clip n < 16 ↔ n < 16) := by
  simp only [grid,clip,ImpactAge.before,formerWith,after,ageCondition]
  split
  · simp [show ¬16 ≤ n by omega,show ¬14 ≤ n by omega,
      show ¬12 ≤ n by omega,show n < 16 by omega]
  · split
    · simp [show 16 ≤ n by omega,show ¬n < 16 by omega]
    · simp [show 11 ≤ n by omega,show n ≤ 16 by omega]

theorem sameTriggers (n : Nat) (f : AgeFacts) :
    (via19 true (before n f) ≠ via19 true (after n f) ↔ GateCert.Win slot (n,f)) ∧
    (via38 n true (before n f) ≠ via38 n true (after n f) ↔ GateCert.Win slot (n,f)) :=
  ⟨(matching n f).1.symm.trans (bitMeaning (n,f)),(matching n f).2.symm.trans (bitMeaning (n,f))⟩

end AgeCert
