import Joint
import Time

namespace JMOutcome
open RuleGauge RuleGauge.Contest

-- This is the after-admission, procurement-document branch only. In this
-- API 'named' means the award is made and no contract has been signed.
theorem invalidate_iff (e : Evidence) (p : Phase) (i : Impact)
    (a : Alternatives) (loss : Bool) :
    dispose e .documents p i a loss = .upheld .invalidateRestart ↔
      e.withdrawalWritten = false ∧ rejectGround e = false ∧ e.findings = some true ∧
      i ≠ .none ∧ p = .named := by
  cases w : e.withdrawalWritten
  · cases g : rejectGround e
    · by_cases f : e.findings = some true
      · cases i <;> cases p <;> simp [dispose, resolve, outcome, w, g, f]
        all_goals cases loss <;> simp
      · simp [dispose, w, g, f]
    · simp [dispose, w, g]
  · cases g : rejectGround e <;> simp [dispose, w, g]

theorem remedy_independent (e : Evidence) (a b : Alternatives) (x y : Bool) :
    dispose e .documents .named .possible a x =
    dispose e .documents .named .established b y := by
  simp [dispose, resolve, outcome]

theorem missing_finding (e : Evidence) (w : e.withdrawalWritten = false)
    (g : rejectGround e = false) (f : e.findings = none)
    (p : Phase) (i : Impact) (a : Alternatives) (loss : Bool) :
    dispose e .documents p i a loss = .awaitInvestigation := by
  simp [dispose,w,g,f]

-- Controlled changes. None implies an adjudicator acted unlawfully.
def clear : Evidence := { findings := some true }

theorem contract_and_impact (a : Alternatives) (loss : Bool) :
    dispose clear .documents .named .possible a loss = .upheld .invalidateRestart ∧
    dispose clear .documents .signed .possible a loss = .upheld .rescindRestart ∧
    dispose clear .documents .named .none a loss = .upheld .continueProcess ∧
    dispose { clear with withdrawalWritten := true } .documents .named .possible a loss = .terminate ∧
    dispose { clear with findings := some false } .documents .named .possible a loss = .reject ∧
    dispose { clear with findings := none } .documents .named .possible a loss = .awaitInvestigation := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

-- A date and a document branch may be composed only after a common intake.
-- Stating this predicate prevents downstream output for an unaccepted case
-- from being mistaken for a supported joint trace.
def trace (r : Nat) (e : Evidence) (p : Phase) (i : Impact) (a : Alternatives)
    (warning : Option Bool) (out : Disposal) : Prop :=
  intake Real.y2023.cal (Real.jm7 r) = .accept ∧
  Formal.ContestCore.unansweredWarn Real.y2023.cal r JMTime.rulingDay
    (some JMTime.foundDay) false false = warning ∧
  dispose e .documents p i a false = out

theorem trace_iff (r : Nat) (e : Evidence) (p : Phase) (i : Impact)
    (a : Alternatives) (w : Option Bool) :
    trace r e p i a w (.upheld .invalidateRestart) ↔
    intake Real.y2023.cal (Real.jm7 r) = .accept ∧ w = some true ∧
    e.withdrawalWritten = false ∧ rejectGround e = false ∧ e.findings = some true ∧
    i ≠ .none ∧ p = .named := by
  constructor
  · rintro ⟨ad,hw,remedy⟩
    exact ⟨ad,hw.symm.trans (JMTime.every_receipt r ad false false).1,
      (invalidate_iff e p i a false).mp remedy⟩
  · rintro ⟨ad,rfl,good⟩
    exact ⟨ad,(JMTime.every_receipt r ad false false).1,
      (invalidate_iff e p i a false).mpr good⟩

theorem trace_inhabited (a : Alternatives) :
    trace JMTime.dropDay clear .named .possible a (some true) (.upheld .invalidateRestart) :=
  ⟨JMTime.two_dates.1,JMTime.two_dates.2.1,(contract_and_impact a false).1⟩

-- A sufficient factor for one particular question, not for the reasoning.
def remedyKey (e : Evidence) (p : Phase) (i : Impact) :=
  (e.withdrawalWritten,rejectGround e,e.findings,decide (i ≠ .none),decide (p = .named))

theorem reuse_exact (e f : Evidence) (p q : Phase) (i j : Impact)
    (a b : Alternatives) (s t : Bool) (h : remedyKey e p i = remedyKey f q j) :
    (dispose e .documents p i a s = .upheld .invalidateRestart ↔
     dispose f .documents q j b t = .upheld .invalidateRestart) := by
  rw [invalidate_iff,invalidate_iff]
  simp only [remedyKey,Prod.mk.injEq] at h
  obtain ⟨w,g,x,y,z⟩ := h
  rw [w,g,x]
  simp_all

theorem reason_not_reusable (a : Alternatives) :
    ¬ U2147.Factors (fun i => dispose clear .documents .named i a false)
      (fun i : Impact => i) := by
  intro stable
  have contra : Impact.possible = Impact.established :=
    stable .possible .established (remedy_independent clear a a false false)
  cases contra

theorem effect_still_unknown (a : Alternatives) :
    ¬ U2147.Factors (fun p : Phase => decide (p ≠ .beforeAward))
      (fun p => dispose clear .documents p .possible a false) := by
  intro stable
  have contra := stable .named .signed rfl
  change dispose clear .documents .named .possible a false =
         dispose clear .documents .signed .possible a false at contra
  rw [(contract_and_impact a false).1,(contract_and_impact a false).2.1] at contra
  cases contra

end JMOutcome

namespace JMCarry
open RuleGauge.Contest

-- Every role can be kept separate. External authorisation enters via 'allow'.
-- Tokens stand for complete, independently rechecked field contents.
inductive Field where
  | issue | answer | reason | source | opinion
  deriving DecidableEq

theorem least_review {T : Type} (old new : Field → T)
    (allow redo : Field → Prop) :
    U2147.Safe allow old new redo ↔
      ∀ i, ¬ (allow i ∧ old i = new i) → redo i :=
  U2147.least allow old new redo

theorem positive_control {T : Type} (old : Field → T) :
    U2147.Safe (fun _ => True) old old (fun _ => False) :=
  fun _ _ => ⟨trivial,rfl⟩

-- Source changed alone, not necessarily accompanied by a change in outcome.
-- Even unchanged text does not authorise reuse of the old opinion.
def old : Field → Bool := fun _ => false
def updated : Field → Bool := fun i => decide (i = .source)
def allowed : Field → Prop := fun i => i ≠ .opinion

theorem exact_rechecks (redo : Field → Prop) :
    U2147.Safe allowed old updated redo ↔ redo .source ∧ redo .opinion := by
  rw [least_review]
  constructor
  · intro h
    exact ⟨h .source (fun p => (by decide : false ≠ true) p.2),h .opinion (fun p => p.1 rfl)⟩
  · rintro ⟨s,o⟩ i bad
    cases i
    · exact False.elim (bad ⟨by unfold allowed; decide,rfl⟩)
    · exact False.elim (bad ⟨by unfold allowed; decide,rfl⟩)
    · exact False.elim (bad ⟨by unfold allowed; decide,rfl⟩)
    · exact s
    · exact o
end JMCarry
