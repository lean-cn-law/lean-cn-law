import Dates53
import Books51
namespace Targets53
open CnLaw.Semantics.TortLiabilityBoundaries Cases42
variable {X K I : Type}
def adequate (key : X → K) (target : I → X → Bool) :=
  ∀ x y, key x = key y → ∀ i, target i x = target i y
def identifier (key : X → K) := ∀ x y, key x = key y → x = y

theorem sufficient (key : X → K) (target : I → X → Bool) :
    adequate key target ↔ ∃ lookup : K → I → Bool, ∀ x i, lookup (key x) i = target i x := by
  classical
  constructor
  · intro h
    let ask := fun k i => decide (∃ x, key x = k ∧ target i x = true)
    refine ⟨ask,?_⟩
    intro x i
    cases t : target i x with
    | true => exact decide_eq_true ⟨x,rfl,t⟩
    | false =>
      apply decide_eq_false
      rintro ⟨y,e,p⟩
      exact Bool.false_ne_true (t.symm.trans ((h x y e.symm i).trans p))
  · rintro ⟨look,h⟩ x y e i
    rw [← h x i,← h y i,e]

/-- Restrict to the model's three positive entry conditions. The two
coordinates are intent and gross negligence, separately. -/
abbrev Flags := Bool × Bool
def exceptional (x : Flags) := x.1 || x.2
def input (x : Flags) (i : Nat) : Bool :=
  if i = 3 then x.1 else if i = 4 then x.2 else true
def limited (x : Flags) := Source42.eval (input x) risk
def reason (q : Bool) (x : Flags) := if q then x.1 else x.2

theorem article1176 (x : Flags) :
    limited x = true ↔ selfRiskParticipantOutcome true true true x.1 x.2 = .noLiability :=
  riskExact (input x)

theorem oneQuestion (key : Flags → K) :
    adequate key (fun _ : Unit => limited) ↔
      ∀ a b, key a = key b → exceptional a = exceptional b := by
  have law (x : Flags) : limited x = !exceptional x := by
    rcases x with ⟨a,b⟩
    cases a <;> cases b <;> rfl
  constructor
  · intro h a b e
    have d := h a b e ()
    change limited a = limited b at d
    rw [law,law] at d
    simpa using congrArg Bool.not d
  · intro h a b e _
    change limited a = limited b
    rw [law,law,h a b e]

theorem twoQuestions (key : Flags → K) : adequate key reason ↔ identifier key := by
  constructor
  · intro h x y e
    exact Prod.ext (h x y e true) (h x y e false)
  · intro h x y e i
    rw [h x y e]

theorem losesWhy :
    adequate exceptional (fun _ : Unit => limited) ∧ ¬adequate exceptional reason := by
  refine ⟨(oneQuestion _).mpr (fun _ _ => id),?_⟩
  intro f
  have h := (twoQuestions _).mp f (true,false) (false,true) rfl
  cases h

def accrual (x : State) := recourseAgainstThirdParty x.1 && x.2
def route (x : State) := recourseAgainstThirdParty x.1

theorem reduced (x : State) : accrual x = true ↔ accrued x := by
  simp [accrual,accrued,recourseAgainstThirdParty]

theorem routeCollision :
    ¬adequate route (fun _ : Unit => accrual) := by
  intro h
  obtain ⟨f,e⟩ := (sufficient route _).mp h
  apply informationLost
  refine ⟨fun s => f (recourseAgainstThirdParty s) () = true,?_⟩
  intro x
  change accrued x ↔ f (route x) () = true
  rw [e]
  exact (reduced _).symm

/-- A common outcome is not evidence that the earlier role, reason or
version can be reused. No claim is made about facts outside these slices. -/
theorem typedCounterexample :
    (¬adequate exceptional reason) ∧
    (¬adequate route (fun _ : Unit => accrual)) ∧
    ¬Dates53.supports (fun a => a ∈ [Dates53.base,Dates53.revised])
      (Dates53.profile [Dates53.base]) :=
  ⟨losesWhy.2,routeCollision,Dates53.oldCannotCover⟩
end Targets53

#print axioms Targets53.sufficient
#print axioms Targets53.article1176
#print axioms Targets53.oneQuestion
#print axioms Targets53.twoQuestions
#print axioms Targets53.losesWhy
#print axioms Targets53.reduced
#print axioms Targets53.routeCollision
#print axioms Targets53.typedCounterexample
