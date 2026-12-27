import Order
import Hearing
-- A ranking of observed changes and a decision whether it is safe to
-- return the old answer are two distinct functions.
namespace Screen
inductive Lane where | hold | value | path | source | stable
  deriving DecidableEq, Repr
structure View where
  trusted : Bool
  externalDelta : Bool
  pathDelta : Bool
  sourceDelta : Bool
def lane (v : View) : Lane :=
  if !v.trusted then .hold else if v.externalDelta then .value else
    if v.pathDelta then .path else if v.sourceDelta then .source else .stable

theorem priority (v : View) :
    lane v = .value ↔ v.trusted = true ∧ v.externalDelta = true := by
  rcases v with ⟨t,d,p,s⟩
  cases t <;> cases d <;> cases p <;> cases s <;> decide

theorem absent (v : View) : lane v = .hold ↔ v.trusted = false := by
  rcases v with ⟨t,d,p,s⟩
  cases t <;> cases d <;> cases p <;> cases s <;> decide

-- Only a necessary screening policy for notes on unchanged material.
-- Positive means "eligible to check", never "signed".
def candidate (v : View) (sameQuestion sameReasons history permission : Bool) :=
  decide (lane v = .stable) && sameQuestion && sameReasons && history && permission

theorem noCarry (v : View) (q r h p : Bool) (change : v.sourceDelta = true) :
    candidate v q r h p = false := by
  rcases v with ⟨t,d,a,s⟩
  change s = true at change
  subst s
  cases t <;> cases d <;> cases a <;> rfl

theorem noHistory (v : View) (q r p : Bool) :
    candidate v q r false p = false := by simp [candidate]

-- 'verified' means that there is a trusted proof about THIS target.
-- A trusted external value on its own does not supply this bit.
def reopen (verified permitted targetDelta : Bool) :=
  !verified || !permitted || targetDelta

theorem reopen_iff (v p d : Bool) :
    reopen v p d = true ↔ (¬ p = true ∨ ¬ v = true ∨ d = true) := by
  cases v <;> cases p <;> cases d <;> decide

open ImpactDispatch
theorem verifiedPolicy (ok auth : Item → Bool) :
    let tr := fun i => ok i = true
    let grant := fun i => auth i = true
    let ask := fun i => reopen (ok i) (auth i) (mark i) = true
    (Safe46.replay (Routing.Ticket (Registered.job (plan tr grant)))
        ask (Registered.record (plan tr grant) fresh) = fresh) ∧
    (∀ s, Safe46.Correct (Routing.Ticket (Registered.job (plan tr grant)))
        (Signed.Fits (Registered.Known (plan tr grant))) s ↔ ∀ i, ask i → s i) := by
  intro tr grant ask
  have eq : ask = openItem tr grant := by
    funext i
    exact propext (reopen_iff _ _ _)
  rw [eq]
  exact ⟨(endToEnd tr grant).2,(endToEnd tr grant).1⟩

-- The same ranking can coexist with different action decisions even
-- with every gate trusted. The changed external fact can be masked.
theorem laneAloneCannotDecide :
    ¬ ∃ g : Lane → Bool, ∀ b : Bool, g (lane ⟨true,true,true,true⟩) =
      reopen true true (b && true) := by
  rintro ⟨g,h⟩
  have c := (h true).symm.trans (h false)
  exact Bool.noConfusion c

end Screen
