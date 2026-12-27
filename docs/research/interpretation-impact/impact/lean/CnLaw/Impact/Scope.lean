import CnLaw.Semantics.Criminal.GeneralProvisions.Applicability

/- The pre-amendment class is supplied *on the agreed overlap*. In
   particular the last listed class is only used for an act admitted
   under both labels. The counterfactual for a different classification
   is tested separately. The output is just the age obstacle. -/
namespace ImpactAge
open CnLaw.Semantics.CriminalApplicability

def listedOld (f : AgeFacts) : Bool :=
  match f.conduct, f.harm with
  | .other, _ | .intentionalInjury, .other => false
  | _, _ => true

def formerWith (listed : Bool) (y : Nat) : Bool :=
  !(decide (16 ≤ y) || (decide (14 ≤ y) && listed))

def before (y : Nat) (f : AgeFacts) := formerWith (listedOld f) y
def after (y : Nat) (f : AgeFacts) := !ageCondition y f

theorem agreed (f : AgeFacts) : listedOld f = listedAtFourteen f := by
  rcases f with ⟨c,h,e,a⟩
  cases c <;> cases h <;> rfl

theorem band (y : Nat) (f : AgeFacts) :
    (before y f ≠ after y f) ↔
      12 ≤ y ∧ y < 14 ∧ exceptionalAtTwelve f = true := by
  have b := age_bands y f
  unfold before formerWith after
  rw [agreed]
  cases h1 : listedAtFourteen f <;> cases h2 : exceptionalAtTwelve f <;>
    cases h3 : ageCondition y f <;> simp [h1,h2,h3] at b <;>
    simp <;> omega

theorem staysIfNotApproved (y : Nat) (f : AgeFacts) (h : y < 14) :
    before y { f with sppApproved := false } = true ∧
    after y { f with sppApproved := false } = true := by
  simp [before, formerWith, after, lower_band_requires_approval f y h,
    show ¬16 ≤ y by omega, show ¬14 ≤ y by omega]

theorem unknownApproval (y : Nat) (f : AgeFacts) (l : 12 ≤ y) (r : y < 14)
    (qual : exceptionalAtTwelve { f with sppApproved := true } = true) :
    after y { f with sppApproved := true } ≠ after y { f with sppApproved := false } := by
  rw [(staysIfNotApproved y f r).2]
  have yes := (age_bands y { f with sppApproved := true }).2 (.inr (.inr ⟨l,r,qual⟩))
  simp [after, yes]

theorem direction (y : Nat) (f : AgeFacts) (d : before y f ≠ after y f) :
    before y f = true ∧ after y f = false := by
  obtain ⟨l,r,q⟩ := (band y f).1 d
  have yes := (age_bands y f).2 (.inr (.inr ⟨l,r,q⟩))
  simp [before, formerWith, after, yes, show ¬16 ≤ y by omega, show ¬14 ≤ y by omega]

theorem relabel (y : Nat) (f : AgeFacts) (l : 14 ≤ y) (r : y < 16)
    (h : listedAtFourteen f = true) :
    formerWith false y ≠ after y f ∧ before y f = after y f := by
  have yes := (age_bands y f).2 (.inr (.inl ⟨l,r,h⟩))
  simp [formerWith, before, after, agreed, h, yes, l, show ¬16 ≤ y by omega]

end ImpactAge
