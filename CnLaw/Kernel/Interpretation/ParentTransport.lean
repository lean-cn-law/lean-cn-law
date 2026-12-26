import CnLaw.Kernel.Interpretation.Core

/-! # Checked transport of node comparisons through a parent -/

namespace CnLaw.Interpretation.NodeObservation

/-- A false branch is decisive, but an unresolved branch is not an affirmation. -/
def andKnown : Option Bool → Option Bool → Option Bool
  | some false, _ | _, some false => some false
  | some true, some true => some true
  | _, _ => none

/-- Checked parent answers at the child's actual facts and instant. The result
says nothing about other inputs. -/
inductive ComparisonEvidence {Facts Instant Answer : Type}
    (before after : Facts → Instant → Option Answer) (facts : Facts) (instant : Instant) where
  | distinguished (witness : DifferenceAt before after facts instant)
  | sameHere (answer : Answer) (beforeKnown : before facts instant = some answer)
      (afterKnown : after facts instant = some answer)
  | unresolved (missing : before facts instant = none ∨ after facts instant = none)

def ComparisonEvidence.kind (evidence : ComparisonEvidence before after facts instant) : Comparison :=
  match evidence with
  | .distinguished _ => .distinguished
  | .sameHere _ _ _ => .sameHere
  | .unresolved _ => .unresolved

theorem ComparisonEvidence.agrees [DecidableEq Answer]
    {before after : Facts → Instant → Option Answer} {facts : Facts} {instant : Instant}
    (evidence : ComparisonEvidence before after facts instant) :
    evidence.kind = compareKnown (before facts instant) (after facts instant) := by
  cases evidence with
  | distinguished witness => exact witness.comparison.symm
  | sameHere answer beforeKnown afterKnown =>
      simp [ComparisonEvidence.kind, compareKnown, beforeKnown, afterKnown]
  | unresolved missing =>
      rcases missing with left | right
      · simp [ComparisonEvidence.kind, compareKnown, left]
      · change Comparison.unresolved = _
        rw [right]
        cases before facts instant <;> rfl

/-- Even equality or an unresolved result requires parent applicability. -/
structure ApplicableComparisonAt {Facts Instant Answer : Type}
    (inScope : Facts → Instant → Prop)
    (before after : Facts → Instant → Option Answer) (facts : Facts) (instant : Instant) where
  applicable : inScope facts instant
  evidence : ComparisonEvidence before after facts instant

/-- Reuse the child witness. The typed parent operation and its scope are
explicit; the kernel never infers either from syntax or names. -/
def ApplicableDifferenceAt.compareThrough [DecidableEq Judgment]
    {childScope parentScope : Facts → Instant → Prop}
    {before after : Facts → Instant → Option Child} {facts : Facts} {instant : Instant}
    (child : ApplicableDifferenceAt childScope before after facts instant)
    (compose : Facts → Instant → Child → Option Judgment)
    (inParentScope : parentScope facts instant) :
    ApplicableComparisonAt parentScope
      (observeThrough compose before) (observeThrough compose after) facts instant := by
  refine ⟨inParentScope, ?_⟩
  cases leftKnown : compose facts instant child.difference.left with
  | none =>
    exact .unresolved (.inl (by
      unfold observeThrough
      rw [child.difference.beforeKnown]
      exact leftKnown))
  | some left =>
    cases rightKnown : compose facts instant child.difference.right with
    | none =>
      exact .unresolved (.inr (by
        unfold observeThrough
        rw [child.difference.afterKnown]
        exact rightKnown))
    | some right =>
      if equal : left = right then
        subst right
        have same := child.difference.sameJudgmentHere compose leftKnown rightKnown
        exact .sameHere left same.1 same.2
      else
        exact .distinguished (child.difference.through compose leftKnown rightKnown equal)

namespace TransportRegression

private def before : Bool → Nat → Option Bool := fun _ _ => some true
private def after : Bool → Nat → Option Bool := fun _ _ => some false
private def childScope (_ : Bool) (instant : Nat) : Prop := instant = 7
private def parentScope (fact : Bool) (instant : Nat) : Prop := fact = true ∧ instant = 7

private def child : ApplicableDifferenceAt childScope before after true 7 :=
  ⟨rfl, ⟨true, false, rfl, rfl, by decide⟩⟩

private def through (compose : Bool → Nat → Bool → Option Bool) :=
  child.compareThrough (parentScope := parentScope) compose ⟨rfl, rfl⟩

example : (through (fun _ _ answer => some answer)).evidence.kind = .distinguished := rfl
example : (through (fun _ _ answer => orKnown (some answer) (some false))).evidence.kind =
    .distinguished := rfl
example : (through (fun _ _ answer => orKnown (some answer) (some true))).evidence.kind =
    .sameHere := rfl
example : (through (fun _ _ answer => orKnown (some answer) none)).evidence.kind =
    .unresolved := rfl
example : (through (fun _ _ answer => andKnown (some answer) (some true))).evidence.kind =
    .distinguished := rfl
example : (through (fun _ _ answer => andKnown (some answer) (some false))).evidence.kind =
    .sameHere := rfl
example : (through (fun _ _ answer => andKnown (some answer) none)).evidence.kind =
    .unresolved := rfl
example : (through (fun _ _ _ => none)).evidence.kind = .unresolved := rfl

end TransportRegression

end CnLaw.Interpretation.NodeObservation
