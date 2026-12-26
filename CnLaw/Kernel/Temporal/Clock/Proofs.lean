import CnLaw.Kernel.Temporal.Clock

namespace CnLaw.TemporalValidity.LegalBoundary

private def positionBefore : Option Nat → Option Nat → Prop
  | none, some _ => True
  | some a, some b => a < b
  | _, _ => False

theorem before_iff (a b : LegalBoundary basis) :
    a < b ↔ a.legalDay < b.legalDay ∨
      a.legalDay = b.legalDay ∧ positionBefore a.position b.position := by
  change a.before b = true ↔ _
  cases a <;> cases b <;> simp [before, legalDay, position, positionBefore] <;> omega

theorem before_irrefl (a : LegalBoundary basis) : ¬ a < a := by
  rw [before_iff]
  cases a <;> simp [legalDay, position, positionBefore]

theorem before_trans {a b c : LegalBoundary basis} (ab : a < b) (bc : b < c) : a < c := by
  rw [before_iff] at ab bc ⊢
  cases a <;> cases b <;> cases c <;>
    simp [legalDay, position, positionBefore] at ab bc ⊢ <;> unfold Day at * <;> omega

theorem samePoint_iff (a b : LegalBoundary basis) :
    (¬ a < b ∧ ¬ b < a) ↔ a.legalDay = b.legalDay ∧ a.position = b.position := by
  simp only [before_iff]
  cases a <;> cases b <;> simp [legalDay, position, positionBefore] <;> unfold Day at * <;> omega

theorem status_samePoint {a b : LegalBoundary basis}
    (w : ProvisionWindow (LegalBoundary basis))
    (sameDay : a.legalDay = b.legalDay) (samePosition : a.position = b.position) :
    w.statusAt a = w.statusAt b := by
  have h (x : LegalBoundary basis) : a.before x = b.before x := by
    simp only [before, sameDay, samePosition]
  unfold ProvisionWindow.statusAt
  simp only [LT.lt, h]

end CnLaw.TemporalValidity.LegalBoundary

namespace CnLaw.TemporalValidity

theorem BoundaryClock.coincident_legal_iff {basis : String} (a b : LegalBoundary basis) (nonempty : basis.isEmpty = false) :
    (BoundaryClock.legal basis).coincident a b = true ↔
      a.legalDay = b.legalDay ∧ a.position = b.position := by
  change (if a == b then true else if basis.isEmpty then false else
    a.legalDay == a.legalDay && b.legalDay == b.legalDay && a.legalDay == b.legalDay &&
    a.position == b.position && !(a < b) && !(b < a)) = true ↔ _
  by_cases h : a = b
  · subst b; simp
  · simp [h, nonempty, and_assoc, LegalBoundary.samePoint_iff]
    exact And.intro

end CnLaw.TemporalValidity
