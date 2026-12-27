import Channels
import CnLaw.Impact.C19Direct
import CnLaw.Impact.C38Direct
namespace ImpactAge
open CnLaw.Semantics.CriminalApplicability

theorem mask19 (y : Nat) (f : AgeFacts) (d : Bool) :
    via19 d (before y f) ≠ via19 d (after y f) ↔
    d = true ∧ 12 ≤ y ∧ y < 14 ∧ exceptionalAtTwelve f = true := by
  rw [via19,via19,Channel.fixedGate,band]

theorem mask38 (y : Nat) (f : AgeFacts) (g : Bool) :
    via38 y g (before y f) ≠ via38 y g (after y f) ↔
    g = true ∧ 12 ≤ y ∧ y < 14 ∧ exceptionalAtTwelve f = true := by
  rw [via38,via38,Channel.fixedGate,band]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨by have := h.2.2.1; omega,h.1⟩,h.2⟩⟩

theorem matching (y : Nat) (f : AgeFacts) :
    ((before y f ≠ after y f) ↔
      (via19 true (before y f) ≠ via19 true (after y f))) ∧
    ((before y f ≠ after y f) ↔
      (via38 y true (before y f) ≠ via38 y true (after y f))) := by
  simp only [mask19,mask38,band,true_and,iff_self,and_self]

theorem endpoints (y : Nat) (f : AgeFacts) (d g : Bool) :
    direct19 y f d = via19 d (after y f) ∧ direct38 y f g = via38 y g (after y f) :=
  ⟨rfl,rfl⟩

theorem incompleteCannotCollapse (y : Nat) (f : AgeFacts) (l : 12 ≤ y) (r : y < 14)
    (qual : exceptionalAtTwelve { f with sppApproved := true } = true) :
    via19 true (after y {f with sppApproved := true}) ≠
    via19 true (after y {f with sppApproved := false}) := by
  simpa [via19] using unknownApproval y f l r qual

end ImpactAge
