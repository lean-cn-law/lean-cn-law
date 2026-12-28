import CnLaw.Semantics.Administrative.AdministrativePenalty.Capacity
import CnLaw.Semantics.Social.WorkInjury.ThirdPartyRecognitionAndBenefits
import TargetIndex

namespace ManyValues
open CnLaw.Semantics.AdministrativePenaltyCapacity
-- No classification of the person's condition is needed for this particular
-- effect under 14. This does not certify the factual basis for other duties.
theorem minor_all (age : Nat) (lt : age < 14) (s : State) :
    assess age s = .noPenalty :=
  (noPenalty_iff age s).mpr (.inl lt)

theorem age13_all (n : Nat) (h : n < 14) :
    Safe46.Clear (W:=State) (I:=Unit)
      ⟨fun _ => .noPenalty,fun w _ => assess n w,fun _ => True⟩
      (fun _ => True) () :=
  ⟨⟨.outsideArt31,trivial⟩,trivial,fun s _ => (minor_all n h s).symm⟩

theorem teen_core (y : Nat) (a : 14 ≤ y) (b : y < 18) (s t : State) :
    assess y s = assess y t ↔ (incapable s ↔ incapable t) := by
  constructor
  · intro e
    have k := noPenalty_iff y s
    rw [e,noPenalty_iff] at k
    simpa [Nat.not_lt.mpr a] using k.symm
  · intro e
    by_cases h : incapable s
    · exact ((noPenalty_iff y s).mpr (.inr h)).trans
        ((noPenalty_iff y t).mpr (.inr (e.mp h))).symm
    · exact ((mustLessen_iff y s).mpr ⟨a,b,h⟩).trans
        ((mustLessen_iff y t).mpr ⟨a,b,fun k => h (e.mpr k)⟩).symm

-- The two relevant components of capacity are not sufficient for adults.
theorem adult_miss (y : Nat) (adult : 18 ≤ y) :
    (incapable .lucidInterval ↔ incapable .outsideArt31) ∧
    assess y .lucidInterval ≠ assess y .outsideArt31 := by
  refine ⟨Iff.rfl,?_⟩
  rw [(mustPenalize_iff _ _).mpr ⟨adult,rfl⟩,
      (noRule_iff _ _).mpr ⟨adult,.inl rfl⟩]
  decide

def band (n : Nat) := if n < 14 then 0 else if n < 18 then 1 else 2
theorem band_constant (x y : Nat) (s : State) (e : band x = band y) :
    assess x s = assess y s := by
  unfold band at e
  have a : x < 14 ↔ y < 14 := by (repeat' split at e) <;> omega
  have b : x < 18 ↔ y < 18 := by (repeat' split at e) <;> omega
  simp only [assess,a,b]

-- A coarse sufficient policy. It avoids deriving any new classification for an
-- adult unless the band and the full condition are unchanged, or an explicit
-- independent certificate is supplied.
def identical (s t : State) : Bool :=
  match s,t with
  | .outsideArt31,.outsideArt31 | .lucidInterval,.lucidInterval => true
  | .covered a b,.covered c d => decide (a = c ∧ b = d)
  | _,_ => false

theorem identical_ok (s t : State) : identical s t = true ↔ s = t := by
  cases s <;> cases t <;> simp [identical]

def absent : State → Bool
  | .covered r c => decide (r = .absent ∨ c = .absent)
  | _ => false

theorem absent_ok (s : State) : absent s = true ↔ incapable s := by
  cases s <;> simp [absent,incapable]

def admin (x y : Nat) (s t : State) : Bool :=
  decide (band x = band y) &&
    (decide (x < 14) || identical s t || (decide (x < 18) && (absent s == absent t)))

theorem admin_ok (x y : Nat) (s t : State) (h : admin x y s t = true) :
    assess x s = assess y t := by
  simp only [admin,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    decide_eq_true_eq,identical_ok] at h
  rw [← band_constant x y t h.1]
  by_cases a : x < 14
  · rw [minor_all _ a,minor_all _ a]
  rcases h.2 with (k|k)|⟨b,e⟩
  · contradiction
  · rw [k]
  · apply (teen_core x (by omega) b s t).mpr
    rw [← absent_ok,← absent_ok,e]

open CnLaw.Semantics.ThirdPartyWorkInjury

theorem compensation_independent (cause reason : Bool) (s u v : Option Bool)
    (item : BenefitItem) :
    reviewPaymentRefusal cause reason ⟨s,u⟩ item =
    reviewPaymentRefusal cause reason ⟨s,v⟩ item := rfl

-- No determination of benefit entitlement follows from outsideParagraph.
theorem both_out (a b c d : Bool) (h k : CivilHistory) (i j : BenefitItem)
    (x : ¬ (a = true ∧ b = true)) (y : ¬ (c = true ∧ d = true)) :
    reviewPaymentRefusal a b h i = reviewPaymentRefusal c d k j :=
  ((payment_refusal_outside_iff _ _ _ _).mpr x).trans
    ((payment_refusal_outside_iff _ _ _ _).mpr y).symm

-- Even the entire expense split, not just its first coordinate, can be a key.
theorem medical_injective (x p y q : Nat) (u v : Option Bool) (a : p ≤ x) (b : q ≤ y) :
    reviewPaymentRefusal true true ⟨some true,u⟩ (.medical x (some p)) =
    reviewPaymentRefusal true true ⟨some true,v⟩ (.medical y (some q)) ↔ x = y ∧ p = q := by
  rw [(medical_exception_exact u x p a).1,(medical_exception_exact v y q b).1]
  simp only [PaymentRefusalReview.medical.injEq]
  omega

theorem unresolved_collision (n : Nat) :
    reviewPaymentRefusal true true ⟨some true,none⟩ (.medical n none) =
    reviewPaymentRefusal true true ⟨some true,none⟩ (.medical n (some (n+1))) ∧
    reviewPaymentRefusal true true ⟨some true,none⟩ (.medical n none) ≠
    reviewPaymentRefusal true true ⟨some true,none⟩ (.medical n (some 0)) := by
  obtain ⟨a,b⟩ := medical_evidence_unresolved none n (n+1) (by omega)
  rw [a,b,(medical_zero_and_one_fen none n).1]
  simp

end ManyValues
