import Business61
import Release62
/-!
The four predicates are the R61 projections. Closing a currently unrecorded
coordinate excludes every completion in which it was positive; it is a
mathematical condition on trustworthy records, not an evidentiary presumption.
-/
namespace Business62
open Business61 Kernel61
def keeps (a s i : Bool) : Prop := (a = true → i = true) ∧ (s = true → i = a)
def bar (p c : Bool) : Bool := answer noConfirm (sale p c) 3

def guarantee20 (p c sp sc : Bool) :=
  ∀ i j : Bool, keeps p sp i → keeps c sc j → bar i j = bar p c

/-- Only the absent coordinate that could change the current answer must be closed. -/
theorem article20 : ∀ p c sp sc : Bool, guarantee20 p c sp sc ↔
    (c = true ∨ (p = true ∧ sc = true) ∨ (p = false ∧ sp = true)) := by
  simp only [guarantee20,keeps,bar,confirm_exact]
  decide

theorem endpoints : bar false false = false ∧ bar true true = false ∧ bar true false = true := by
  simp only [bar,confirm_exact]
  decide

theorem positive_scope : bar true false = true ∧ bar true true = false := by
  simp only [bar,confirm_exact]
  decide

def confirmed (p j t : Bool) :=
  answer confirmedPayment (bid false false false false p j t) 7
def compatible (p j t : Bool) := (j = true ∨ t = true) → p = true
def close (sp sj st p j t : Bool) :=
  keeps false sp p ∧ keeps false sj j ∧ keeps false st t

def grant18 (restricted sp sj st : Bool) :=
  ∀ p j t : Bool, (restricted = true → compatible p j t) → close sp sj st p j t →
    confirmed p j t = confirmed false false false

theorem article18 : ∀ restricted sp sj st : Bool,
    grant18 restricted sp sj st ↔ sp = true ∨ (sj = true ∧ st = true) := by
  simp only [grant18,compatible,close,keeps,confirmed,qualified_limb]
  decide

def weakest18 (restricted sp sj st : Bool) :=
  grant18 restricted sp sj st ∧
  ∀ a b c : Bool, grant18 restricted a b c → ∀ p j t : Bool,
    (restricted = true → compatible p j t) → close a b c p j t → close sp sj st p j t

/-- Same lists are inclusion-minimal. A dependency changes which one is semantically weakest. -/
theorem weakest18_iff : ∀ restricted sp sj st : Bool,
    weakest18 restricted sp sj st ↔
      restricted = true ∧ sp = false ∧ sj = true ∧ st = true := by
  intro r a b c
  constructor
  · rintro ⟨enough,h⟩
    have single := h false true true ((article18 _ _ _ _).mpr (.inr ⟨rfl,rfl⟩))
      true false false (by simp [compatible]) (by simp [close,keeps])
    have ha : a = false := by
      cases ta : a
      · rfl
      · exact False.elim (Bool.false_ne_true (single.1.2 ta).symm)
    have hj := ((article18 _ _ _ _).mp enough).resolve_left
      (fun he => Bool.false_ne_true (ha.symm.trans he))
    refine ⟨?_,ha,hj⟩
    cases tr : r
    · have also := h true false false ((article18 _ _ _ _).mpr (.inl rfl))
        false true false (by simp [tr]) (by simp [close,keeps])
      exact False.elim (Bool.false_ne_true (also.2.1.2 hj.1).symm)
    · rfl
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    refine ⟨(article18 _ _ _ _).mpr (.inr ⟨rfl,rfl⟩),?_⟩
    intro x y z hv p j t hc hp
    have h := hv p j t hc hp
    have pair : j = false ∧ t = false := by
      simp only [confirmed,qualified_limb] at h
      have valid := hc rfl
      unfold compatible at valid
      cases j <;> cases t <;> cases p <;> simp_all
    simp [pair.1,pair.2,close,keeps]

/-- If the data are only a lower bound, a current record itself may be infeasible.
Here the observed J without recorded P forces P, invalidating the old output.
Demanding closure of P then leaves no completion. -/
theorem incomplete :
    confirmed false true false = false ∧
    (∃ p t : Bool, compatible p true t) ∧
    (∀ p t : Bool, compatible p true t → confirmed p true t = true) ∧
    ¬∃ p t : Bool, compatible p true t ∧ keeps false true p := by
  simp only [confirmed,qualified_limb,compatible,keeps]
  decide

def vec (l k d a : Bool) :=
  let v := bid l k d a false false false
  (answer relatedBidding v 4,answer relatedBidding v 5,answer relatedBidding v 6)

theorem article34 : ∀ sl sk sd sa : Bool,
    (∀ l k d a : Bool, keeps false sl l → keeps false sk k →
      keeps false sd d → keeps false sa a → vec l k d a = vec false false false false) ↔
    sl = true ∨ sk = true := by
  have small : ∀ l k d a, vec l k d a = (l && k,l && k && d,l && k && a) := actions
  intro sl sk sd sa
  cases sl <;> cases sk <;> cases sd <;> cases sa <;>
    simp [small,keeps, Bool.forall_bool]

theorem change_target : (vec true true false false).1 = (vec true true false true).1 ∧
    vec true true false false ≠ vec true true false true := by
  have small : ∀ l k d a, vec l k d a = (l && k,l && k && d,l && k && a) := actions
  simp only [small]
  decide

end Business62
