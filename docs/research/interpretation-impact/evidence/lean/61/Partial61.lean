import Cases61
/-! Exact joint answer sets under one missing Boolean, not a componentwise product. -/
namespace Partial61
open Cases61 Business61 Kernel61

def project {Y : Type} (x : Option Bool) (out : Bool → Y) (y : Y) :=
  ∃ t, possible x t ∧ out t = y

def enumerate {Y : Type} (x : Option Bool) (out : Bool → Y) : List Y :=
  match x with
  | none => [out false,out true]
  | some t => [out t]

theorem cases_exact {Y : Type} (out : Bool → Y) (y : Y) :
    project none out y ↔ y = out false ∨ y = out true := by
  constructor
  · rintro ⟨b,_,h⟩
    cases b
    · exact .inl h.symm
    · exact .inr h.symm
  · rintro (a|a)
    · exact ⟨false,unknown_both.1,a.symm⟩
    · exact ⟨true,unknown_both.2,a.symm⟩

theorem known {Y : Type} (b : Bool) (out : Bool → Y) (y : Y) :
    project (some b) out y ↔ y = out b := by
  constructor
  · rintro ⟨t,h,e⟩
    rw [(resolved b t).mp h,e]
  · intro h
    exact ⟨b,(resolved b b).mpr rfl,h.symm⟩

theorem executable {Y : Type} (x : Option Bool) (out : Bool → Y) (y : Y) :
    y ∈ enumerate x out ↔ project x out y := by
  cases x <;> simp [enumerate,known,cases_exact]

def voucher (k : Bool) := retention (sample k)
def noApproval (b : Bool) := answer noConfirm (sale true b) 3
def relation (k : Bool) :=
  let v := bid true k true false false false false
  (answer relatedBidding v 4,answer relatedBidding v 5,answer relatedBidding v 6)

theorem receipt_target (b : Bool) : voucher b = b := retained b
theorem confirm_target (b : Bool) : noApproval b = !b := by
  unfold noApproval
  rw [confirm_exact]
  rfl
theorem joint_target (k : Bool) : relation k = (k,k,false) := by
  cases k <;> decide

theorem receipt_set (y : Bool) : project none voucher y ↔ y = false ∨ y = true := by
  rw [cases_exact,receipt_target,receipt_target]
theorem confirmation_set (y : Bool) : project none noApproval y ↔ y = true ∨ y = false := by
  rw [cases_exact,confirm_target,confirm_target]
  rfl
theorem link_set (y : Bool × Bool × Bool) :
    project none relation y ↔ y = (false,false,false) ∨ y = (true,true,false) := by
  rw [cases_exact,joint_target,joint_target]

theorem partial_contrast :
    false ∈ enumerate none voucher ∧ true ∈ enumerate none voucher ∧
    false ∈ enumerate none noApproval ∧ true ∈ enumerate none noApproval ∧
    false ∉ enumerate (some false) noApproval ∧
    (true,false,false) ∉ enumerate none relation ∧
    (false,true,false) ∉ enumerate none relation ∧
    (false,false,false) ∈ enumerate none relation ∧
    (true,true,false) ∈ enumerate none relation := by decide
end Partial61
