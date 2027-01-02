import BeforeAlias
import CnLaw.Semantics.Constitutional.PeopleAssessors.RightsManagementAndGuarantees
import CnLaw.Findings.NationalAudit.Social
import Tight
import Precheck
import Optimum

namespace Native29
open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitutional.PeopleAssessors
open CnLaw.Findings.NationalAudit
open Live29

def code : FactStatus → Nat
 | .negated => 0
 | .undetermined => 1
 | .established => 2

def old30 := RightsManagementAndGuaranteesPrev.art30AllowanceAndExpenseModel.expected
def new30 := RightsManagementAndGuarantees.art30AllowanceAndExpenseModel.expected
def old29 := RightsManagementAndGuaranteesPrev.art29EmployerProtectionModel.expected
def new29 := RightsManagementAndGuarantees.art29EmployerProtectionModel.expected

-- Native production functions. The old alias is independently matched against
-- the unrenamed base version by definitional equality in AliasMatch.
theorem equal29 : old29 = new29 := by rfl

theorem old_status (d : FactStatus) (n : Nat) (e : FactStatus) :
    old30 d n e = (if n = 0 then .negated else d, d.and e) := by
  cases n <;> cases d <;> rfl

theorem jointGate (d : FactStatus) (n : Nat) (e : FactStatus) :
    code e ≤ code d ↔ old30 d n e = new30 d n e := by
  rw [old_status]
  unfold new30
  rw [RightsManagementAndGuarantees.art30_subsidy_status]
  simp only [Prod.mk.injEq, true_and]
  cases d <;> cases e <;> decide

theorem dayGate (d : FactStatus) (n : Nat) (e : FactStatus) :
    (old30 d n e).1 = (new30 d n e).1 := by
  rw [old_status]
  unfold new30
  rw [RightsManagementAndGuarantees.art30_subsidy_status]

theorem expenseGate (d : FactStatus) (n : Nat) (e : FactStatus) :
    code e ≤ code d ↔ (old30 d n e).2 = (new30 d n e).2 := by
  rw [jointGate]
  exact ⟨fun h => congrArg Prod.snd h,fun h => Prod.ext (dayGate d n e) h⟩

-- The two public iff statements can both be true and still miss this case
-- when the observable is collapsed to "established or not".
theorem positiveGate (d : FactStatus) (n : Nat) (e : FactStatus) :
    (d = .established ∨ e ≠ .established) ↔
    ((old30 d n e).2 = .established ↔ (new30 d n e).2 = .established) := by
  unfold old30 new30
  rw [(RightsManagementAndGuaranteesPrev.art30_allowance_and_expense_iff d n e).2.1,
      (RightsManagementAndGuarantees.art30_allowance_and_expense_iff d n e).2.1]
  cases d <;> cases e <;> decide

theorem lossIff (d : FactStatus) (n : Nat) (e : FactStatus) :
    (((old30 d n e).2 = .established ↔ (new30 d n e).2 = .established) ∧
     old30 d n e ≠ new30 d n e) ↔ d = .negated ∧ e = .undetermined := by
  simp only [← positiveGate, ne_eq, ← jointGate]
  cases d <;> cases e <;> decide

-- Under a domain relation not asserting identical slot meanings, preserving
-- the first and the second output are independent obligations.
theorem migrated (d d' e e' : FactStatus) (n n' : Nat) :
    old30 d n e = new30 d' n' e' ↔
    (if n = 0 then .negated else d) = (if n' = 0 then .negated else d') ∧
    d.and e = e' := by
  rw [old_status]
  unfold new30
  rw [RightsManagementAndGuarantees.art30_subsidy_status]
  simp only [Prod.mk.injEq]

theorem changedInput :
    code .established ≤ code .established ∧
    old30 .established 1 .established ≠ new30 .established 0 .established := by decide

theorem windowGate (h m : Nat) :
    m ≠ h+1 ↔
      (Social.inArt82DoubleWageWindow h m ↔ SocialTight.inArt82DoubleWageWindow h m) := by
  unfold Social.inArt82DoubleWageWindow SocialTight.inArt82DoubleWageWindow
  omega

theorem changedChildSameParent (h : Nat) :
    (Social.inArt82DoubleWageWindow h (h+1) ∧
      ¬ SocialTight.inArt82DoubleWageWindow h (h+1)) ∧
    ((∀ m, Social.inArt82DoubleWageWindow h m → m < Social.laborLawEffectiveMonth) ↔
     (∀ m, SocialTight.inArt82DoubleWageWindow h m → m < SocialTight.laborLawEffectiveMonth)) := by
  refine ⟨?_,(Social.laborContract_art97_month_boundary h).1.trans
      (SocialTight.laborContract_art97_month_boundary h).1.symm⟩
  unfold Social.inArt82DoubleWageWindow SocialTight.inArt82DoubleWageWindow
  omega

theorem parentNotVacuous (h : Nat) (legacy : h + 12 ≤ Social.laborLawEffectiveMonth) :
    ∃ m, Social.inArt82DoubleWageWindow h m ∧ SocialTight.inArt82DoubleWageWindow h m ∧
      m < Social.laborLawEffectiveMonth ∧ m < SocialTight.laborLawEffectiveMonth := by
  have a := (Social.laborContract_art97_legacy_employee_sanction_vacuum h legacy).1
  have b := (SocialTight.laborContract_art97_legacy_employee_sanction_vacuum h legacy).1
  have u : Social.inArt82DoubleWageWindow h (h+11) := by
    unfold Social.inArt82DoubleWageWindow; omega
  have v : SocialTight.inArt82DoubleWageWindow h (h+11) := by
    unfold SocialTight.inArt82DoubleWageWindow; omega
  exact ⟨h+11,u,v,a _ u,b _ v⟩

end Native29
