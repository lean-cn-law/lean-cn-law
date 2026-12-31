-- @audit-tag stable-data-certificate
import CnLaw.Semantics.Constitution.Tests.Sources.CongressPersonnel.Expected
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Personnel

namespace CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel.Certificate
open CnLaw.Syntax.Static

/-- Check a selected roster in one traversal. Do not construct a second
table of semantic rows: each expected row is compared immediately to its
actual selected point. No missing row can equal an explicit empty row. -/
private def checkRows (plan : RosterPlan) (expected : Nat → List CnLaw.Semantics.Constitution.Personnel.Power) : Bool :=
  plan.keys.all fun i => decide (plan.read i = some (expected i))

private theorem checkRows_sound (plan : RosterPlan)
    (expected : Nat → List CnLaw.Semantics.Constitution.Personnel.Power)
    (checked : checkRows plan expected = true) :
    plan.rows = some (plan.keys.map expected) := by
  unfold RosterPlan.rows
  apply mapM_eq_some_of_roster_points
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp checked i hi)

private def checkSelection (p : Option RosterPlan) (expected : Selection) : Bool :=
  match p with
  | none => false
  | some plan => decide (plan.header = expected.header) &&
      checkRows plan (fun i => expected.rows[i]?.getD [])

private theorem checkSelection_sound (p : Option RosterPlan) (expected : Selection)
    (lengthCorrect : expected.addresses.length = expected.rows.length)
    (rowsCorrect : (List.range expected.addresses.length).map
        (fun i => expected.rows[i]?.getD []) = expected.rows)
    (checked : checkSelection p expected = true) :
    p.bind RosterPlan.selection = some expected := by
  cases p with
  | none => cases checked
  | some plan =>
    have checks : (decide (plan.header = expected.header) &&
        checkRows plan (fun i => expected.rows[i]?.getD [])) = true := checked
    have parts := Bool.and_eq_true_iff.mp checks
    have header : plan.header = expected.header := of_decide_eq_true parts.1
    have addressEq : plan.addresses = expected.addresses :=
      congrArg RosterHeader.addresses header
    have rows := checkRows_sound plan (fun i => expected.rows[i]?.getD []) parts.2
    rw [RosterPlan.keys,addressEq,rowsCorrect] at rows
    exact selection_from_parts (some plan) expected (congrArg some header) rows

private def checkRemoval (p : Option RemovalPlan) (expected : RemovalSelection) : Bool :=
  match p with
  | none => false
  | some plan => decide (plan.header = expected.header) &&
      checkRows plan.roster (fun i => expected.rows[i]?.getD [])

private theorem checkRemoval_sound (p : Option RemovalPlan) (expected : RemovalSelection)
    (lengthCorrect : expected.addresses.length = expected.rows.length)
    (rowsCorrect : (List.range expected.addresses.length).map
        (fun i => expected.rows[i]?.getD []) = expected.rows)
    (checked : checkRemoval p expected = true) :
    p.bind RemovalPlan.selection = some expected := by
  cases p with
  | none => cases checked
  | some plan =>
    have checks : (decide (plan.header = expected.header) &&
        checkRows plan.roster (fun i => expected.rows[i]?.getD [])) = true := checked
    have parts := Bool.and_eq_true_iff.mp checks
    have header : plan.header = expected.header := of_decide_eq_true parts.1
    have addressEq : plan.roster.addresses = expected.addresses :=
      congrArg (fun h : RemovalHeader => h.roster.addresses) header
    have rows := checkRows_sound plan.roster (fun i => expected.rows[i]?.getD []) parts.2
    rw [RosterPlan.keys,addressEq,rowsCorrect] at rows
    exact removal_from_parts (some plan) expected (congrArg some header) rows

/-- One closed computation per selected plan, including complete source
geometry and all members. The proof itself then uses only abstract laws. -/
theorem selectionData_agrees_with_selected_source :
    selectionAt? .amended2018 = some Data.selection :=
  checkSelection_sound (selectionPlanAt? .amended2018) Data.selection selectionShape
    selectionExpectedRows (by decide +kernel)

theorem removalData_agrees_with_selected_source :
    removalAt? .amended2018 = some Data.removal :=
  checkRemoval_sound (removalPlanAt? .amended2018) Data.removal removalShape
    removalExpectedRows (by decide +kernel)

theorem currentSelectionRows_agree :
    Personnel.selectionItemRoutesFor .amended2018 = some Personnel.selectionItemRoutes := by
  change (selectionAt? .amended2018).map (fun selected => selected.rows.filter (!·.isEmpty)) =
    some (Data.selection.rows.filter (!·.isEmpty))
  rw [selectionData_agrees_with_selected_source] <;> rfl

theorem currentRemovalRows_agree :
    (removalAt? .amended2018).map (·.rows) = some Personnel.removalItemRoutes := by
  rw [removalData_agrees_with_selected_source] <;> rfl

end CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel.Certificate
