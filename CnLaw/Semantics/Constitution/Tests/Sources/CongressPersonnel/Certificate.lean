-- @audit-tag stable-data-certificate
import CnLaw.Semantics.Constitution.Tests.Sources.CongressPersonnel.Expected
import CnLaw.Semantics.Constitution.Tests.Sources.CongressPersonnel.SelectionHeader
import CnLaw.Semantics.Constitution.Tests.Sources.CongressPersonnel.SelectionPoints001To003
import CnLaw.Semantics.Constitution.Tests.Sources.CongressPersonnel.SelectionPoints004To006
import CnLaw.Semantics.Constitution.Tests.Sources.CongressPersonnel.SelectionPoints007To009
import CnLaw.Semantics.Constitution.Tests.Sources.CongressPersonnel.SelectionPoints010To012
import CnLaw.Semantics.Constitution.Tests.Sources.CongressPersonnel.SelectionPoints013To015
import CnLaw.Semantics.Constitution.Tests.Sources.CongressPersonnel.SelectionPoints016To016
import CnLaw.Semantics.Constitution.Tests.Sources.CongressPersonnel.RemovalHeader
import CnLaw.Semantics.Constitution.Tests.Sources.CongressPersonnel.RemovalPoints001To003
import CnLaw.Semantics.Constitution.Tests.Sources.CongressPersonnel.RemovalPoints004To006
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Personnel

namespace CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel.Certificate
open CnLaw.Syntax.Static

private theorem selectionPoints (i : Nat) (member : i ∈ List.range Data.selection.addresses.length) :
    (selectionPlanAt? .amended2018).bind (fun p => p.read i) = some (expectedSelection i) := by
  rw [selectionKeysData] at member
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact selectionPoint0
  · exact selectionPoint1
  · exact selectionPoint2
  · exact selectionPoint3
  · exact selectionPoint4
  · exact selectionPoint5
  · exact selectionPoint6
  · exact selectionPoint7
  · exact selectionPoint8
  · exact selectionPoint9
  · exact selectionPoint10
  · exact selectionPoint11
  · exact selectionPoint12
  · exact selectionPoint13
  · exact selectionPoint14
  · exact selectionPoint15

/-- Compose actual point certificates without normalizing any selected
source program or recomputing the whole roster. -/
private theorem selectionRowsExact :
    (selectionPlanAt? .amended2018).bind RosterPlan.rows = some Data.selection.rows := by
  have combined := collect_eq_of_roster_points (selectionPlanAt? .amended2018)
    RosterPlan.keys RosterPlan.read (List.range Data.selection.addresses.length) expectedSelection
    (RosterPlan.keys_of_header (selectionPlanAt? .amended2018) Data.selection.header selectionHeaderExact)
    selectionPoints
  rw [selectionExpectedRows] at combined
  exact combined

private theorem removalPoints (i : Nat) (member : i ∈ List.range Data.removal.addresses.length) :
    (removalRosterAt? .amended2018).bind (fun p => p.read i) = some (expectedRemoval i) := by
  rw [removalKeysData] at member
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact removalPoint0
  · exact removalPoint1
  · exact removalPoint2
  · exact removalPoint3
  · exact removalPoint4
  · exact removalPoint5

private theorem removalRosterHeaderExact :
    (removalRosterAt? .amended2018).map RosterPlan.header = some Data.removal.header.roster :=
  removal_roster_header (removalPlanAt? .amended2018) Data.removal removalHeaderExact

/-- Compose actual point certificates without normalizing any selected
source program or recomputing the whole roster. -/
private theorem removalRowsExact :
    (removalRosterAt? .amended2018).bind RosterPlan.rows = some Data.removal.rows := by
  have combined := collect_eq_of_roster_points (removalRosterAt? .amended2018)
    RosterPlan.keys RosterPlan.read (List.range Data.removal.addresses.length) expectedRemoval
    (RosterPlan.keys_of_header (removalRosterAt? .amended2018) Data.removal.header.roster removalRosterHeaderExact)
    removalPoints
  rw [removalExpectedRows] at combined
  exact combined

/-- The same complete typed conclusions as the old whole-table certificates,
now composed from independently kernel-checked actual source points. -/
theorem selectionData_agrees_with_selected_source :
    selectionAt? .amended2018 = some Data.selection :=
  selection_from_parts (selectionPlanAt? .amended2018) Data.selection selectionHeaderExact selectionRowsExact

theorem removalData_agrees_with_selected_source :
    removalAt? .amended2018 = some Data.removal :=
  removal_from_parts (removalPlanAt? .amended2018) Data.removal removalHeaderExact removalRowsExact

theorem currentSelectionRows_agree :
    Personnel.selectionItemRoutesFor .amended2018 = some Personnel.selectionItemRoutes := by
  change (selectionAt? .amended2018).map (fun selected => selected.rows.filter (!·.isEmpty)) =
    some (Data.selection.rows.filter (!·.isEmpty))
  rw [selectionData_agrees_with_selected_source] <;> rfl

theorem currentRemovalRows_agree :
    (removalAt? .amended2018).map (·.rows) = some Personnel.removalItemRoutes := by
  rw [removalData_agrees_with_selected_source] <;> rfl

end CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel.Certificate
