-- @audit-tag stable-data-certificate
import CnLaw.Semantics.Constitution.Tests.Sources.CongressPersonnel.SelectionSuffix
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Personnel

namespace CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel.Certificate
open CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionCongressPersonnel

-- The two finite checks are composed over the complete actual roster.
-- No per-item law-specific proof or duplicate model is introduced.
private theorem selectionPoints (i : Nat) (member : i ∈ List.range expectedSelected.addresses.length) :
    (selectionPlanAt? .amended2018).bind (fun p => p.read i) = some (expectedSelection i) := by
  have grouped : i ∈ selectionPrefixKeys ++ selectionSuffixKeys := by
    rw [selectionKeys_complete]
    exact member
  rcases List.mem_append.mp grouped with left | right
  · exact selectionPrefixPoints.2 i left
  · exact selectionSuffixPoints.2 i right

private theorem selectionRowsExact :
    (selectionPlanAt? .amended2018).bind RosterPlan.rows = some expectedSelected.rows := by
  have complete := collect_eq_of_roster_points (selectionPlanAt? .amended2018)
    RosterPlan.keys RosterPlan.read (List.range expectedSelected.addresses.length) expectedSelection
    (RosterPlan.keys_of_header (selectionPlanAt? .amended2018) expectedSelected.header
      selectionPrefixPoints.1) selectionPoints
  rw [selectionExpectedRows] at complete
  exact complete

/-- Same full typed statement and complete authentic source as the original. -/
theorem selectionData_agrees_with_selected_source :
    selectionAt? .amended2018 = some expectedSelected :=
  selection_from_parts (selectionPlanAt? .amended2018) expectedSelected
    selectionPrefixPoints.1 selectionRowsExact

-- The six removal points remain one independent certificate. The same
-- generic finite proof applies to the governing actor, action and modality
-- in the removal header and to the complete removal roster.
private theorem removalChecked :
    checkPointPlan (removalPlanAt? .amended2018) RemovalPlan.header
      (fun plan => plan.roster.read) (List.range expectedRemoved.addresses.length)
      expectedRemoved.header expectedRemoval = true := by decide +kernel

private theorem removalPoints :
    (removalPlanAt? .amended2018).map RemovalPlan.header = some expectedRemoved.header ∧
      ∀ i ∈ List.range expectedRemoved.addresses.length,
        (removalPlanAt? .amended2018).bind (fun plan => plan.roster.read i) =
          some (expectedRemoval i) :=
  checkPointPlan_sound (removalPlanAt? .amended2018) RemovalPlan.header
    (fun plan => plan.roster.read) (List.range expectedRemoved.addresses.length)
    expectedRemoved.header expectedRemoval removalChecked

-- Transport map/bind over an arbitrary plan. Do not unfold the concrete
-- registered source simply to identify the same point projection.
private theorem removalPointTransport (p : Option RemovalPlan) (i : Nat)
    (row : List (CnLaw.Semantics.Constitution.Personnel.Power))
    (checked : p.bind (fun plan => plan.roster.read i) = some row) :
    ((p.map RemovalPlan.roster).bind (fun plan => plan.read i)) = some row := by
  cases p <;> exact checked

private theorem removalRowsExact :
    (removalRosterAt? .amended2018).bind RosterPlan.rows = some expectedRemoved.rows := by
  have header := removal_roster_header (removalPlanAt? .amended2018) expectedRemoved removalPoints.1
  have points : ∀ i ∈ List.range expectedRemoved.addresses.length,
      (removalRosterAt? .amended2018).bind (fun plan => plan.read i) =
        some (expectedRemoval i) := by
    intro i member
    exact removalPointTransport (removalPlanAt? .amended2018) i
      (expectedRemoval i) (removalPoints.2 i member)
  have complete := collect_eq_of_roster_points (removalRosterAt? .amended2018)
    RosterPlan.keys RosterPlan.read (List.range expectedRemoved.addresses.length) expectedRemoval
    (RosterPlan.keys_of_header (removalRosterAt? .amended2018) expectedRemoved.header.roster header)
    points
  rw [removalExpectedRows] at complete
  exact complete

theorem removalData_agrees_with_selected_source :
    removalAt? .amended2018 = some expectedRemoved :=
  removal_from_parts (removalPlanAt? .amended2018) expectedRemoved
    removalPoints.1 removalRowsExact

theorem currentSelectionRows_agree :
    Personnel.selectionItemRoutesFor .amended2018 = some (expectedSelected.rows.filter (!·.isEmpty)) := by
  change (selectionAt? .amended2018).map (fun selected => selected.rows.filter (!·.isEmpty)) =
    some (expectedSelected.rows.filter (!·.isEmpty))
  rw [selectionData_agrees_with_selected_source] <;> rfl

theorem currentRemovalRows_agree :
    (removalAt? .amended2018).map (·.rows) = some expectedRemoved.rows := by
  rw [removalData_agrees_with_selected_source] <;> rfl

-- Re-express the old arbitrary lookup through the actual optional query.
-- Closed computation here is only over the finite independent rows
-- after the selected-source rewrite.
theorem selectedOfficeFind (office : Personnel.Office) :
    Personnel.selectionForOffice office =
      independentSelectionRows.flatten.find? (·.office == office) := by
  unfold Personnel.selectionForOffice
  rw [currentSelectionRows_agree]
  cases office <;> decide

theorem removalAction_agrees :
    (removalAt? .amended2018).map (·.action) = some Personnel.Action.remove := by
  rw [removalData_agrees_with_selected_source] <;> rfl

/-- The retired total query's coverage and actor guarantees remain genuine
theorems for every office on the verified 2018 source. No default is used. -/
theorem selectionOfficeActor (office : Personnel.Office) :
    (Personnel.selectionForOffice office).map (·.actor) = some CnLaw.Semantics.OrganizationAuthority.npcOrgId := by
  unfold Personnel.selectionForOffice
  rw [currentSelectionRows_agree]
  cases office <;> decide

theorem removalOfficePresent (office : Personnel.Office) :
    (Personnel.removalForOffice office).isSome = true := by
  unfold Personnel.removalForOffice
  rw [removalData_agrees_with_selected_source]
  cases office <;> decide

end CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel.Certificate

namespace CnLaw.Semantics.Constitution.Personnel
open CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionCongressPersonnel

/-- The independent row theorem keeps its name after the old total
representation is retired; the answer is now an honest Option. -/
theorem selectionOfEntry (office : Office) (route : Power)
    (found : independentSelectionRows.flatten.find? (·.office == office) = some route) :
    selectionForOffice office = some route := by
  rw [Compatibility.CongressPersonnel.Certificate.selectedOfficeFind office,found]

end CnLaw.Semantics.Constitution.Personnel
