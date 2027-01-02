-- @audit-support
import CnLaw.Semantics.Constitution.Tests.Sources.CongressPersonnel.Expected

namespace CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel.Certificate
open CnLaw.Syntax.Static

/-- The same actual plan and header, evaluated for the remaining finite
points in a separate ordinary compilation unit. No extra legal data. -/
private theorem selectionSuffixChecked :
    checkPointPlan (selectionPlanAt? .amended2018) RosterPlan.header RosterPlan.read
      selectionSuffixKeys expectedSelected.header expectedSelection = true := by decide +kernel

theorem selectionSuffixPoints :
    (selectionPlanAt? .amended2018).map RosterPlan.header = some expectedSelected.header ∧
      ∀ i ∈ selectionSuffixKeys,
        (selectionPlanAt? .amended2018).bind (fun p => p.read i) = some (expectedSelection i) :=
  checkPointPlan_sound (selectionPlanAt? .amended2018) RosterPlan.header RosterPlan.read
    selectionSuffixKeys expectedSelected.header expectedSelection selectionSuffixChecked

end CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel.Certificate
