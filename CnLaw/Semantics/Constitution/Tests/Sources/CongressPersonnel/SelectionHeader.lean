-- @audit-support
import CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel.Source
import CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel.Data

namespace CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel.Certificate
open CnLaw.Syntax.Static

/-- Source, complete printed roster, and (for removals) the actual governing
actor/action/modality are checked together before any row composition. -/
theorem selectionHeaderExact :
    (selectionPlanAt? .amended2018).map RosterPlan.header = some Data.selection.header := by
  decide +kernel

end CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel.Certificate
