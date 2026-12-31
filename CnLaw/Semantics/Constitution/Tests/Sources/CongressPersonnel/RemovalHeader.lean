-- @audit-support
import CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel.Source
import CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel.Data

namespace CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel.Certificate
open CnLaw.Syntax.Static

/-- Source, complete printed roster, and (for removals) the actual governing
actor/action/modality are checked together before any row composition. -/
theorem removalHeaderExact :
    (removalPlanAt? .amended2018).map RemovalPlan.header = some Data.removal.header := by
  decide +kernel

end CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel.Certificate
