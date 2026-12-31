-- @audit-support
import CnLaw.Semantics.Constitution.Tests.Sources.CongressPersonnel.Expected

namespace CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel.Certificate
open CnLaw.Syntax.Static

/-- The actual selected point must return a present exact row, including
explicitly empty non-personnel rows; missing evidence is not an empty row. -/
theorem selectionPoint15 :
    (selectionPlanAt? .amended2018).bind (fun p => p.read 15) = some (expectedSelection 15) := by
  decide +kernel

end CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel.Certificate
