-- @audit-support
import CnLaw.Semantics.Constitution.Tests.Sources.CongressPersonnel.Expected

namespace CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel.Certificate
open CnLaw.Syntax.Static

/-- The actual selected point must return a present exact row, including
explicitly empty non-personnel rows; missing evidence is not an empty row. -/
theorem selectionPoint0 :
    (selectionPlanAt? .amended2018).bind (fun p => p.read 0) = some (expectedSelection 0) := by
  decide +kernel

/-- The actual selected point must return a present exact row, including
explicitly empty non-personnel rows; missing evidence is not an empty row. -/
theorem selectionPoint1 :
    (selectionPlanAt? .amended2018).bind (fun p => p.read 1) = some (expectedSelection 1) := by
  decide +kernel

/-- The actual selected point must return a present exact row, including
explicitly empty non-personnel rows; missing evidence is not an empty row. -/
theorem selectionPoint2 :
    (selectionPlanAt? .amended2018).bind (fun p => p.read 2) = some (expectedSelection 2) := by
  decide +kernel

end CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel.Certificate
