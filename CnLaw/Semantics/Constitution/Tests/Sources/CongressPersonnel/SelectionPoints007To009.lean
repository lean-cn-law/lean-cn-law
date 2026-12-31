-- @audit-support
import CnLaw.Semantics.Constitution.Tests.Sources.CongressPersonnel.Expected

namespace CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel.Certificate
open CnLaw.Syntax.Static

/-- The actual selected point must return a present exact row, including
explicitly empty non-personnel rows; missing evidence is not an empty row. -/
theorem selectionPoint6 :
    (selectionPlanAt? .amended2018).bind (fun p => p.read 6) = some (expectedSelection 6) := by
  decide +kernel

/-- The actual selected point must return a present exact row, including
explicitly empty non-personnel rows; missing evidence is not an empty row. -/
theorem selectionPoint7 :
    (selectionPlanAt? .amended2018).bind (fun p => p.read 7) = some (expectedSelection 7) := by
  decide +kernel

/-- The actual selected point must return a present exact row, including
explicitly empty non-personnel rows; missing evidence is not an empty row. -/
theorem selectionPoint8 :
    (selectionPlanAt? .amended2018).bind (fun p => p.read 8) = some (expectedSelection 8) := by
  decide +kernel

end CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel.Certificate
