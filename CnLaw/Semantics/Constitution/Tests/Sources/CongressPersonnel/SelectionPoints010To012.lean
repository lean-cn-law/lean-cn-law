-- @audit-support
import CnLaw.Semantics.Constitution.Tests.Sources.CongressPersonnel.Expected

namespace CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel.Certificate
open CnLaw.Syntax.Static

/-- The actual selected point must return a present exact row, including
explicitly empty non-personnel rows; missing evidence is not an empty row. -/
theorem selectionPoint9 :
    (selectionPlanAt? .amended2018).bind (fun p => p.read 9) = some (expectedSelection 9) := by
  decide +kernel

/-- The actual selected point must return a present exact row, including
explicitly empty non-personnel rows; missing evidence is not an empty row. -/
theorem selectionPoint10 :
    (selectionPlanAt? .amended2018).bind (fun p => p.read 10) = some (expectedSelection 10) := by
  decide +kernel

/-- The actual selected point must return a present exact row, including
explicitly empty non-personnel rows; missing evidence is not an empty row. -/
theorem selectionPoint11 :
    (selectionPlanAt? .amended2018).bind (fun p => p.read 11) = some (expectedSelection 11) := by
  decide +kernel

end CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel.Certificate
