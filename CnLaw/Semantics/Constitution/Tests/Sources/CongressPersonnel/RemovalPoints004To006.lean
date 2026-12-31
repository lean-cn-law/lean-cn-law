-- @audit-support
import CnLaw.Semantics.Constitution.Tests.Sources.CongressPersonnel.Expected

namespace CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel.Certificate
open CnLaw.Syntax.Static

/-- The actual selected point must return a present exact row, including
explicitly empty non-personnel rows; missing evidence is not an empty row. -/
theorem removalPoint3 :
    (removalRosterAt? .amended2018).bind (fun p => p.read 3) = some (expectedRemoval 3) := by
  decide +kernel

/-- The actual selected point must return a present exact row, including
explicitly empty non-personnel rows; missing evidence is not an empty row. -/
theorem removalPoint4 :
    (removalRosterAt? .amended2018).bind (fun p => p.read 4) = some (expectedRemoval 4) := by
  decide +kernel

/-- The actual selected point must return a present exact row, including
explicitly empty non-personnel rows; missing evidence is not an empty row. -/
theorem removalPoint5 :
    (removalRosterAt? .amended2018).bind (fun p => p.read 5) = some (expectedRemoval 5) := by
  decide +kernel

end CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel.Certificate
