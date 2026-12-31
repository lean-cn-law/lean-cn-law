-- @audit-support
import CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel.Source
import CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel.Data

namespace CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel.Certificate
open CnLaw.Syntax.Static

/-- Independent proof input from the actual emitted artifact, not a new
semantic reader. The complete source shape is checked separately. -/
def expectedSelection (i : Nat) : List (CnLaw.Semantics.Constitution.Personnel.Power) :=
  Data.selection.rows[i]?.getD []

theorem selectionShape : Data.selection.addresses.length = Data.selection.rows.length := by decide

theorem selectionKeysData : List.range Data.selection.addresses.length = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide

theorem selectionExpectedRows :
    (List.range Data.selection.addresses.length).map expectedSelection = Data.selection.rows := by decide

/-- Independent proof input from the actual emitted artifact, not a new
semantic reader. The complete source shape is checked separately. -/
def expectedRemoval (i : Nat) : List (CnLaw.Semantics.Constitution.Personnel.Power) :=
  Data.removal.rows[i]?.getD []

theorem removalShape : Data.removal.addresses.length = Data.removal.rows.length := by decide

theorem removalKeysData : List.range Data.removal.addresses.length = [0, 1, 2, 3, 4, 5] := by decide

theorem removalExpectedRows :
    (List.range Data.removal.addresses.length).map expectedRemoval = Data.removal.rows := by decide

end CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel.Certificate
