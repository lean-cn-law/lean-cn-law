import CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel.Source

/-! Deprecated personnel query entry retained for external vocabulary and
callers. Every query uses the same selected source; missing or ambiguous
office evidence remains unavailable. -/
namespace CnLaw.Semantics.Constitution.Personnel

open CnLaw
open Compatibility.CongressPersonnel

/-- The selected nonempty nomination and election groups in printed order. -/
def selectionItemRoutesFor (e : Edition) : Option (List (List Power)) :=
  (selectionAt? e).map (fun selected => selected.rows.filter (!·.isEmpty))

private def uniqueOfficeRoute (rows : List (List Power)) (office : Office) : Option Power := do
  let [route] := rows.flatten.filter (·.office == office) | none
  return route

/-- Legacy current-edition view, with honest unknown/ambiguous evidence. -/
@[deprecated selectionPlanAt? (since := "2026-12-31")]
def selectionForOffice (office : Office) : Option Power := do
  let rows ← selectionItemRoutesFor .amended2018
  uniqueOfficeRoute rows office

@[deprecated selectionForOffice (since := "2026-12-20")]
abbrev selection : Office → Option Power := selectionForOffice

@[deprecated removalRosterAt? (since := "2026-12-31")]
def removalForOffice (office : Office) : Option Power := do
  let selected ← removalAt? .amended2018
  uniqueOfficeRoute selected.rows office

@[deprecated removalForOffice (since := "2026-12-20")]
abbrev removal : Office → Option Power := removalForOffice

/-- No nomination condition is invented where the actual selected route
does not specify one. The assessment is for the specific nomination. -/
def Power.nominationEvidence (power : Power) (assessment : Nominator → Organization.FactStatus) : Organization.FactStatus :=
  power.nomination.elim Organization.FactStatus.established assessment

end CnLaw.Semantics.Constitution.Personnel
