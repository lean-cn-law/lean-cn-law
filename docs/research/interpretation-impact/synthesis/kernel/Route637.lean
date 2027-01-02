import Init

/- A common five-way decision for the two historical elaborations.
   No import of either historic implementation. -/
namespace Joint637.Route
inductive Out where
  | more | out | only | needs | eligible
  deriving DecidableEq, Repr

def classify (a b c d e f : Option Bool) : Out :=
  if a = some false ∨ b = some false ∨ c = some true then .out
  else if a = some true ∧ b = some true ∧ c = some false then
    if d = some false ∨ e = some false then .only
    else if d = some true ∧ e = some true then
      if f = some true then .eligible else .needs
    else .more
  else .more

end Joint637.Route
