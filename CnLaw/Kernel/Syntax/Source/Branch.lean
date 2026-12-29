import Lean.Data.Name
import CnLaw.Kernel.Source.LawSource
import CnLaw.Kernel.Syntax.Source.Lineage

/-! Local marks refer to stable occurrences. Matching a split or a merger
establishes provenance without transferring an interpretation. -/
namespace CnLaw.Syntax

structure SubtreeTransition where
  priorSource : CnLaw.LawSource.SourceText
  nextSource : CnLaw.LawSource.SourceText
  priorSpan : Nat × Nat
  nextSpan : Nat × Nat
  sameWording : Bool
  sameShape : Bool
  pathChanged : Bool
  contextChanged : Bool

/-- Local endpoints share an event name, never a Lean import of the peer article. -/
inductive BranchChange where
  | retained | revised | split | merged | inserted | removed
  deriving DecidableEq

structure BranchMark where
  group : Lean.Name
  change : BranchChange
  path : List Nat
  deriving DecidableEq

/-- Match a single named event across the two selected archives. Reject
ambiguous group kinds and endpoints that do not fit the requested event. -/
def Lineage.fromMarks? {α : Type} (left right : List (Lean.Name × BranchChange × α))
    (added : List (Lineage α) := []) : Option (List (Lineage α)) := do
  let mut changes := added
  for group in ((left ++ right).map Prod.fst).eraseDups do
    guard (!group.isAnonymous)
    let endpoints := fun (rows : List (Lean.Name × BranchChange × α)) =>
      rows.filterMap fun (g, k, n) => if g == group then some (k,n) else none
    let a := endpoints left
    let b := endpoints right
    let [kind] := ((a ++ b).map Prod.fst).eraseDups | none
    let event : Lineage α ← match kind, a.map Prod.snd, b.map Prod.snd with
      | .retained, [x], [y] => pure (.retained x y)
      | .revised, [x], [y] => pure (.revised x y)
      | .inserted, [], [y] => pure (.inserted y)
      | .removed, [x], [] => pure (.removed x)
      | .split, [x], y :: z :: rest => pure (.split x y z rest)
      | .merged, x :: y :: rest, [z] => pure (.merged x y z rest)
      | _, _, _ => none
    changes := event :: changes
  return changes.reverse

end CnLaw.Syntax
