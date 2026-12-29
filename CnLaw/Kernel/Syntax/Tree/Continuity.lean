import CnLaw.Kernel.Syntax.Source.Branch
import CnLaw.Kernel.Syntax.Tree.Locations

/-! Whole-source coverage by disjoint fragments. A recorded split or merger
establishes provenance only. It never copies an interpretation. -/
namespace CnLaw.Syntax.Static
open CnLaw.LawSource

/-- The stable key survives renumbering. Paths use zero-based child ordinals. -/
structure Fragment where
  key : ProvisionId
  path : List Nat := []
  deriving DecidableEq

variable {E V : Type} {db : Archive E Label V} {key : ProvisionId}

def Selected.fragment (s : Selected db key) (path : List Nat) : Option (Cursor s) := do
  let mut current ← Cursor.at? s (s.record.tree.index.nodes.size - 1)
  for i in path do
    let id ← current.node.children[i]?
    current ← Cursor.at? s id
  return current

private structure Segment (V : Type) where
  nodes : Array (Occurrence Label V)
  start : Nat
  stop : Nat

/-- Compare retained syntax in place. Splits and revisions need no copies
of a tree and do not equate their interpretations. -/
private def Segment.sameSyntax (a b : Segment V) : Bool := Id.run do
  if a.stop - a.start != b.stop - b.start then return false
  for i in [:a.stop - a.start] do
    let some x := a.nodes[a.start + i]? | return false
    let some y := b.nodes[b.start + i]? | return false
    let g := x.row.grammar
    let h := y.row.grammar
    unless decide (x.row.shape = y.row.shape ∧ g.category = h.category ∧
        g.dependency = h.dependency ∧ g.adjunction = h.adjunction ∧
        g.distribution = h.distribution ∧ g.slot = h.slot) do return false
  return true

private def segment {s : Selected db key} (c : Cursor s) : Segment V :=
  ⟨s.record.tree.index.nodes,c.node.start,c.id + 1⟩

/-- A direct comparison requires two certified selections of the same
provision. Explicit split and merge events use separate endpoint keys. -/
def Selected.compareFragment (before after : Selected db key) (fromPath toPath : List Nat) :
    Option SubtreeTransition := do
  guard (before.ref.instrument == after.ref.instrument && before.ref.key != after.ref.key)
  let a ← before.fragment fromPath
  let b ← after.fragment toPath
  let x := segment a
  let y := segment b
  -- Removing a contiguous postorder interval leaves all siblings and
  -- ancestors, including each parent's arity and incoming dependency.
  let sameContext := fromPath == toPath &&
    Segment.sameSyntax {x with start := 0, stop := x.start} {y with start := 0, stop := y.start} &&
    Segment.sameSyntax {x with start := x.stop, stop := x.nodes.size}
      {y with start := y.stop, stop := y.nodes.size}
  return ⟨before.record.site.source,after.record.site.source,(a.node.first,a.node.stop),
    (b.node.first,b.node.stop),a.spelling == b.spelling,x.sameSyntax y,fromPath != toPath,!sameContext⟩

/-- A verified empty side allows a whole insertion or removal. An absent
archive, duplicate key, unaccounted sentence or uncovered character fails. -/
private def coverage (archive : Archive E Label V) (edition : E) (sites : Option (List Site))
    (points : List Fragment) : Option (List (Fragment × Segment V)) := do
  let rows ← sites
  guard ((rows.map (·.identity)).Nodup && (rows.map (·.position)).Nodup)
  let mut result : List (Fragment × Segment V) := []
  for site in rows do
    let s ← (archive.atEdition site.identity edition).toOption
    guard (decide (s.record.site = site))
    let addresses := points.filter (·.key == site.identity)
    guard (!addresses.isEmpty)
    let parts ← addresses.mapM fun point => do
      return (point,← s.fragment point.path)
    let mut offset := 0
    for (point,c) in parts.mergeSort (fun a b => a.2.node.first ≤ b.2.node.first) do
      guard (c.node.first == offset && offset < c.node.stop)
      offset := c.node.stop
      result := (point,segment c) :: result
    guard (offset == site.source.quotation.length)
  guard (result.length == points.length)
  return result

def Archive.checkFragments (archive : Archive E Label V) (prior next : E)
    (before after : Option (List Site)) (events : List (Lineage Fragment)) : Bool := Id.run do
  let some a := archive.reference prior | return false
  let some b := archive.reference next | return false
  if events.isEmpty || a.instrument.isEmpty || a.instrument != b.instrument ||
      a.key.isEmpty || b.key.isEmpty || a.key == b.key then return false
  let some left := coverage archive prior before (events.flatMap (·.ends.1)) | return false
  let some right := coverage archive next after (events.flatMap (·.ends.2)) | return false
  for event in events do
    if let .retained x y := event then
      let some old := left.lookup x | return false
      let some current := right.lookup y | return false
      unless old.sameSyntax current do return false
  return true

/-- Branch marks are local identities and child ordinals; the selected
archive supplies the instrument and actual printed address on each side. -/
def Archive.markedFragments (archive : Archive E Label V) (prior next : E)
    (before after : Option (List Site))
    (oldMarks newMarks : List (ProvisionId × Edition.Reference × BranchMark)) :
    Option (List (Lineage Fragment)) := do
  let collect := fun (marks : List (ProvisionId × Edition.Reference × BranchMark))
      (peer : Edition.Reference) => marks.filterMap fun (key, ref, mark) =>
    if ref == peer then some (mark.group,mark.change,Fragment.mk key mark.path) else none
  let changes ← Lineage.fromMarks? (collect oldMarks (← archive.reference next))
    (collect newMarks (← archive.reference prior))
  guard (archive.checkFragments prior next before after changes)
  return changes

end CnLaw.Syntax.Static
