import CnLaw.Kernel.Syntax.Tree.Static

/-! Exact source locations within one verified sentence. Postorder row ids
are private to the selection; printing a requested node does not materialize
other sentences or the full history. -/
namespace CnLaw.Syntax.Static
open CnLaw.LawSource

variable {E V : Type} {db : Archive E Label V} {key : ProvisionId} {s : Selected db key}

/-- Postorder makes the selected subtree contiguous. Visit its tokens only,
without allocating a character list for the entire sentence per field. -/
def Cursor.spelling (c : Cursor s) : String := Id.run do
  if let .token word := c.node.row.shape then return word
  let mut pieces := []
  for i in [c.node.start:c.id] do
    let some node := s.record.tree.index.nodes[i]? | return ""
    if let .token word := node.row.shape then pieces := word :: pieces
  return String.join pieces.reverse

/-- A location index cannot be applied to another selection. -/
structure Locations (selected : Selected db key) where
  private mk ::
  sentence : ArticlePosition
  private byAddress : Std.TreeMap String Nat

def Selected.locations (selected : Selected db key) : Except Failure (Locations selected) := do
  let site := selected.record.site
  let (label, ordinal) ← match site.position.path with
    | [p, n] => pure (toString p, n)
    | [p] => pure (toString p, 1)
    | _ => throw .wrongSource
  let root := ArticlePosition.sentence label ordinal []
  unless site.address == root || site.address == .paragraph label do throw .wrongSource
  let nodes := selected.record.tree.index.nodes
  if nodes.isEmpty then throw .invalidTree
  let mut table : Std.TreeMap String Nat := {}
  table := table.insert root.key (nodes.size - 1)
  -- Reverse postorder visits each address before its descendants. Its
  -- interval ends exactly when the cursor crosses the subtree start.
  let mut parents : List (Nat × List Nat) := []
  for j in [:nodes.size] do
    let i := nodes.size - 1 - j
    let some node := nodes[i]? | throw .invalidTree
    let some addr := node.row.grammar.address | continue
    parents := parents.dropWhile (fun entry => i < entry.1)
    let .sentence p n path := addr | throw .wrongSource
    unless p == label && n == ordinal && !path.isEmpty && !path.contains 0 do throw .wrongSource
    unless path.dropLast == (parents.head?.map Prod.snd).getD [] do throw .wrongSource
    parents := (node.start, path) :: parents
    if table.contains addr.key then throw .conflict
    table := table.insert addr.key i
  return ⟨root,table⟩

def Locations.cursor? (index : Locations s) (address : ArticlePosition) : Option (Cursor s) := do
  let i ← index.byAddress.get? address.key
  let c ← Cursor.at? s i
  guard (address == index.sentence || c.node.row.grammar.address == some address)
  return c

def Locations.source? (index : Locations s) (address : ArticlePosition) : Option SourceText := do
  let cursor ← index.cursor? address
  return SourceText.inEdition s.ref s.record.site.position.article address.key cursor.spelling

end CnLaw.Syntax.Static
