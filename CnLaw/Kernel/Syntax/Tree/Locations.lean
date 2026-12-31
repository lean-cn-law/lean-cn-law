import CnLaw.Kernel.Syntax.Tree.Static

/-! Exact source locations within one verified sentence. Postorder row ids
are private to the selection; printing a requested node does not materialize
other sentences or the full history. -/
namespace CnLaw.Syntax.Static
open CnLaw.LawSource

variable {E V : Type} {db : Archive E Label V} {key : ProvisionId} {s : Selected db key}

/-- A location index cannot be applied to another selection. -/
structure Locations (selected : Selected db key) where
  private mk ::
  sentence : ArticlePosition
  private byAddress : Std.TreeMap String Nat

def Selected.locations (selected : Selected db key) : Except Failure (Locations selected) := do
  let site := selected.record.site
  -- The printed paragraph label is already independently verified in
  -- Site.address; a structural child number is not necessarily that label.
  let (label,ordinal) ← match site.address,site.position.path with
    | .paragraph label, [_] => pure (label,1)
    | .paragraph label, [_,n] => pure (label,n)
    | .sentence label n [], [_,ordinal] =>
      if n == ordinal then pure (label,n) else throw .wrongSource
    | _,_ => throw .wrongSource
  let root := ArticlePosition.sentence label ordinal []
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

/-- A printed item address belongs to the same selected paragraph and
has a genuine positive numbered path. This is independent of its meaning. -/
private def Cursor.checkNumberedAddress (list : Cursor s) (address : ArticlePosition) :
    Except Failure Unit := do
  let .sentence paragraph _ path := address | throw .wrongSource
  if path.isEmpty || path.any (· == 0) then throw .wrongSource
  if let .paragraph declared := s.record.site.address then
    if declared != paragraph then throw .wrongSource
  return ()

/-- Single numbered member lookup retains its original exact address behavior. -/
def Cursor.numberedItem (list : Cursor s) (address : ArticlePosition) :
    Except Failure (Cursor s) := do
  list.checkNumberedAddress address
  let some items := list.children | throw .invalidTree
  match items.filter (·.node.row.grammar.address == some address) with
  | [] => throw .missingField
  | [item] => return item
  | _ => throw .conflict

/-- An ordered numbered enumeration of actual selected source members.
This carries addresses and geometry only, not a closed-world or legal effect.
A repeated or missing numbered address cannot establish enumeration membership. -/
def Cursor.numberedMembers (list : Cursor s) : Except Failure (List (ArticlePosition × Cursor s)) := do
  let index ← s.locations
  let some children := list.children | throw .invalidTree
  let mut result := []
  for child in children do
    if let some address := child.node.row.grammar.address then
      list.checkNumberedAddress address
      let some exact := index.cursor? address | throw .wrongSource
      unless exact.id == child.id do throw .wrongSource
      result := (address,child) :: result
    else
      unless child.node.row.grammar.category == .lex .PUNCT || child.node.row.grammar.category == .lex .CCONJ do
        throw .missingField
  unless (result.map (·.1)).Nodup do throw .conflict
  return result.reverse

end CnLaw.Syntax.Static
