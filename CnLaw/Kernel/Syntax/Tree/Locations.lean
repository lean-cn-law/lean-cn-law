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

/-- A whole independently pinned paragraph has one root sentence. Its
addressed descendants may align to the canonical structural path of an
independent source. An ordinal of a sentence in a multi-sentence
paragraph is not an item number, so no such conversion is inferred. -/
def structuralChildPath (parent child : ArticlePosition) : Option String := do
  let .paragraph label := parent | none
  let .sentence actual 1 nodes := child | none
  let p ← label.toNat?
  guard (label == actual && p > 0 && label == toString p &&
    !nodes.isEmpty && nodes.all (· > 0))
  return String.intercalate "." (label :: nodes.map toString)

/-- A printed item address belongs to the same selected paragraph and
has a genuine positive numbered path. This is independent of its meaning. -/
private def Cursor.checkNumberedAddress (list : Cursor s) (address : ArticlePosition) :
    Except Failure Unit := do
  let .sentence paragraph _ path := address | throw .wrongSource
  if path.isEmpty || path.any (· == 0) then throw .wrongSource
  if let .paragraph declared := s.record.site.address then
    if declared != paragraph then throw .wrongSource
  return ()

-- The position of an actual member is optional. If present it must
-- identify that member in the independently checked selected source index.
private def Cursor.checkMemberLocations (list : Cursor s) (group : Group s) : Except Failure Unit := do
  let addressed := group.members.filterMap fun member =>
    member.node.row.grammar.address.map fun address => (address,member)
  if addressed.isEmpty then return ()
  let index ← s.locations
  unless (addressed.map (·.1)).Nodup do throw .conflict
  for (address,member) in addressed do
    list.checkNumberedAddress address
    let some exact := index.cursor? address | throw .wrongSource
    unless exact.id == member.id do throw .wrongSource

/-- One structural roster. Native coordination supplies members and shared
modifiers; a complete explicitly positioned list is a separate textual
layout of the same Group. Partial positions alone are not a grouping rule.
Neither form makes the roster exhaustive or establishes a legal effect. -/
def Cursor.enumerationGroup (list : Cursor s) : Except Failure (Group s) := do
  let some children := list.children | throw .invalidTree
  let delimiter := fun (c : Cursor s) =>
    c.node.children.isEmpty &&
      [(.lex .PUNCT),(.lex .CCONJ)].contains c.node.row.grammar.category
  let constituents := children.filter (!delimiter ·)
  let positioned := children.filter (·.node.row.grammar.address.isSome)
  let group ←
    if !positioned.isEmpty && constituents.all (·.node.row.grammar.address.isSome) &&
        positioned.all (!delimiter ·) then
      pure ({ members := constituents, modifiers := [] } : Group s)
    else if let some coordinated := list.projectedGroup then do
      unless positioned.all (fun c => coordinated.members.any (·.id == c.id)) do throw .wrongSource
      pure coordinated
    else if positioned.isEmpty && constituents.isEmpty then
      pure ({ members := [], modifiers := [] } : Group s)
    else throw .missingField
  list.checkMemberLocations group
  return group

/-- Exact positional selection is a projection of the ordinary roster,
not a second member parser or a legal judgment. A nested member cannot
borrow a direct list's printed address. -/
def Cursor.numberedMemberGroup (list : Cursor s) (address : ArticlePosition) :
    Except Failure (Group s × Cursor s) := do
  list.checkNumberedAddress address
  let group ← list.enumerationGroup
  match group.members.filter (fun member => member.node.row.grammar.address == some address &&
      member.parent?.any (·.id == list.id)) with
  | [] => throw .missingField
  | [item] => return (group,item)
  | _ => throw .conflict

def Cursor.numberedItem (list : Cursor s) (address : ArticlePosition) :
    Except Failure (Cursor s) :=
  (list.numberedMemberGroup address).map Prod.snd

/-- Compatibility projection of a completely positioned direct roster.
An ordinary unnumbered member is valid geometry but not a printed item. -/
def Cursor.numberedMembers (list : Cursor s) : Except Failure (List (ArticlePosition × Cursor s)) := do
  let group ← list.enumerationGroup
  unless group.modifiers.isEmpty do throw .missingField
  group.members.mapM fun member => do
    let some address := member.node.row.grammar.address | throw .missingField
    unless member.parent?.any (·.id == list.id) do throw .wrongSource
    return (address,member)

/-- Link a checked source occurrence to an independent structural position.
The caller still needs the independent child text and comparison evidence;
this function alone does not certify a legal model. -/
def Selected.structuralChildSource (selected : Selected db key) (address : ArticlePosition) :
    Except Failure (Cursor selected × SourceText) := do
  let site := selected.record.site
  let p ← match site.position.path with
    | [p] | [p,1] => pure p
    | _ => throw .wrongSource
  let some path := structuralChildPath site.address address | throw .wrongSource
  unless site.address == .paragraph (toString p) do throw .wrongSource
  let index ← selected.locations
  let some member := index.cursor? address | throw .missingField
  let some list := member.parent? | throw .wrongSource
  let (_,exact) ← list.numberedMemberGroup address
  unless exact.id == member.id do throw .wrongSource
  return (member,SourceText.inEdition selected.ref site.position.article path member.spelling)

end CnLaw.Syntax.Static
