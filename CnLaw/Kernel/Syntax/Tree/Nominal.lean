import CnLaw.Kernel.Syntax.Tree.Adposition
import CnLaw.Kernel.Syntax.Tree.Powers
import CnLaw.Kernel.Syntax.Tree.Attachments

namespace CnLaw.Syntax.Static
open CnLaw.Objects CnLaw.Organization
variable {E : Type} [DecidableEq E] {db : Registry E} {key : ProvisionId} {s : Selected db key}

omit [DecidableEq E] in
/-- The projection is shared with the syntax inspector. Only a direct
adposition and its own immediate complement can supply a participant. -/
def Cursor.adposition (phrase : Cursor s) (role : UD.DepRel) :
    Option (Cursor s × Cursor s) := do
  let children ← phrase.children
  let positions ← AdpositionalProjection.fromCategories? (fun c => some c.node.row.grammar.category)
    (·.node.row.grammar.dependency) phrase children role
  let head ← children[positions.headIndex]?
  let complement ← children[positions.complementIndex]?
  guard (head.node.children.isEmpty && !head.node.row.grammar.adjunction &&
    !complement.node.row.grammar.adjunction)
  return (head,complement)

/-- Follow an explicit term in this edition, or read the direct typed value.
A category cannot masquerade as an individual or an organization. -/
def Cursor.objectId (c : Cursor s) : Except Failure ObjectId := do
  let terms := c.node.row.grammar.references.filterMap fun link =>
    match link with | .exported term => some term | _ => none
  let value ← match terms with
    | [] => c.bound
    | [term] =>
      unless c.node.row.value.isNone do throw .conflict
      let source ← c.resolve term
      source.origin.bound
    | _ => throw .conflict
  match value.identity, value.referent with
  | some id, none | none, some (.object id) => return id
  | some id, some (.object other) =>
    if id == other then return id
    throw .conflict
  | _, _ => throw .missingEvidence

omit [DecidableEq E] in
private def Cursor.nominalSpine {α : Type} (c : Cursor s) (initial : α)
    (step : α → List (Cursor s) → α) (single : Bool := false) :
    Except Failure (Cursor s × α) := do
  let mut node := c
  let mut acc := initial
  for _ in [:c.id - c.node.start + 1] do
    if node.node.children.isEmpty then return (node,acc)
    let some children := node.children | throw .invalidTree
    if single && children.any (·.node.row.grammar.dependency == some .conj) then
      throw .conflict
    -- A nominal modifier can contain its own clause, but a direct core
    -- argument of this nominal projection is not a nominal qualification.
    if single && [.lex .NOUN,.lex .PROPN,.lex .PRON,.lex .NUM].contains
        node.node.row.grammar.category && children.any (fun c =>
          c.node.row.grammar.dependency.any (fun r => [UD.DepRel.obj,.iobj,.nsubj,.csubj].contains r))
      then throw .wrongSource
    let [head] := children.filter (fun p =>
      let g := p.node.row.grammar
      g.dependency.isNone && !g.adjunction &&
        ![.lex .PUNCT,.lex .PART,.lex .CCONJ,.lex .DET].contains g.category) | throw .conflict
    acc := step acc children
    node := head
  throw .invalidTree

omit [DecidableEq E] in
def Cursor.nominalHead (c : Cursor s) : Except Failure (Cursor s) := do
  return (← c.nominalSpine () (fun a _ => a)).1

omit [DecidableEq E] in
/-- Read the actual dependents from the same nominal spine as its head.
Keep the inner-to-outer ordering without enumerating irrelevant descendants. -/
def Cursor.nominalDependents (c : Cursor s) (keep : UD.DepRel → Bool) :
    Except Failure (List (Cursor s)) := do
  let (_,levels) ← c.nominalSpine ([] : List (List (Cursor s))) fun acc children =>
    children.filter (fun child => child.node.row.grammar.dependency.any keep) :: acc
  return levels.flatten

omit [DecidableEq E] in
/-- The single head and its actual nominal attachments. The attachment
order is outer-to-inner, preserving the original predicate target reader.
Do not descend into a modifier until it is selected as its own constituent. -/
def Cursor.nominalStructure (c : Cursor s) : Except Failure (Cursor s × List (Cursor s)) := do
  let (head,levels) ← c.nominalSpine ([] : List (List (Cursor s))) (fun acc children =>
    children.filter (fun part =>
      let grammar := part.node.row.grammar
      grammar.adjunction || grammar.dependency.any (fun d =>
        [UD.DepRel.nmod,.amod,.compound,.acl].contains d)) :: acc) true
  return (head,levels.reverse.flatten)

/-- An actual nominal member and its attachments, shared by standalone
nominal queries and predicate argument selection. -/
structure NominalSelection (s : Selected db key) where
  member : Cursor s
  head : Cursor s
  shared : List (Cursor s)
  dependents : List (Cursor s)
  collective : Bool

omit [DecidableEq E] in
def Cursor.nominalSelections (object : Cursor s) :
    Except Failure (List (NominalSelection s)) := do
  if let some group := object.projectedGroup then
    return ← group.members.mapM fun member => do
      let some shared := group.modifiersFor member | throw .wrongSource
      let (head,attached) ← member.nominalStructure
      return ⟨member,head,shared,attached,
        group.modifiers.any (fun modifier => modifier.node.row.grammar.distribution != .distributive)⟩
  let (head,attached) ← object.nominalStructure
  return [⟨object,head,[],attached,false⟩]

omit [DecidableEq E] in
def Cursor.nominalModifier (c : Cursor s) (role : UD.DepRel) :
    Except Failure (Option (Cursor s)) := do
  match ← c.nominalDependents (· == role) with
  | [] => return none
  | [node] => return some node
  | _ => throw .conflict

def Cursor.nominalOwner (c : Cursor s) : Except Failure (Option ObjectId) := do
  let some owner ← c.nominalModifier .nmod | return none
  return some (← (← owner.nominalHead).objectId)

/-- An attribution preserves one local edge, including the selected source
of each argument. Nested arguments remain selectable in their own right. -/
structure Attribution (s : Selected db key) where
  private mk ::
  subject : Cursor s
  properties : List (Cursor s)

omit [DecidableEq E] in
private def argument (node : Cursor s) : Except Failure (Cursor s) := do
  if !node.node.row.grammar.adjunction then return node
  let some children := node.children | throw .invalidTree
  let [content] := children.filter (·.node.row.grammar.category != .lex .PART) | throw .conflict
  unless content.node.row.grammar.dependency.isNone do throw .wrongSource
  return content

def Cursor.attribution (c : Cursor s) : Except Failure (Attribution s) := do
  let .attribution arity ← c.operation | throw .missingField
  let some children := c.children | throw .invalidTree
  let parts := children.filter fun part =>
    ![.lex .PUNCT,.lex .CCONJ,.lex .PART].contains part.node.row.grammar.category
  let (heads, qualifiers) := parts.partition (·.node.row.grammar.dependency.isNone)
  let [subject] := heads | throw .conflict
  if qualifiers.isEmpty || !arity.all (· == qualifiers.length) then throw .invalidTree
  unless !subject.node.row.grammar.adjunction &&
      qualifiers.all (fun child => [some UD.DepRel.nmod, some .amod, some .compound, some .acl].contains
        child.node.row.grammar.dependency) do throw .wrongSource
  let properties ← qualifiers.mapM argument
  for part in subject :: properties do
    if let .ok (.attribution _) := part.operation then continue
    discard part.objectId
  return ⟨subject,properties⟩

structure Apposition (s : Selected db key) where
  private mk ::
  head : Cursor s
  host : Cursor s
  supplement : Cursor s
  governor : Cursor s
  reading : Interpretation.AppositionReading

omit [DecidableEq E] in
private def directApposition (head : Cursor s) : Except Failure (Apposition s) := do
  let mut host := head
  for _ in [head.id:s.record.tree.index.nodes.size] do
    let g := host.node.row.grammar
    unless g.category == .lex .NOUN && !g.adjunction &&
        g.dependency.isNone && g.details.confirmedApposition.isNone do throw .wrongSource
    let some parent := host.parent? | throw .missingField
    unless parent.node.row.grammar.category == .lex .NOUN do throw .wrongSource
    let some children := parent.children | throw .invalidTree
    let parts := children.filter (·.node.row.grammar.category != .lex .PUNCT)
    if parts.any (·.node.row.grammar.dependency == some .appos) then
      let [anchor, supplement] := parts | throw .conflict
      let label := supplement.node.row.grammar
      unless anchor.id == host.id && label.dependency == some .appos &&
          label.category == g.category && host.id < supplement.node.start &&
          (← host.nominalHead).id == head.id do throw .wrongSource
      let some [marker, content] := supplement.children | throw .missingEvidence
      unless marker.node.row.grammar.dependency == some .advmod &&
          marker.node.row.grammar.category == .lex .ADV &&
          content.node.row.grammar.category == g.category &&
          content.node.row.grammar.dependency.isNone do throw .wrongSource
      let some [binding] := marker.node.row.value | throw .missingEvidence
      let some (.appositionReading reading) := binding.meaning | throw .missingEvidence
      return ⟨head,host,supplement,parent,reading⟩
    host := parent
  throw .missingField

omit [DecidableEq E] in
/-- The supplement must be attached to the same governor as the
designated nominal, directly or through its adposition. A matching
label elsewhere in the sentence supplies no attachment evidence. -/
def Cursor.apposition (head : Cursor s) : Except Failure (Apposition s) := do
  let some host := head.parent? | throw .missingField
  let g := host.node.row.grammar
  if g.details.confirmedApposition.isNone then return ← directApposition head
  let some name := g.details.syntaxRef | throw .missingField
  let some edge := g.details.confirmedApposition | throw .missingEvidence
  unless (← s.syntaxEndpoint name).id == host.id && (← host.nominalHead).id == head.id do
    throw .wrongSource
  let supplement ← s.syntaxEndpoint edge.supplement
  let label := supplement.node.row.grammar
  unless label.dependency == some .appos && label.category == g.category &&
      host.id < supplement.node.start do throw .wrongSource
  let some parent := host.parent? | throw .invalidTree
  let governor ← if parent.node.row.grammar.category == .lex .ADP then do
      unless g.dependency == some .obl && (parent.role .obl).map (·.id) == some host.id do
        throw .wrongSource
      let some outer := parent.parent? | throw .invalidTree
      pure outer
    else pure parent
  unless governor.node.children.contains supplement.id do throw .wrongSource
  return ⟨head,host,supplement,governor,edge.reading⟩

open CnLaw.Semantics.ComparisonConditions

structure IndefiniteMeasure (s : Selected db key) where
  private mk ::
  number : Cursor s
  unit : Cursor s
  cardinality : IndefiniteCardinality
  measure : CnLaw.Semantics.ComparisonConditions.Unit

omit [DecidableEq E] in
/-- Absence is distinct from an explicitly indefinite quantity. Malformed
or competing measurements never become an implicit zero or one. -/
def Cursor.indefiniteMeasure (member : Cursor s) :
    Except Failure (Option (IndefiniteMeasure s)) := do
  let some children := member.children | throw .invalidTree
  let measures := children.filter (·.node.row.grammar.dependency == some .nummod)
  if measures.isEmpty then return none
  let [phrase] := measures | throw .conflict
  let some parts := phrase.children | throw .invalidTree
  let [number,unit] := parts | throw .wrongSource
  unless number.node.row.grammar.category == .lex .NUM &&
      number.node.row.grammar.dependency == some .nummod &&
      unit.node.row.grammar.dependency.isNone && number.node.children.isEmpty &&
      unit.node.children.isEmpty do throw .wrongSource
  let some (.indefiniteCardinality n) := (← number.bound).meaning | throw .missingEvidence
  let some (.quantityUnit u) := (← unit.bound).meaning | throw .missingEvidence
  return some ⟨number,unit,n,u⟩

omit [DecidableEq E] in
/-- Recover an explicit bijection between two local coordinations.
The order of either group has no bearing on the correspondence. -/
def Cursor.pairedMembers (subjects qualifiers : Cursor s) :
    Except Failure (List (Cursor s × Cursor s)) := do
  let some lhs := subjects.projectedGroup | throw .missingField
  let some rhs := qualifiers.projectedGroup | throw .missingField
  unless lhs.members.length == rhs.members.length do throw .wrongSource
  let pairs ← rhs.members.mapM fun member => do
    let some ref := member.node.row.grammar.details.pairedWith | throw .missingEvidence
    let owner ← s.syntaxEndpoint ref
    unless lhs.members.any (·.id == owner.id) do throw .wrongSource
    return (owner,member)
  let ids := pairs.map (·.1.id)
  unless ids.eraseDups.length == ids.length do throw .conflict
  return pairs

end CnLaw.Syntax.Static
