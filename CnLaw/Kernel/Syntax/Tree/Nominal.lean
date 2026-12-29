import CnLaw.Kernel.Syntax.Tree.Powers

namespace CnLaw.Syntax.Static
open CnLaw.Objects CnLaw.Organization
variable {E : Type} [DecidableEq E] {db : Registry E} {key : ProvisionId} {s : Selected db key}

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
def Cursor.nominalHead (c : Cursor s) : Except Failure (Cursor s) := do
  let mut node := c
  for _ in [:c.id - c.node.start + 1] do
    if node.node.children.isEmpty then return node
    let some children := node.children | throw .invalidTree
    let [head] := children.filter (fun p =>
      let g := p.node.row.grammar
      g.dependency.isNone && g.attachment == .projection &&
        ![.lex .PUNCT,.lex .PART,.lex .CCONJ,.lex .DET].contains g.category) | throw .conflict
    node := head
  throw .invalidTree

def Cursor.nominalOwner (c : Cursor s) : Except Failure (Option ObjectId) := do
  let h ← c.nominalHead
  let mut result := none
  for i in [h.id+1:c.id+1] do
    let some host := Cursor.at? s i | throw .invalidTree
    unless host.node.start ≤ h.id do continue
    let some children := host.children | throw .invalidTree
    for child in children do
      if child.node.row.grammar.dependency == some .nmod then
        if result.isSome then throw .conflict
        result := some (← (← child.nominalHead).objectId)
  return result

structure Apposition (s : Selected db key) where
  private mk ::
  head : Cursor s
  host : Cursor s
  supplement : Cursor s
  governor : Cursor s
  reading : Interpretation.AppositionReading

omit [DecidableEq E] in
private def syntaxEndpoint (source : Selected db key) (name : Lean.Name) :
    Except Failure (Cursor source) := do
  let mut found := none
  for i in [:source.record.tree.index.nodes.size] do
    let some node := Cursor.at? source i | throw .invalidTree
    if node.node.row.grammar.details.syntaxRef == some name then
      if found.isSome then throw .conflict
      found := some node
  let some endpoint := found | throw .missingField
  return endpoint

omit [DecidableEq E] in
/-- The supplement must be attached to the same governor as the
designated nominal, directly or through its adposition. A matching
label elsewhere in the sentence supplies no attachment evidence. -/
def Cursor.apposition (head : Cursor s) : Except Failure (Apposition s) := do
  let some host := head.parent? | throw .missingField
  let g := host.node.row.grammar
  let some name := g.details.syntaxRef | throw .missingField
  let some edge := g.details.confirmedApposition | throw .missingEvidence
  unless (← syntaxEndpoint s name).id == host.id && (← host.nominalHead).id == head.id do
    throw .wrongSource
  let supplement ← syntaxEndpoint s edge.supplement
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

end CnLaw.Syntax.Static
