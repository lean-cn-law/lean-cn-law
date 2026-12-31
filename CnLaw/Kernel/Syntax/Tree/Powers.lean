import CnLaw.Kernel.Syntax.Tree.Locations

/-! Authority is read from a numbered source list. A subordinate verb
or a predicate in a restriction does not become a listed power. -/
namespace CnLaw.Syntax.Static
open CnLaw.Organization
variable {E : Type} {db : Registry E} {key : ProvisionId} {s : Selected db key}

structure PowerItem (s : Selected db key) where
  private mk ::
  list : Cursor s
  item : Cursor s
  modality : Cursor s
  subject : Option (Cursor s)

-- The same governing header belongs to each actual numbered member.
private def Cursor.powerHeader (list : Cursor s) :
    Except Failure (Cursor s × Option (Cursor s)) := do
  let some pred := list.parent? | throw .wrongSource
  let some clause := pred.parent? | throw .wrongSource
  unless clause.node.row.grammar.category == .S &&
      pred.node.row.grammar.category == .lex .VERB do throw .wrongSource
  let some siblings := pred.children | throw .invalidTree
  let headers := siblings.filter fun child =>
    child.id < list.node.start && child.node.row.grammar.category == .lex .NOUN &&
    child.modality == some .power
  let [header] := headers | throw (if headers.isEmpty then .missingEvidence else .conflict)
  let some modality := header.head | throw .missingEvidence
  let some parts := clause.children | throw .invalidTree
  let subjects := parts.filter (·.node.row.grammar.dependency == some .nsubj)
  if subjects.length > 1 then throw .conflict
  return (modality,subjects.head?)

/-- The introductory power must govern this enumeration. Resolve the
subject by its dependency, independently of the surface word order. -/
def Cursor.powerItem (list : Cursor s) (address : LawSource.ArticlePosition) :
    Except Failure (PowerItem s) := do
  let item ← list.numberedItem address
  let (modality, subject) ← list.powerHeader
  return ⟨list,item,modality,subject⟩

/-- Read the ordinary selected numbered roster and its common governing
header once. Each member carries the very same source-bound `PowerItem`
as point lookup; no enum membership is itself an exercise of authority. -/
def Cursor.numberedPowers (list : Cursor s) : Except Failure (List (PowerItem s)) := do
  let members ← list.numberedMembers
  if members.isEmpty then return []
  let (modality, subject) ← list.powerHeader
  return members.map fun (_,item) => ⟨list,item,modality,subject⟩

structure Exercise (s : Selected db key) where
  private mk ::
  power : PowerItem s
  action : Cursor s
  arguments : List (Cursor s)
  conditions : List (Cursor s)
  qualifications : List (Cursor s)
  prohibitions : List (Cursor s)

private def Cursor.directProhibition (c : Cursor s) : Bool :=
  c.children.any fun children => children.any fun child =>
    child.node.children.isEmpty && child.modality == some .prohibition

/-- Follow only the verbal spine leading to the named action. Conditions,
arguments, and any contrasting prohibition remain separate evidence sites. -/
def PowerItem.actionAt (p : PowerItem s) (action : Cursor s) : Except Failure (Exercise s) := do
  unless action.node.children.isEmpty && action.node.row.grammar.category == .lex .VERB &&
      p.item.node.start ≤ action.id && action.id < p.item.id do throw .wrongSource
  let mut branch := p.item
  let mut args := []
  let mut premises := []
  let mut qualifiers := []
  let mut exclusions := []
  for _ in [:p.item.id - p.item.node.start + 1] do
    if branch.id == action.id then
      return ⟨p,action,args.reverse,premises.reverse,qualifiers.reverse,exclusions.reverse⟩
    if branch.directProhibition then throw .wrongSource
    let some children := branch.children | throw .invalidTree
    let [next] := children.filter (fun c => c.node.start ≤ action.id && action.id ≤ c.id) | throw .wrongSource
    let grammar := next.node.row.grammar
    unless grammar.category == .lex .VERB && !grammar.adjunction &&
        [none,some UD.DepRel.conj].contains grammar.dependency &&
        next.node.row.use == .premise do throw .wrongSource
    for child in children do
      if child.id == next.id then continue
      let g := child.node.row.grammar
      if child.node.row.use == .independent then continue
      if child.node.row.use == .exception ||
          (grammar.link == some .contrast && child.directProhibition) then
        exclusions := child :: exclusions
      else if g.dependency == some .advcl || g.link == some .conditional then
        premises := child :: premises
      else if g.dependency == some .advmod then
        qualifiers := child :: qualifiers
      else if [some UD.DepRel.obj, some .iobj, some .obl, some .ccomp, some .xcomp].contains g.dependency ||
          g.adjunction then
        args := child :: args
    branch := next
  throw .invalidTree

/-- A named query is merely a projection of the same checked source occurrence. -/
def PowerItem.action (p : PowerItem s) (name : Lean.Name) : Except Failure (Exercise s) := do
  p.actionAt (← query s name).cursor

/-- The caller supplies evidence about the whole bound subject, action
and arguments. A missing actor never silently establishes competence.
Conflicting factual inputs stay in the evidence layer. -/
def Exercise.evaluate (x : Exercise s) (withinScope : FactStatus)
    (observe : Cursor s → FactStatus) : Except Failure FactStatus := do
  let some subject := x.power.subject | throw .missingEvidence
  let base := (observe subject).and withinScope
  let required := (x.qualifications ++ x.conditions).foldl (fun result c => result.and (observe c)) base
  return x.prohibitions.foldl (fun result c => result.and (observe c).not) required

end CnLaw.Syntax.Static
