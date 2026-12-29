import CnLaw.Kernel.Syntax.Static
import CnLaw.Kernel.Syntax.Model.SourcePayload
import CnLaw.Kernel.Syntax.Tree.Coordination

/-! Direct dependencies, shared modification and argument binding on
the same checked source index. All paths are local to the selection. -/
namespace CnLaw.Syntax.Static

structure Label where
  category : PhraseStructure.Cat
  dependency : Option UD.DepRel := none
  attachment : PhraseStructure.Tree.PhraseKind := .projection
  distribution : AdjunctDistribution := .unresolved
  exports : List Lean.Name := []
  references : List Lean.Name := []
  deriving DecidableEq

variable {E Value : Type} {db : Archive E Label Value} {key : ProvisionId}
  {selected : Selected db key} {name : Lean.Name}

/-- Unnamed constituents are just as addressable as named fields. -/
structure Cursor (s : Selected db key) where
  id : Nat
  node : Occurrence Label Value
  located : s.record.tree.index.nodes[id]? = some node

def Hit.cursor (hit : Hit selected name) : Cursor selected :=
  ⟨hit.id, hit.node, hit.located⟩

def Cursor.at? (s : Selected db key) (id : Nat) : Option (Cursor s) :=
  match h : s.record.tree.index.nodes[id]? with
  | none => none
  | some node => some ⟨id,node,h⟩

def Cursor.children (c : Cursor selected) : Option (List (Cursor selected)) :=
  c.node.children.mapM (Cursor.at? selected)

def Cursor.role (c : Cursor selected) (relation : UD.DepRel) : Option (Cursor selected) := do
  let [child] := (← c.children).filter (·.node.row.grammar.dependency == some relation) | none
  return child

private def Cursor.label (c : Cursor selected) : PhraseStructure.Tree.Label Label Unit :=
  let g := c.node.row.grammar
  match c.node.row.shape with
  | .token _ => .terminal g ()
  | .branch _ => .phrase g g.attachment

private def Label.pos (label : Label) : UD.UPOS :=
  match label.category with
  | .S => .VERB
  | .lex pos => pos

/-- Local conjuncts retain the original source nodes. Shared modifiers
are not copied into members. -/
structure Group (s : Selected db key) where
  members : List (Cursor s)
  modifiers : List (Cursor s)

def Cursor.coordination (c : Cursor selected) : Option (Group selected) := do
  let children ← c.children
  let pos := c.node.row.grammar.pos
  let parent := if [UD.UPOS.PROPN, .PRON].contains pos then UD.UPOS.NOUN else pos
  guard ([UD.UPOS.NOUN, .VERB, .ADJ, .ADV, .ADP, .NUM].contains parent)
  let layout ← CoordinationLayout.fromLabels? (fun g : Label => some g.category)
    Label.dependency Label.distribution
    (children.map fun child => (child.label, coordinationCompatible parent child.node.row.grammar.pos))
  return ⟨← layout.members.mapM (children[·]?), ← layout.shared.mapM fun p => children[p.1]?⟩

/-- Follow only an unambiguous same-category projection. A local object,
another competing head or unattached punctuation stops this descent. -/
def Cursor.projectedGroup (c : Cursor selected) : Option (Group selected) := do
  let mut current := c
  let mut shared := []
  for _ in [:c.id - c.node.start + 1] do
    if let some group := current.coordination then
      return { group with modifiers := shared ++ group.modifiers }
    let parts ← current.children
    let [head] := parts.filter (fun part => !labelIsAdjunct part.label &&
      !labelAttachedPunctuation (fun g => some g.category) Label.dependency part.label) | none
    let g := head.node.row.grammar
    guard (g.dependency.isNone && g.category == current.node.row.grammar.category)
    shared := shared ++ parts.filter (fun part => labelIsAdjunct part.label)
    current := head
  none

/-- A collective or unresolved attachment belongs to the group only.
A foreign member does not authorize any distribution. -/
def Group.modifiersFor (group : Group selected) (member : Cursor selected) :
    Option (List (Cursor selected)) := do
  guard (group.members.any (·.id == member.id))
  return group.modifiers.filter (·.node.row.grammar.distribution == .distributive)

/-- Bind the explicit subject and the direct object of the unique governing
predicate. No subordinate or sibling event supplies a missing argument. -/
structure Frame (s : Selected db key) where
  subject : Cursor s
  predicate : Cursor s
  object : Cursor s

def Cursor.frame (c : Cursor selected) : Option (Frame selected) := do
  guard (c.node.row.grammar.category == .S)
  let parts ← c.children
  let [subject] := parts.filter (fun child =>
    [some UD.DepRel.nsubj, some .csubj].contains child.node.row.grammar.dependency) | none
  let [predicate] := parts.filter (fun child =>
    let g := child.node.row.grammar
    g.category == .lex .VERB && g.dependency.isNone && !labelIsAdjunct child.label) | none
  return ⟨subject, predicate, ← predicate.role .obj⟩

abbrev Bindings := List SourcePayloadBinding
abbrev Registry (E : Type) := Archive E Label Bindings

section Legal
variable {registry : Registry E} {source : Selected registry key}

/-- Downward projection follows exactly one head. A conjunct, subordinate
clause, qualifier or competing unmarked head cannot donate a value. -/
def Cursor.head (c : Cursor source) : Option (Cursor source) := do
  let mut current := c
  for _ in [:c.id - c.node.start + 1] do
    if current.node.row.value.isSome then return current
    let parts ← current.children
    let [head] := parts.filter (fun part =>
      let g := part.node.row.grammar
      g.dependency.isNone && g.attachment == .projection &&
        ![UD.UPOS.PUNCT,.CCONJ,.PART].contains g.pos) | none
    current := head
  none

def Cursor.binding (c : Cursor source) : Option SourcePayloadBinding := do
  let [value] ← (← c.head).node.row.value | none
  return value

def Cursor.identity (c : Cursor source) : Option Objects.ObjectId := do
  (← c.binding).identity

def Cursor.modality (c : Cursor source) : Option NKind := do
  let .modality kind ← (← c.binding).meaning | none
  return kind

/-- Each ascribed position retains its occurrence and only those modifiers
whose distribution is established for this member. -/
structure Position (s : Selected registry key) where
  holder : Cursor s
  verb : Cursor s
  nominal : Cursor s
  kind : NKind
  modifiers : List (Cursor s)

/-- Direct coordinated ascription. It does not decide membership, applicability,
performance or the content of a collective attachment. -/
def Cursor.ascriptions (c : Cursor source) : Option (List (Position source)) := do
  let frame ← c.frame
  let verb ← frame.predicate.head
  let .ascription .ascribes ← (← verb.binding).meaning | none
  let group ← frame.object.projectedGroup
  group.members.mapM fun member => do
    return ⟨frame.subject, verb, member, ← member.modality, ← group.modifiersFor member⟩

end Legal
end CnLaw.Syntax.Static
