import CnLaw.Kernel.Syntax.Source.Changes
import CnLaw.Kernel.Syntax.Reference.Competition
import CnLaw.Kernel.Syntax.Model.SourcePayload
import CnLaw.Kernel.Syntax.Tree.Reading
import Linglib.Semantics.ClauseLinking

/-! Direct dependencies, shared modification and argument binding on
the same checked source index. All paths are local to the selection. -/
namespace CnLaw.Syntax.Static

deriving instance DecidableEq for LegalModel.ReviewScopeFacet

/-- Legal alternatives are identified independently of any evaluator
or legal argument offered in support of one of them. -/
structure Readings where
  keys : List Lean.Name
  preferred : Option Lean.Name
  deriving DecidableEq

def Readings.valid (r : Readings) : Bool :=
  r.keys.length ≥ 2 && r.keys.all (!·.isAnonymous) && r.keys.Nodup &&
    r.preferred.all (r.keys.contains ·)

/-- The same identity may be used as a specific referent, or as
a category within an expressly identified classification system. -/
inductive AliasView where
  | unchanged | identity | specific | category (system : Lean.Name)
  deriving DecidableEq

/-- The declared use is retained even when several references happen to
resolve to the same legal identity. -/
inductive Link where
  | alternatives (roster : Readings)
  | descendant (localKey target : Lean.Name)
  | alias (localKey target : Lean.Name) (view : AliasView := .unchanged)
  | exported (target : Lean.Name)
  | term (target : Lean.Name)
  | temporalConcept (target : Lean.Name)
  | termAtType (target : Lean.Name)
  | parent (levels : Nat)
  | inherited (target : Lean.Name)
  | quantifiedObjects (target : Lean.Name)
  deriving DecidableEq

/-- An explicit reading is local to the occurrence. The default has
no key. Parties and categories remain distinct source arguments. -/
structure ReferentReading where
  key : Option Lean.Name
  targets : List Lean.Name
  reason : String
  deriving DecidableEq

deriving instance DecidableEq for LocalSyntaxCandidate
deriving instance DecidableEq for ConfirmedApposition

/-- Optional attachment facts are independent of a review rendering. -/
structure Attachment where
  syntaxRef : Option Lean.Name := none
  syntaxCandidates : List LocalSyntaxCandidate := []
  confirmedApposition : Option ConfirmedApposition := none
  pairedWith : Option Lean.Name := none
  controlledSubject : Bool := false
  controlledSubjectFrom : Option Lean.Name := none
  scope : List (String × String) := []
  deriving DecidableEq

inductive Projection where
  | property | measure | nominalList
  deriving DecidableEq

structure Label where
  category : PhraseStructure.Cat
  dependency : Option UD.DepRel := none
  attachment : PhraseStructure.Tree.PhraseKind := .projection
  distribution : AdjunctDistribution := .unresolved
  references : List Link := []
  facets : List LegalModel.ReviewScopeFacet := []
  slot : Option SourceRelationSlot := none
  readings : List ReferentReading := []
  details : Attachment := {}
  link : Option Clause.Linking := none
  address : Option LawSource.ArticlePosition := none
  segments : List (Lean.Name × List String) := []
  expected : List (Lean.Name × Projection) := []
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

private def Cursor.groupOf (c : Cursor selected) (children : List (Cursor selected)) :
    Option (Group selected) := do
  let pos := c.node.row.grammar.pos
  let parent := if [UD.UPOS.PROPN, .PRON].contains pos then UD.UPOS.NOUN else pos
  guard ([UD.UPOS.NOUN, .VERB, .ADJ, .ADV, .ADP, .NUM].contains parent)
  let layout ← CoordinationLayout.fromLabels? (fun g : Label => some g.category)
    Label.dependency Label.distribution
    (children.map fun child => (child.label, coordinationCompatible parent child.node.row.grammar.pos))
  return ⟨← layout.members.mapM (children[·]?), ← layout.shared.mapM fun p => children[p.1]?⟩

def Cursor.coordination (c : Cursor selected) : Option (Group selected) := do
  c.groupOf (← c.children)

/-- Follow only an unambiguous same-category projection. A local object,
another competing head or unattached punctuation stops this descent. -/
def Cursor.projectedGroup (c : Cursor selected) : Option (Group selected) := do
  let mut current := c
  let mut shared := []
  for _ in [:c.id - c.node.start + 1] do
    if let some group := current.coordination then
      return { group with modifiers := shared ++ group.modifiers }
    let parts ← current.children
    -- A nominal case particle is a dependent of its host. Only one
    -- unbound, explicitly marked terminal may accompany the projected head.
    let nominal := [UD.UPOS.NOUN, .PROPN, .PRON, .NUM].contains current.node.row.grammar.pos
    let markers := parts.filter fun part =>
      let row := part.node.row
      let g := row.grammar
      nominal && g.dependency == some .case && [UD.UPOS.PART,.ADP].contains g.pos &&
        (match row.shape with | .token _ => true | _ => false) &&
        row.value.isNone && row.names.isEmpty && row.exports.isEmpty && row.input.isNone &&
        row.group.isNone && g.references.isEmpty && g.slot.isNone && g.readings.isEmpty &&
        g.expected.isEmpty && g.facets.isEmpty && g.details == ({} : Attachment)
    guard (markers.length ≤ 1)
    let [head] := parts.filter (fun part => !labelIsAdjunct part.label &&
      !markers.any (·.id == part.id) &&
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
instance : RuleEffect Bindings where
  extract values :=
    match values.filter (fun binding => match binding.meaning with
      | some (.modality _) | some (.simpleEffect _) | some (.relationalEffect ..) => true
      | _ => false) with
    | [effect] => some [effect]
    | _ => none

abbrev Registry (E : Type) := Archive E Label Bindings

private inductive Definition where
  | atom (value : SourcePayloadBinding)
  | citation (localName target : Lean.Name)
  | alias (target : Lean.Name) (view : AliasView)

private abbrev Definitions := Std.TreeMap Lean.Name (List (ProvisionId × Definition)) Lean.Name.cmp

private def Definitions.addBinding (table : Definitions) (key : ProvisionId)
    (ns name : Lean.Name) (d : Definition) : Definitions :=
  let table := table.insert name ((key,d) :: table.getD name [])
  if ns.isAnonymous then table
  else table.insert (ns ++ name) ((key,d) :: table.getD (ns ++ name) [])

private abbrev Scopes := Std.TreeMap String Lean.Name

/-- Apply ordinary enclosing namespace lookup to declarations only.
A registered legal identity always comes from the chosen entry. -/
private def lookupScopedName (scopes : Scopes) (caller : ProvisionId) (name : Lean.Name)
    (existsAt : Lean.Name → Bool) : Lean.Name := Id.run do
  let mut ns := scopes.getD caller.key .anonymous
  for _ in ns.components do
    let qualified := ns ++ name
    if existsAt qualified then return qualified
    ns := ns.getPrefix
  return name

private structure Export (E : Type) where
  key : ProvisionId
  name : Lean.Name
  domain : Edition.EditionOrdinals E
  scope : Interval

private abbrev Exports (E : Type) := Std.TreeMap Lean.Name (List (Export E)) Lean.Name.cmp

private def Interval.intersect (w v : Interval) : Interval :=
  ⟨max w.first v.first, min w.last v.last⟩

/-- Visit static rows once, right to left. A parent precedes its children
in this traversal, so every export receives the intersection of its own
and its ancestors' windows. No edition trees are forced. -/
private def declarations (articles : List (Article E Label Bindings)) :
    Except Failure (Definitions × Exports E × Scopes) := do
  let mut table : Definitions := {}
  let mut exports : Exports E := {}
  let mut scopes : Scopes := {}
  for a in articles do
    for sentence in a.sentences do
      let key := a.key sentence.owner
      scopes := scopes.insert key.key (a.symbols ++ sentence.owner)
      let mut pending := [(a.scope.intersect sentence.scope, 1)]
      for r in sentence.rows.reverse do
        let (parent,count) :: rest := pending | throw .invalidTree
        pending := if count == 1 then rest else (parent,count-1) :: rest
        let active := r.window.map parent.intersect |>.getD parent
        if let .branch n := r.row.shape then
          if n == 0 then throw .invalidTree
          pending := (active,n) :: pending
        for name in r.row.exports do
          let entry : Export E := ⟨key,name,a.domain,active⟩
          exports := exports.insert name (entry :: exports.getD name [])
          if !a.symbols.isAnonymous && !a.symbols.isPrefixOf name then
            let qualified := a.symbols ++ name
            exports := exports.insert qualified (entry :: exports.getD qualified [])
        for binding in r.row.value.getD [] do
          if let some name := binding.declaration then
            table := table.addBinding key a.symbols name (.atom binding)
        for link in r.row.grammar.references do
          if let .alias name target view := link then
            table := table.addBinding key a.symbols name (.alias target view)
        -- An explicitly named use may be shared. Resolve its citation
        -- only if that field is requested, using the querying edition.
        if let [term] := r.row.grammar.references.filterMap (fun link =>
            match link with | .exported name => some name | _ => none) then
          for name in r.row.names do
            if !((r.row.value.getD []).any (·.declaration == some name)) &&
                !(r.row.grammar.references.any fun l => match l with
                  | .alias localKey .. => localKey == name | _ => false) then
              table := table.addBinding key a.symbols name (.citation name term)
      if !pending.isEmpty then throw .invalidTree
  return (table,exports,scopes)

private def destinations (exports : Exports E) (edition : E) (name : Lean.Name) :
    List (ProvisionId × Lean.Name) :=
  ((exports.getD name []).filterMap fun e =>
    if (e.domain.ordinal? edition).any e.scope.contains then some (e.key,e.name) else none).eraseDups

section Legal
variable {registry : Registry E} {source : Selected registry key}

/-- Local references are restricted to the named subtree and the
current edition. A sibling with the same type cannot supply a role. -/
def Cursor.descendant (c : Cursor source) (name : Lean.Name) : Except Failure (Cursor source) := do
  let refs := c.node.row.grammar.references.filterMap fun link =>
    match link with | .descendant k t => if k == name then some t else none | _ => none
  let [target] := refs | throw (if refs.isEmpty then .missingField else .conflict)
  unless c.node.row.names.contains name do throw .wrongSource
  let h ← query source target
  unless c.node.start ≤ h.id && h.id < c.id do throw .wrongSource
  return h.cursor

/-- Downward projection follows exactly one head. A conjunct, subordinate
clause, qualifier or competing unmarked head cannot donate a value. -/
def Cursor.head (c : Cursor source) : Option (Cursor source) := do
  let mut current := c
  for _ in [:c.id - c.node.start + 1] do
    if current.node.row.value.isSome || current.node.row.grammar.references.any
        (fun link => match link with | .alias .. => true | _ => false) then return current
    let parts ← current.children
    let [head] := parts.filter (fun part =>
      let g := part.node.row.grammar
      g.dependency.isNone && g.attachment == .projection &&
        ![UD.UPOS.PUNCT,.CCONJ,.PART].contains g.pos) | none
    current := head
  none

def Cursor.bound (c : Cursor source) : Except Failure SourcePayloadBinding := do
  let some h := c.head | throw .missingField
  let aliases := h.node.row.grammar.references.filterMap fun link =>
    match link with | .alias name _ _ => some name | _ => none
  match h.node.row.value, aliases with
  | some [value], [] => return value
  | none, [name] =>
    unless h.node.row.names.contains name do throw .wrongSource
    let [value] ← registry.model key source.edition name | throw .conflict
    return value
  | none, [] => throw .missingField
  | _, _ => throw .conflict

def Cursor.binding (c : Cursor source) : Option SourcePayloadBinding :=
  c.bound.toOption

/-- A typed universal determiner scopes over the following conjuncts.
Keep that determiner on the parent and use the ordinary coordination grammar. -/
def Cursor.universalGroup (c : Cursor source) : Option (Group source) := do
  let quantifier :: rest ← c.children | none
  guard (quantifier.node.row.grammar.category == .lex .DET &&
    (← quantifier.binding).meaning == some (.quantifier .universal))
  c.groupOf rest

def Cursor.identity (c : Cursor source) : Option Objects.ObjectId := do
  (← c.binding).identity

def Cursor.modality (c : Cursor source) : Option NKind := do
  match (← c.binding).meaning with
  | some (.modality kind) | some (.simpleEffect kind) | some (.relationalEffect kind _) => some kind
  | _ => none

def Cursor.operation (c : Cursor source) : Except Failure SourceOperation := do
  let some (.operation op) := (← c.bound).meaning | throw .missingField
  return op

/-- The arguments are checked occurrences within the declared clause.
No function stored at the source node can select extra operands. -/
def Cursor.attribution (c subject : Cursor source) (properties : List (Cursor source)) :
    Except Failure (Objects.PropertyAttribution Objects.ObjectId (List Objects.ObjectId)) := do
  let .attribution arity ← c.operation | throw .missingField
  if properties.isEmpty || !arity.all (· == properties.length) then throw .invalidTree
  let ids := subject.id :: properties.map (·.id)
  unless ids.Nodup do throw .conflict
  unless ids.all (fun i => c.node.start ≤ i && i < c.id) do throw .wrongSource
  let some children := c.children | throw .invalidTree
  let parts := children.filter fun part =>
    ![UD.UPOS.PUNCT,.CCONJ,.PART].contains part.node.row.grammar.pos
  let (heads, qualifiers) := parts.partition (·.node.row.grammar.dependency.isNone)
  unless heads.map (·.id) == [subject.id] && qualifiers.map (·.id) == properties.map (·.id) &&
      qualifiers.all (fun child => [some UD.DepRel.nmod, some .amod, some .compound, some .acl].contains
        child.node.row.grammar.dependency) do throw .wrongSource
  let some holder := subject.identity | throw .missingEvidence
  let some values := properties.mapM Cursor.identity | throw .missingEvidence
  return ⟨holder,values⟩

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

/-- Choose only the declared reading, preserving ordered, exact target
occurrences. Absence of a requested key never falls back to the default. -/
def Cursor.referents (c : Cursor source) (choice : Option Lean.Name) :
    Except Failure (List (Cursor source)) := do
  let candidates := c.node.row.grammar.readings.filter (·.key == choice)
  let [reading] := candidates | throw (if candidates.isEmpty then .missingField else .conflict)
  if reading.targets.isEmpty || reading.reason.trimAscii.isEmpty then throw .missingEvidence
  let mut seen : Std.TreeSet Nat := {}
  let mut result := []
  for target in reading.targets do
    let hit ← query source target
    if hit.id == c.id || hit.id < c.id && hit.id >= c.node.start ||
        hit.node.start <= c.id && c.id <= hit.id then throw .wrongSource
    if seen.contains hit.id then throw .conflict
    let cursor := hit.cursor
    let some binding := cursor.binding | throw .missingEvidence
    unless binding.identity.isSome || binding.referent.isSome do throw .missingEvidence
    seen := seen.insert hit.id
    result := cursor :: result
  return result.reverse

/-- One checked citation step. Additional steps keep the preceding
occurrence, so the caller can inspect both sides of every edge. -/
structure Citation {D : Type} (citing : Cursor source) (written : Lean.Name)
    (destination : Registry D) (choice : Edition.WindowLookup D) where
  targetKey : ProvisionId
  term : Lean.Name
  target : Selected destination targetKey
  origin : Cursor target
  cited : Link.exported written ∈ citing.node.row.grammar.references
  resolved : registry.targets key source.edition written = [(targetKey, term)]
  selectedAt : choice = .unique target.edition target.ref
  unique : target.record.tree.index.terms[term]? = some [origin.id]
  declared : term ∈ origin.node.row.exports

/-- Cross-instrument callers supply the target instrument's own window
decision. Edition names and effective times are never transferred. -/
def Cursor.resolveIn {D : Type} [DecidableEq D] (citing : Cursor source) (written : Lean.Name)
    (destination : Registry D) (choice : Edition.WindowLookup D) :
    Except Failure (Citation citing written destination choice) := do
  if cited : Link.exported written ∈ citing.node.row.grammar.references then
    match resolved : registry.targets key source.edition written with
    | [] => throw .missingEvidence
    | [(targetKey, term)] =>
      let target ← select destination targetKey choice
      if source.ref.instrument == target.ref.instrument && source.ref != target.ref then throw .wrongSource
      if exactChoice : choice = .unique target.edition target.ref then
        match unique : target.record.tree.index.terms[term]? with
        | some [id] =>
          match h : target.record.tree.index.nodes[id]? with
          | some node =>
            if declared : term ∈ node.row.exports then
              return ⟨targetKey, term, target, ⟨id,node,h⟩, cited, resolved, exactChoice, unique, declared⟩
            else throw .invalidTree
          | none => throw .invalidTree
        | none | some [] => throw .missingField
        | _ => throw .conflict
      else throw .wrongSource
    | _ => throw .conflict
  else throw .wrongSource

abbrev Reference (citing : Cursor source) (written : Lean.Name) :=
  Citation citing written registry (.unique source.edition source.ref)

def Cursor.resolve [DecidableEq E] (citing : Cursor source) (written : Lean.Name) :
    Except Failure (Reference citing written) :=
  citing.resolveIn written registry (.unique source.edition source.ref)

theorem Reference.exact {citing : Cursor source} {written : Lean.Name}
    (link : Reference citing written) :
    registry.corpus link.targetKey source.ref = some link.target.record.site ∧
    link.target.record.tree.index.nodes[link.origin.id]? = some link.origin.node := by
  have same := (Edition.WindowLookup.unique.inj link.selectedAt).2
  exact ⟨(congrArg (registry.corpus link.targetKey) same).trans link.target.corpus_exact, link.origin.located⟩

end Legal

private def resolveAtom [DecidableEq E] (db : Registry E) (e : E) (scopes : Scopes) (table : Definitions) (caller : ProvisionId) (name : Lean.Name)
    (visited : Std.TreeSet Lean.Name Lean.Name.cmp) : Nat → Except Failure SourcePayloadBinding
  | 0 => .error .conflict
  | fuel + 1 => do
    let name := lookupScopedName scopes caller name table.contains
    if visited.contains name then throw .conflict
    let visited := visited.insert name
    let options := table.getD name []
    let nearby := options.filter (·.1 == caller)
    match (if nearby.isEmpty then options else nearby) with
    | [] => throw .missingEvidence
    | [(_, .atom value)] => return value
    | [(owner, .citation localName term)] =>
      let some ref := db.reference e | throw .missingEvidence
      let origin ← select db owner (.unique e ref)
      let hit ← query origin localName
      let citation ← hit.cursor.resolve term
      let some head := citation.origin.head | throw .missingField
      let aliases := head.node.row.grammar.references.filterMap fun link =>
        match link with | .alias n .. => some n | _ => none
      match head.node.row.value, aliases with
      | some [value], [] => return value
      | none, [target] =>
        unless head.node.row.names.contains target do throw .wrongSource
        resolveAtom db e scopes table citation.targetKey target visited fuel
      | none, [] => throw .missingEvidence
      | _, _ => throw .conflict
    | [(owner, .alias target view)] =>
      let value ← resolveAtom db e scopes table owner target visited fuel
      if view == .unchanged then return value
      let some id := value.identity | throw .wrongSource
      match view with
      | .unchanged => return value
      | .identity => return ⟨some name, some id, none, none⟩
      | .specific => return ⟨some name, none, some (.object id), none⟩
      | .category system =>
        let some sys := (← resolveAtom db e scopes table owner system visited fuel).identity | throw .wrongSource
        return ⟨some name, none, some (.category sys id), none⟩
    | _ => throw .conflict

private def resolveDefinition [DecidableEq E] (db : Registry E) (scopes : Scopes) (table : Definitions)
    (caller : ProvisionId) (e : E) (name : Lean.Name) :
    Except Failure Bindings := do
  return [← resolveAtom db e scopes table caller name {} (table.size + 1)]

def registry (reference : E → Option Edition.Reference)
    (corpus : ProvisionId → Edition.Reference → Option Site)
    (pin : ProvisionId → E → Option Site) (articles : List (Article E Label Bindings))
    (targets : ProvisionId → E → Lean.Name → List (ProvisionId × Lean.Name) := fun _ _ _ => []) :
    Except Failure (Registry E) := do
  let first :: _ := articles | throw .missingEvidence
  unless articles.all (·.instrument == first.instrument) do throw .wrongSource
  let (table,exports,scopes) ← declarations articles
  let resolve := fun key edition name =>
    let localTargets := destinations exports edition (lookupScopedName scopes key name exports.contains)
    let explicit := targets key edition name
    if explicit.isEmpty then localTargets
    else if localTargets.isEmpty || explicit == localTargets then explicit
    else localTargets ++ explicit
  let db ← register reference corpus (← articles.mapM (·.entries pin)).flatten resolve
  return {db with model := @resolveDefinition E first.domain.equal db scopes table}

end CnLaw.Syntax.Static
