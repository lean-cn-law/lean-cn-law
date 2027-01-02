import CnLaw.Kernel.Syntax.Source.Changes
import CnLaw.Kernel.Syntax.Reference.Competition
import CnLaw.Kernel.Syntax.Tree.Coordination
import Std.Data.TreeSet.Lemmas
import Init.Data.Range.Lemmas
import CnLaw.Kernel.Syntax.Source.ScopedRows.Proofs

namespace CnLaw.Syntax.Static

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

/-- Transport an already checked raw index occurrence to this very
selection. No source, edition, node or resolution is synthesized. -/
def Cursor.fromIndex (s : Selected db key) (index : Index Label Value)
    (same : s.record.tree.index = index) (id : Nat) (node : Occurrence Label Value)
    (located : index.nodes[id]? = some node) : Cursor s :=
  ⟨id,node,by rw [same]; exact located⟩

/-- The already located source cursor is exactly the ordinary indexed
lookup. This is also the primitive used by proof-only source evidence. -/
theorem Cursor.at_exact (cursor : Cursor selected) :
    Cursor.at? selected cursor.id = some cursor := by
  cases cursor with
  | mk id node located =>
    simp only [Cursor.at?]
    split
    · rename_i missing
      rw [located] at missing
      contradiction
    · rename_i actual actualLocated
      have equal := Option.some.inj (actualLocated.symm.trans located)
      subst actual
      rfl

/-- A proved field of the same actual raw occurrence can be transported
to an existing selected cursor without reducing a concrete legal record. -/
theorem Cursor.field_fromLocated {A : Type} (cursor : Cursor selected)
    (node : Occurrence Label Value)
    (located : selected.record.tree.index.nodes[cursor.id]? = some node)
    (field : Occurrence Label Value → A) (expected : A)
    (actual : field node = expected) : field cursor.node = expected := by
  have equal : cursor.node = node := Option.some.inj (cursor.located.symm.trans located)
  exact (congrArg field equal).trans actual

/-- Within one real Selected record, an index identifies at most one
cursor. Equal spelling or a cursor from another selection is insufficient. -/
theorem Cursor.eq_of_id (left right : Cursor selected) (same : left.id = right.id) :
    left = right := by
  cases left with
  | mk leftId leftNode leftLocated =>
    cases right with
    | mk rightId rightNode rightLocated =>
      change leftId = rightId at same
      subst rightId
      have nodes := Option.some.inj (leftLocated.symm.trans rightLocated)
      subst rightNode
      rfl

/-- Within one selected source, a list of exact occurrence coordinates
determines the corresponding cursor list in order. -/
theorem Cursor.lists_eq_of_ids {left right : List (Cursor selected)}
    (same : left.map (·.id) = right.map (·.id)) : left = right := by
  induction left generalizing right with
  | nil => cases right <;> simp_all
  | cons a rest ih =>
    cases right with
    | nil => simp at same
    | cons b remaining =>
      simp only [List.map_cons,List.cons.injEq] at same
      rw [a.eq_of_id b same.1,ih same.2]

/-- Transport the ordinary indexed cursor lookup from exact raw node reads.
All actual rows and indices are preserved in order, and a missing index
cannot be substituted by a different source row. -/
theorem Selected.cursors_fromNodes (s : Selected db key)
    (ids : List Nat) (rows : List (Occurrence Label Value))
    (data : ids.mapM (fun i => s.record.tree.index.nodes[i]?) = some rows) :
    ∃ cursors : List (Cursor s), ids.mapM (Cursor.at? s) = some cursors ∧
      cursors.map (·.id) = ids ∧ cursors.map (·.node) = rows := by
  induction ids generalizing rows with
  | nil =>
    simp at data
    subst rows
    exact ⟨[],rfl,rfl,rfl⟩
  | cons i rest ih =>
    cases found : s.record.tree.index.nodes[i]? with
    | none => simp [List.mapM_cons,found] at data
    | some node =>
      cases tail : rest.mapM (fun j => s.record.tree.index.nodes[j]?) with
      | none => simp [List.mapM_cons,found,tail] at data
      | some raw =>
        have rowEq : node :: raw = rows := by simpa [List.mapM_cons,found,tail] using data
        obtain ⟨cursors,read,idsExact,nodesExact⟩ := ih raw tail
        let cursor : Cursor s := ⟨i,node,found⟩
        have current : Cursor.at? s i = some cursor := cursor.at_exact
        refine ⟨cursor :: cursors,?_,?_,?_⟩
        · simp [List.mapM_cons,current,read]
        · simp [cursor,idsExact]
        · simp [cursor,nodesExact,rowEq]
/-- The parent column is built once with the checked selected source tree.
The final root and an out-of-range id have no parent. -/
def Cursor.parent? (c : Cursor selected) : Option (Cursor selected) := do
  let parent ← ParentColumn.at? selected.record.tree.index.parents c.id
  Cursor.at? selected parent

def Cursor.children (c : Cursor selected) : Option (List (Cursor selected)) :=
  c.node.children.mapM (Cursor.at? selected)

private theorem cursorsAtExact (children : List (Cursor selected)) :
    (children.map (·.id)).mapM (Cursor.at? selected) = some children := by
  induction children with
  | nil => rfl
  | cons child rest ih =>
    simp [List.mapM_cons,child.at_exact,ih,bind,Option.bind] <;> rfl

/-- Checked source child positions produce exactly these already
located cursors. The original children reader remains the only walk. -/
theorem Cursor.children_fromExact (parent : Cursor selected)
    (children : List (Cursor selected))
    (geometry : parent.node.children = children.map (·.id)) :
    parent.children = some children := by
  unfold Cursor.children
  rw [geometry]
  exact cursorsAtExact children

/-- The real checked parent column proves the original selected parent
lookup; no caller-provided alternative parent is permitted. -/
theorem Cursor.parent_fromExact (child parent : Cursor selected)
    (actual : ParentColumn.at? selected.record.tree.index.parents child.id = some parent.id) :
    child.parent? = some parent := by
  simp [Cursor.parent?,actual,parent.at_exact,bind,Option.bind]
def Cursor.role (c : Cursor selected) (relation : UD.DepRel) : Option (Cursor selected) := do
  let [child] := (← c.children).filter (·.node.row.grammar.dependency == some relation) | none
  return child

private def Cursor.terminal (c : Cursor selected) : Option PhraseStructure.Cat :=
  match c.node.row.shape with
  | .token _ => some c.node.row.grammar.category
  | .branch _ => none

private def Cursor.adjunct (c : Cursor selected) : Bool :=
  c.node.row.grammar.adjunction && c.terminal.isNone

def Cursor.directLayout (children : List (Cursor selected)) (eligible : Cursor selected → Bool) :=
  CoordinationLayout.fromChildren? Cursor.terminal Cursor.adjunct
    (·.node.row.grammar.dependency) (·.node.row.grammar.distribution)
    (children.map fun c => (c,eligible c))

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
  let layout ← Cursor.directLayout children fun child =>
    coordinationCompatible parent child.node.row.grammar.pos
  return ⟨← layout.members.mapM (children[·]?), ← layout.shared.mapM fun p => children[p.1]?⟩

def Cursor.coordination (c : Cursor selected) : Option (Group selected) := do
  c.groupOf (← c.children)

/-- A case-marked nominal qualifier may name its actual governing
nominal head outside that qualifier. Require the exact direct attachment
host and unique head, not an arbitrary ancestor, sibling or predicate. -/
private def Cursor.nominalHostHead (qualifier : Cursor selected) : Option (Cursor selected) := do
  let grammar := qualifier.node.row.grammar
  guard (qualifier.adjunct && grammar.dependency == some .nmod)
  let host ← qualifier.parent?
  guard (host.node.row.grammar.category == grammar.category)
  let [modifier,head] ← host.children | none
  let g := head.node.row.grammar
  guard (modifier.id == qualifier.id && !head.adjunct &&
    g.dependency.isNone && g.category == grammar.category)
  return head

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
      -- A term link may identify the actual head of this case phrase,
      -- or the unique nominal head of its immediate attachment host.
      -- Never reach a foreign source, alternative reading or other role.
      let structuralReference := match g.references with
        | [] => true
        | [.term name] => (query selected name).toOption.any fun hit =>
          (parts.any fun sibling => sibling.id == hit.id &&
            sibling.node.row.grammar.dependency.isNone && !sibling.adjunct &&
            sibling.node.row.grammar.category == current.node.row.grammar.category) ||
          current.nominalHostHead.any (·.id == hit.id)
        | _ => false
      nominal && g.dependency == some .case && [UD.UPOS.PART,.ADP].contains g.pos &&
        (match row.shape with | .token _ => true | _ => false) &&
        row.value.isNone && row.names.isEmpty && row.exports.isEmpty && row.input.isNone &&
        row.group.isNone && structuralReference && g.slot.isNone && g.readings.isEmpty &&
        g.expected.isEmpty && g.facets.isEmpty && g.details == ({} : Attachment)
    guard (markers.length ≤ 1)
    let [head] := parts.filter (fun part => !part.adjunct &&
      !markers.any (·.id == part.id) &&
      !(part.terminal == some (.lex .PUNCT) && part.node.row.grammar.dependency == some .punct)) | none
    let g := head.node.row.grammar
    guard (g.dependency.isNone && g.category == current.node.row.grammar.category)
    shared := shared ++ parts.filter (fun part => part.adjunct)
    current := head
  none

/-- A successful direct layout is the first iteration of the existing
projected-group reader. Its actual members and shared modifiers stay
unchanged. -/
theorem Cursor.projectedGroup_fromCoordination (c : Cursor selected) (group : Group selected)
    (found : c.coordination = some group) : c.projectedGroup = some group := by
  simp [Cursor.projectedGroup,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
    List.range'_succ,List.forIn_cons,found] <;> cases group <;> rfl

private theorem Cursor.terminal_notSeparator (c : Cursor selected)
    (category : c.node.row.grammar.category ≠ .lex .CCONJ ∧
      c.node.row.grammar.category ≠ .lex .PUNCT) :
    c.terminal ≠ some (.lex .CCONJ) ∧ c.terminal ≠ some (.lex .PUNCT) := by
  cases shape : c.node.row.shape <;> simp [Cursor.terminal,shape,category.1,category.2]

/-- The ordinary two-member verbal layout with its own punctuation, on
its exact selected children. This is a proof of the common coordination
reader, not a separate rule for any legal enumeration. -/
theorem Cursor.coordination_twoVerbalMembers (c first punctuation second : Cursor selected)
    (children : c.children = some [first,punctuation,second])
    (parentCategory : c.node.row.grammar.category = .lex .VERB)
    (firstCategory : first.node.row.grammar.category = .lex .VERB)
    (firstDependency : first.node.row.grammar.dependency = none)
    (firstAdjunction : first.node.row.grammar.adjunction = false)
    (secondCategory : second.node.row.grammar.category = .lex .VERB)
    (secondDependency : second.node.row.grammar.dependency = some .conj)
    (secondAdjunction : second.node.row.grammar.adjunction = false)
    (punctuationCategory : punctuation.node.row.grammar.category = .lex .PUNCT)
    (text : String) (punctuationShape : punctuation.node.row.shape = .token text) :
    c.coordination = some ⟨[first,second],[]⟩ := by
  have firstTerminal := first.terminal_notSeparator (by simp [firstCategory])
  have secondTerminal := second.terminal_notSeparator (by simp [secondCategory])
  have punctuationTerminal : punctuation.terminal = some (.lex .PUNCT) := by
    simp [Cursor.terminal,punctuationShape,punctuationCategory]
  simp [Cursor.coordination,Cursor.groupOf,Cursor.directLayout,CoordinationLayout.fromChildren?,
    Label.pos,coordinationCompatible,children,parentCategory,firstCategory,firstDependency,firstAdjunction,
    secondCategory,secondDependency,secondAdjunction,firstTerminal.1,firstTerminal.2,
    secondTerminal.1,secondTerminal.2,punctuationTerminal,Cursor.adjunct,List.zipIdx_cons,
    guard,bind,Option.bind,pure] <;> rfl

/-- An adverb, a verbal head and its direct object are not a coordination
and do not permit an unambiguous single-child group projection. This
proves the original reader's refusal using the actual children. -/
theorem Cursor.projectedGroup_adverbObject (c marker verb object : Cursor selected)
    (children : c.children = some [marker,verb,object])
    (parentCategory : c.node.row.grammar.category = .lex .VERB)
    (markerCategory : marker.node.row.grammar.category = .lex .ADV)
    (markerDependency : marker.node.row.grammar.dependency = some .advmod)
    (markerAdjunction : marker.node.row.grammar.adjunction = false)
    (verbCategory : verb.node.row.grammar.category = .lex .VERB)
    (verbDependency : verb.node.row.grammar.dependency = none)
    (verbAdjunction : verb.node.row.grammar.adjunction = false)
    (objectCategory : object.node.row.grammar.category = .lex .NOUN)
    (objectDependency : object.node.row.grammar.dependency = some .obj)
    (objectAdjunction : object.node.row.grammar.adjunction = false) :
    c.projectedGroup = none := by
  have markerTerminal := marker.terminal_notSeparator (by simp [markerCategory])
  have verbTerminal := verb.terminal_notSeparator (by simp [verbCategory])
  have objectTerminal := object.terminal_notSeparator (by simp [objectCategory])
  have noGroup : c.coordination = none := by
    simp [Cursor.coordination,Cursor.groupOf,Cursor.directLayout,CoordinationLayout.fromChildren?,
      Label.pos,coordinationCompatible,children,parentCategory,markerCategory,markerDependency,
      markerAdjunction,verbCategory,verbDependency,verbAdjunction,objectCategory,objectDependency,
      objectAdjunction,markerTerminal.1,markerTerminal.2,verbTerminal.1,verbTerminal.2,
      objectTerminal.1,objectTerminal.2,Cursor.adjunct,List.zipIdx_cons,guard,bind,Option.bind,pure] <;> rfl
  simp [Cursor.projectedGroup,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
    List.range'_succ,List.forIn_cons,noGroup,children,parentCategory,markerAdjunction,verbAdjunction,
    objectAdjunction,markerDependency,verbDependency,objectDependency,Cursor.adjunct,Label.pos,
    guard,bind,Option.bind,pure] <;> rfl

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

private def Cursor.frameParts (c : Cursor selected) : Option (Cursor selected × List (Cursor selected)) := do
  guard (c.node.row.grammar.category == .S)
  let parts ← c.children
  let [subject] := parts.filter (fun child =>
    [some UD.DepRel.nsubj, some .csubj].contains child.node.row.grammar.dependency) | none
  let predicates := parts.filter (fun child =>
    let g := child.node.row.grammar
    g.category == .lex .VERB && [none,some UD.DepRel.conj].contains g.dependency && !child.adjunct)
  return (subject,predicates)

def Cursor.frame (c : Cursor selected) : Option (Frame selected) := do
  let (subject,predicates) ← c.frameParts
  let [predicate] := predicates.filter (·.node.row.grammar.dependency.isNone) | none
  return ⟨subject,predicate,← predicate.role .obj⟩

/-- Select one actual coordinated matrix predicate with the clause's own
shared grammatical subject. A descendant, a missing branch, or two
uncoordinated competitors cannot acquire this ascription. -/
def Cursor.frameAt (c branch : Cursor selected) : Option (Frame selected) := do
  let (subject,predicates) ← c.frameParts
  let first :: rest := predicates | none
  guard (first.node.row.grammar.dependency.isNone && rest.all (·.node.row.grammar.dependency == some .conj))
  let predicate ← match predicates.filter (·.id == branch.id) with
    | [direct] => some direct
    | [] => do
      -- A transparent matrix coordination wrapper can carry the same
      -- subject to its actual branch. Do not search arbitrary descendants.
      let [wrapper] := predicates | none
      let group ← wrapper.projectedGroup
      guard group.modifiers.isEmpty
      let [member] := group.members.filter (·.id == branch.id) | none
      some member
    | _ => none
  return ⟨subject,predicate,← predicate.role .obj⟩

instance : RuleEffect Bindings where
  extract values :=
    match values.filter (fun binding => match binding.meaning with
      | some (.modality _) | some (.simpleEffect _) | some (.relationalEffect ..) => true
      | _ => false) with
    | [effect] => some [effect]
    | _ => none

abbrev Registry (E : Type) := Archive E Label Bindings

inductive Definition where
  | atom (value : SourcePayloadBinding)
  | citation (localName target : Lean.Name)
  | alias (localKey target : Lean.Name) (view : AliasView)
  deriving DecidableEq

private structure DefinitionAt (E : Type) where
  owner : ProvisionId
  value : Definition
  domain : Edition.EditionOrdinals E
  scope : Interval

private abbrev Definitions (E : Type) := Std.TreeMap Lean.Name (List (DefinitionAt E)) Lean.Name.cmp

private def addDeclaration {A : Type} (table : Std.TreeMap Lean.Name (List A) Lean.Name.cmp)
    (keys : List Lean.Name) (value : A) : Std.TreeMap Lean.Name (List A) Lean.Name.cmp :=
  keys.foldl (fun current key => current.insert key (value :: current.getD key [])) table

private abbrev Scopes := Std.TreeMap String Lean.Name

private def lookupScopedName (scopes : Scopes) (caller : ProvisionId) (name : Lean.Name)
    (existsAt : Lean.Name → Bool) : Lean.Name :=
  lookupScopedNameAt (scopes.getD caller.key .anonymous) name existsAt

private structure Export (E : Type) where
  key : ProvisionId
  name : Lean.Name
  domain : Edition.EditionOrdinals E
  scope : Interval

private abbrev Exports (E : Type) := Std.TreeMap Lean.Name (List (Export E)) Lean.Name.cmp

private abbrev PendingDeclarations := List (Interval × Nat)
private abbrev DeclarationTables (E : Type) := Definitions E × Exports E × Scopes

/-- One original declaration-geometry step. The map payload has no bearing
on whether a parent/child window is valid. -/
private def declarationGeometry (pending : PendingDeclarations) (r : TimedRow Label Bindings) :
    Except Failure (PendingDeclarations × Interval) := do
  let (parent,count) :: rest := pending | throw .invalidTree
  let pending := if count == 1 then rest else (parent,count-1) :: rest
  let active := r.window.map parent.intersect |>.getD parent
  if let .branch n := r.row.shape then
    if n == 0 then throw .invalidTree
    return ((active,n) :: pending,active)
  return (pending,active)

/-- The same pending-tree traversal is used for the actual table builder and
its proof projections. Geometry is checked before each payload update. -/
private def declarationWalk {S : Type} (visit : S → TimedRow Label Bindings → Interval → S)
    (pending : PendingDeclarations) (state : S) (rows : List (TimedRow Label Bindings)) :
    Except Failure (PendingDeclarations × S) :=
  forIn rows (pending,state) fun row (todo,current) => do
    let (next,active) ← declarationGeometry todo row
    return .yield (next,visit current row active)

private theorem declarationWalk_cons {S : Type}
    (visit : S → TimedRow Label Bindings → Interval → S)
    (pending : PendingDeclarations) (state : S)
    (row : TimedRow Label Bindings) (rows : List (TimedRow Label Bindings)) :
    declarationWalk visit pending state (row :: rows) =
      (declarationGeometry pending row >>= fun (next,active) =>
        declarationWalk visit next (visit state row active) rows) := by
  simp only [declarationWalk, List.forIn_cons]
  cases declarationGeometry pending row; rfl; rfl

/-- A local projection commutes with this actual checked traversal. It is
therefore possible to prove one declaration-name lookup without reducing
unrelated map entries or introducing a second syntax parser. -/
private theorem declarationWalk_project {S T : Type}
    (visit : S → TimedRow Label Bindings → Interval → S)
    (visitProjected : T → TimedRow Label Bindings → Interval → T) (projection : S → T)
    (commutes : ∀ state row active, projection (visit state row active) =
      visitProjected (projection state) row active)
    (pending : PendingDeclarations) (state : S) (rows : List (TimedRow Label Bindings)) :
    (declarationWalk visit pending state rows).map (fun (todo,current) => (todo,projection current)) =
      declarationWalk visitProjected pending (projection state) rows := by
  induction rows generalizing pending state with
  | nil => rfl
  | cons row rest ih =>
    simp only [declarationWalk_cons]
    cases h : declarationGeometry pending row with
    | error issue => rfl
    | ok pair =>
      obtain ⟨next,active⟩ := pair
      simp only [bind, Except.bind]
      rw [ih, commutes]

private inductive DeclarationEvent where
  | export (name : Lean.Name)
  | binding (name : Lean.Name) (value : Definition)

/-- The explicitly named field of a single exported citation is a model
declaration only when that field is not already bound on the same row.
The declaration index, cursor projection and recursive resolver use this
one definition of a named citation. -/
private def namedCitations (row : Row Label Bindings) : List (Lean.Name × Lean.Name) :=
  match row.grammar.references.filterMap (fun link =>
      match link with | .exported name => some name | _ => none) with
  | [term] => row.names.filterMap fun name =>
    if !((row.value.getD []).any (·.declaration == some name)) &&
        !(row.grammar.references.any fun l => match l with
          | .alias localKey .. => localKey == name | _ => false) then
      some (name,term)
    else none
  | _ => []

/-- Events are facts of one actual row, in the same old update order. The
production fold consumes them too; this is not a second legal parser. -/
private def declarationEvents (r : TimedRow Label Bindings) : List DeclarationEvent :=
  r.row.exports.map DeclarationEvent.export ++
    (r.row.value.getD []).filterMap (fun binding =>
      binding.declaration.map fun name => .binding name (.atom binding)) ++
    r.row.grammar.references.filterMap (fun link =>
      match link with | .alias name target view => some (.binding name (.alias name target view)) | _ => none) ++
    (namedCitations r.row).map (fun (name,term) => .binding name (.citation name term))

private def declarationAdd (a : Article E Label Bindings) (key : ProvisionId) (active : Interval)
    (tables : DeclarationTables E) (event : DeclarationEvent) : DeclarationTables E :=
  match event with
  | .binding name value =>
    (addDeclaration tables.1 (declarationNames a.name a.symbols name) ⟨key,value,a.domain,active⟩,tables.2)
  | .export name =>
    let entry : Export E := ⟨key,name,a.domain,active⟩
    (tables.1,addDeclaration tables.2.1 (declarationNames a.name a.symbols name) entry,tables.2.2)

private def declarationVisit (a : Article E Label Bindings) (key : ProvisionId)
    (tables : DeclarationTables E) (r : TimedRow Label Bindings) (active : Interval) :
    DeclarationTables E :=
  (declarationEvents r).foldl (declarationAdd a key active) tables

private theorem foldl_projection {S T A : Type} (step : S → A → S) (stepP : T → A → T)
    (projection : S → T) (commutes : ∀ s x, projection (step s x) = stepP (projection s) x)
    (initial : S) (rows : List A) :
    projection (rows.foldl step initial) = rows.foldl stepP (projection initial) := by
  induction rows generalizing initial with
  | nil => rfl
  | cons first rest ih =>
    simp only [List.foldl_cons, ih, commutes]

-- The actual Name.cmp is a transparent prefix-first lexicographic
-- comparator. Supply its missing elementary laws locally; no alternative
-- comparator, mathematical library, or unchecked assumption is introduced.
private theorem nameCmp_eq_iff : ∀ {a b : Lean.Name}, Lean.Name.cmp a b = .eq ↔ a = b
  | .anonymous, b => by cases b <;> simp [Lean.Name.cmp]
  | a, .anonymous => by cases a <;> simp [Lean.Name.cmp]
  | .num .., .str .. => by simp [Lean.Name.cmp]
  | .str .., .num .. => by simp [Lean.Name.cmp]
  | .num p i, .num q j => by
    simp only [Lean.Name.cmp]
    split <;> simp_all [nameCmp_eq_iff]
  | .str p i, .str q j => by
    simp only [Lean.Name.cmp]
    split <;> simp_all [nameCmp_eq_iff]

private theorem nameCmp_swap : ∀ a b : Lean.Name, Lean.Name.cmp a b = (Lean.Name.cmp b a).swap
  | .anonymous, b => by cases b <;> rfl
  | a, .anonymous => by cases a <;> rfl
  | .num .., .str .. => rfl
  | .str .., .num .. => rfl
  | .num p i, .num q j => by
    simp only [Lean.Name.cmp]
    rw [nameCmp_swap p q]
    cases Lean.Name.cmp q p
    · rfl
    · exact Std.OrientedOrd.eq_swap
    · rfl
  | .str p i, .str q j => by
    simp only [Lean.Name.cmp]
    rw [nameCmp_swap p q]
    cases Lean.Name.cmp q p
    · rfl
    · exact Std.OrientedOrd.eq_swap
    · rfl

private def nameLex {A : Type} [Ord A] (p q : Lean.Name) (x y : A) : Ordering :=
  match Lean.Name.cmp p q with
  | .eq => compare x y
  | other => other

private theorem nameLex_le_trans {A : Type} [Ord A] [Std.TransOrd A]
    (p q r : Lean.Name) (x y z : A)
    (prefixTrans : (Lean.Name.cmp p q).isLE → (Lean.Name.cmp q r).isLE → (Lean.Name.cmp p r).isLE)
    (left : (nameLex p q x y).isLE) (right : (nameLex q r y z).isLE) :
    (nameLex p r x z).isLE := by
  cases pq : Lean.Name.cmp p q with
  | eq =>
    have same := nameCmp_eq_iff.mp pq
    subst q
    have self : Lean.Name.cmp p p = .eq := nameCmp_eq_iff.mpr rfl
    cases pr : Lean.Name.cmp p r with
    | eq =>
      simp [nameLex, self, pr] at left right ⊢
      exact Std.TransOrd.isLE_trans left right
    | lt => simp [nameLex, pr]
    | gt => simp [nameLex, pr] at right
  | lt =>
    cases qr : Lean.Name.cmp q r with
    | eq =>
      have same := nameCmp_eq_iff.mp qr
      subst r
      simp [nameLex, pq]
    | lt =>
      have le : (Lean.Name.cmp p r).isLE := prefixTrans (by simp [pq]) (by simp [qr])
      have ne : Lean.Name.cmp p r ≠ .eq := by
        intro equal
        have same := nameCmp_eq_iff.mp equal
        subst r
        rw [nameCmp_swap p q, qr] at pq
        contradiction
      cases pr : Lean.Name.cmp p r <;> simp_all [nameLex]
    | gt => simp [nameLex, qr] at right
  | gt => simp [nameLex, pq] at left

private theorem nameCmp_le_trans : ∀ a b c : Lean.Name,
    (Lean.Name.cmp a b).isLE → (Lean.Name.cmp b c).isLE → (Lean.Name.cmp a c).isLE
  | .anonymous, b, c => by cases b <;> cases c <;> simp [Lean.Name.cmp]
  | .num .., .anonymous, c => by cases c <;> simp [Lean.Name.cmp]
  | .str .., .anonymous, c => by cases c <;> simp [Lean.Name.cmp]
  | .num .., .num .., .anonymous => by simp [Lean.Name.cmp]
  | .num .., .str .., .anonymous => by simp [Lean.Name.cmp]
  | .str .., .num .., .anonymous => by simp [Lean.Name.cmp]
  | .str .., .str .., .anonymous => by simp [Lean.Name.cmp]
  | .num .., .num .., .str .. => by simp [Lean.Name.cmp]
  | .num .., .str .., .num .. => by simp [Lean.Name.cmp]
  | .num .., .str .., .str .. => by simp [Lean.Name.cmp]
  | .str .., .num .., .num .. => by simp [Lean.Name.cmp]
  | .str .., .num .., .str .. => by simp [Lean.Name.cmp]
  | .str .., .str .., .num .. => by simp [Lean.Name.cmp]
  | .num p i, .num q j, .num r k =>
    nameLex_le_trans p q r i j k (nameCmp_le_trans p q r)
  | .str p i, .str q j, .str r k =>
    nameLex_le_trans p q r i j k (nameCmp_le_trans p q r)

local instance : Std.LawfulEqCmp Lean.Name.cmp where
  eq_of_compare := nameCmp_eq_iff.mp
  compare_self := nameCmp_eq_iff.mpr rfl

local instance : Std.TransCmp Lean.Name.cmp where
  eq_swap := nameCmp_swap _ _
  isLE_trans := nameCmp_le_trans _ _ _

private def prependAtOption {A : Type} (written needle : Lean.Name) (new : A)
    (rows : Option (List A)) : Option (List A) :=
  if Lean.Name.cmp written needle = .eq then some (new :: rows.getD []) else rows

private theorem prependAtOption_insert {A : Type}
    (table : Std.TreeMap Lean.Name (List A) Lean.Name.cmp)
    (written needle : Lean.Name) (new : A) :
    (table.insert written (new :: table.getD written []))[needle]? =
      prependAtOption written needle new table[needle]? := by
  rw [Std.TreeMap.getElem?_insert]
  by_cases same : Lean.Name.cmp written needle = .eq
  · have equal : written = needle := Std.LawfulEqCmp.eq_of_compare same
    subst written
    simp [prependAtOption,same,Std.TreeMap.getD_eq_getD_getElem?]
  · simp [prependAtOption,same]

private theorem addDeclaration_projectionOption {A : Type}
    (table : Std.TreeMap Lean.Name (List A) Lean.Name.cmp)
    (keys : List Lean.Name) (needle : Lean.Name) (value : A) :
    (addDeclaration table keys value)[needle]? =
      keys.foldl (fun rows key => prependAtOption key needle value rows) table[needle]? := by
  unfold addDeclaration
  exact foldl_projection
    (fun current key => current.insert key (value :: current.getD key []))
    (fun rows key => prependAtOption key needle value rows) (fun current => current[needle]?)
    (fun current key => prependAtOption_insert current key needle value) table keys

private abbrev DeclarationProjection (E : Type) :=
  Option (List (DefinitionAt E)) × Option (List (Export E)) × Lean.Name

private def declarationProject (needle : Lean.Name) (caller : ProvisionId)
    (tables : DeclarationTables E) : DeclarationProjection E :=
  (tables.1[needle]?,tables.2.1[needle]?,tables.2.2.getD caller.key .anonymous)

private def declarationAddProjected (needle : Lean.Name) (a : Article E Label Bindings)
    (key : ProvisionId) (active : Interval) (value : DeclarationProjection E)
    (event : DeclarationEvent) : DeclarationProjection E :=
  match event with
  | .binding name binding =>
    let entry : DefinitionAt E := ⟨key,binding,a.domain,active⟩
    let defs := (declarationNames a.name a.symbols name).foldl (fun rows n => prependAtOption n needle entry rows) value.1
    (defs,value.2)
  | .export name =>
    let entry : Export E := ⟨key,name,a.domain,active⟩
    let exports := (declarationNames a.name a.symbols name).foldl (fun rows n => prependAtOption n needle entry rows) value.2.1
    (value.1,exports,value.2.2)

private theorem declarationAdd_projection (needle : Lean.Name) (caller : ProvisionId)
    (a : Article E Label Bindings) (key : ProvisionId) (active : Interval)
    (tables : DeclarationTables E) (event : DeclarationEvent) :
    declarationProject needle caller (declarationAdd a key active tables event) =
      declarationAddProjected needle a key active (declarationProject needle caller tables) event := by
  cases event with
  | binding name value =>
    simp [declarationProject, declarationAdd, declarationAddProjected, addDeclaration_projectionOption]
  | «export» name =>
    simp [declarationProject, declarationAdd, declarationAddProjected, addDeclaration_projectionOption]

private def declarationVisitProjected (needle : Lean.Name) (a : Article E Label Bindings)
    (key : ProvisionId) (value : DeclarationProjection E) (r : TimedRow Label Bindings) (active : Interval) :
    DeclarationProjection E :=
  (declarationEvents r).foldl (declarationAddProjected needle a key active) value

private theorem declarationVisit_projection (needle : Lean.Name) (caller : ProvisionId)
    (a : Article E Label Bindings) (key : ProvisionId)
    (tables : DeclarationTables E) (r : TimedRow Label Bindings) (active : Interval) :
    declarationProject needle caller (declarationVisit a key tables r active) =
      declarationVisitProjected needle a key (declarationProject needle caller tables) r active :=
  foldl_projection (declarationAdd a key active) (declarationAddProjected needle a key active)
    (declarationProject needle caller) (declarationAdd_projection needle caller a key active)
    tables (declarationEvents r)

private def declarationSentence {S : Type}
    (start : S → Article E Label Bindings → Sentence Label Bindings → S)
    (visit : Article E Label Bindings → ProvisionId → S → TimedRow Label Bindings → Interval → S)
    (state : S) (a : Article E Label Bindings) (sentence : Sentence Label Bindings) :
    Except Failure S := do
  let (pending,updated) ← declarationWalk (visit a (a.key sentence.owner))
    [(a.scope.intersect sentence.scope,1)] (start state a sentence) sentence.rows.reverse
  if !pending.isEmpty then throw .invalidTree
  return updated

private theorem declarationSentence_project {S T : Type}
    (start : S → Article E Label Bindings → Sentence Label Bindings → S)
    (visit : Article E Label Bindings → ProvisionId → S → TimedRow Label Bindings → Interval → S)
    (startP : T → Article E Label Bindings → Sentence Label Bindings → T)
    (visitP : Article E Label Bindings → ProvisionId → T → TimedRow Label Bindings → Interval → T)
    (projection : S → T)
    (startEq : ∀ state a sentence, projection (start state a sentence) = startP (projection state) a sentence)
    (visitEq : ∀ a key state row active, projection (visit a key state row active) =
      visitP a key (projection state) row active)
    (state : S) (a : Article E Label Bindings) (sentence : Sentence Label Bindings) :
    (declarationSentence start visit state a sentence).map projection =
      declarationSentence startP visitP (projection state) a sentence := by
  have projected := declarationWalk_project (visit a (a.key sentence.owner))
    (visitP a (a.key sentence.owner)) projection (visitEq a (a.key sentence.owner))
    [(a.scope.intersect sentence.scope,1)] (start state a sentence) sentence.rows.reverse
  rw [startEq] at projected
  simp only [declarationSentence]
  rw [← projected]
  cases declarationWalk (visit a (a.key sentence.owner))
    [(a.scope.intersect sentence.scope,1)] (start state a sentence) sentence.rows.reverse with
  | error issue => rfl
  | ok pair =>
    obtain ⟨pending,updated⟩ := pair
    by_cases empty : pending.isEmpty
    · simp [bind, Except.bind, Except.map, empty]; rfl
    · simp [bind, Except.bind, Except.map, empty]; rfl

private theorem declarationFold_project {S T A : Type}
    (step : S → A → Except Failure S) (stepP : T → A → Except Failure T)
    (projection : S → T)
    (commutes : ∀ state a, (step state a).map projection = stepP (projection state) a)
    (state : S) (rows : List A) :
    (rows.foldlM step state).map projection = rows.foldlM stepP (projection state) := by
  induction rows generalizing state with
  | nil => rfl
  | cons row rest ih =>
    simp only [List.foldlM_cons]
    rw [← commutes]
    cases step state row with
    | error issue => rfl
    | ok next =>
      simp only [bind, Except.bind, Except.map]
      exact ih next

private def declarationTraverse {S : Type}
    (start : S → Article E Label Bindings → Sentence Label Bindings → S)
    (visit : Article E Label Bindings → ProvisionId → S → TimedRow Label Bindings → Interval → S)
    (state : S) (articles : List (Article E Label Bindings)) : Except Failure S :=
  articles.foldlM (fun current a =>
    a.sentences.foldlM (fun current sentence => declarationSentence start visit current a sentence) current) state

private theorem declarationTraverse_project {S T : Type}
    (start : S → Article E Label Bindings → Sentence Label Bindings → S)
    (visit : Article E Label Bindings → ProvisionId → S → TimedRow Label Bindings → Interval → S)
    (startP : T → Article E Label Bindings → Sentence Label Bindings → T)
    (visitP : Article E Label Bindings → ProvisionId → T → TimedRow Label Bindings → Interval → T)
    (projection : S → T)
    (startEq : ∀ state a sentence, projection (start state a sentence) = startP (projection state) a sentence)
    (visitEq : ∀ a key state row active, projection (visit a key state row active) =
      visitP a key (projection state) row active)
    (state : S) (articles : List (Article E Label Bindings)) :
    (declarationTraverse start visit state articles).map projection =
      declarationTraverse startP visitP (projection state) articles := by
  unfold declarationTraverse
  apply declarationFold_project
  intro current a
  apply declarationFold_project
  intro current sentence
  exact declarationSentence_project start visit startP visitP projection startEq visitEq current a sentence

private def declarationStart (tables : DeclarationTables E) (a : Article E Label Bindings)
    (sentence : Sentence Label Bindings) : DeclarationTables E :=
  (tables.1,tables.2.1,tables.2.2.insert (a.key sentence.owner).key (a.symbols ++ sentence.owner))

private def declarationStartProjected (caller : ProvisionId) (value : DeclarationProjection E)
    (a : Article E Label Bindings) (sentence : Sentence Label Bindings) : DeclarationProjection E :=
  (value.1,value.2.1,
    if compare (a.key sentence.owner).key caller.key = .eq then a.symbols ++ sentence.owner else value.2.2)

private theorem declarationStart_projection (needle : Lean.Name) (caller : ProvisionId)
    (tables : DeclarationTables E) (a : Article E Label Bindings) (sentence : Sentence Label Bindings) :
    declarationProject needle caller (declarationStart tables a sentence) =
      declarationStartProjected caller (declarationProject needle caller tables) a sentence := by
  simp [declarationProject, declarationStart, declarationStartProjected, Std.TreeMap.getD_insert]

/-- Same original traversal, actual map inserts. -/
private def declarations (articles : List (Article E Label Bindings)) :
    Except Failure (DeclarationTables E) :=
  declarationTraverse declarationStart declarationVisit ({},{},{}) articles

/-- A closed source-geometry success test traverses the same checked tree rows
but never evaluates unrelated declaration bindings, export indexes or aliases.
It is used only by proofs of registration completeness. -/
def declarationGeometryValid (articles : List (Article E Label Bindings)) : Bool :=
  (declarationTraverse (fun _ _ _ => ()) (fun _ _ _ _ _ => ()) () articles).isOk

/-- Local geometry checks compose exactly over the original unit-state fold. -/
theorem declarationGeometryValid_cons (first : Article E Label Bindings)
    (rest : List (Article E Label Bindings)) :
    declarationGeometryValid (first :: rest) =
      (declarationGeometryValid [first] && declarationGeometryValid rest) := by
  unfold declarationGeometryValid declarationTraverse
  simp only [List.foldlM_cons, List.foldlM_nil]
  cases h : first.sentences.foldlM (fun current sentence =>
    declarationSentence (fun _ _ _ => ()) (fun _ _ _ _ _ => ()) current first sentence) () with
  | error issue => rfl
  | ok value => cases value; rfl

-- Actual name-specific proof projection. The complete runtime maps are not
-- normalized; only matching definition/export facts and the caller scope
-- survive in the proof expression.
theorem declarations_projection (articles : List (Article E Label Bindings))
    (needle : Lean.Name) (caller : ProvisionId) :
    (declarations articles).map (declarationProject needle caller) =
      declarationTraverse (declarationStartProjected caller) (declarationVisitProjected needle)
        (declarationProject needle caller (({}, {}, {}) : DeclarationTables E)) articles :=
  declarationTraverse_project declarationStart declarationVisit
    (declarationStartProjected caller) (declarationVisitProjected needle) (declarationProject needle caller)
    (declarationStart_projection needle caller) (declarationVisit_projection needle caller)
    ({},{},{}) articles

theorem declarations_complete (articles : List (Article E Label Bindings))
    (valid : declarationGeometryValid articles = true) :
    ∃ tables, declarations articles = .ok tables := by
  have projected := declarationTraverse_project declarationStart declarationVisit
    (fun _ _ _ => ()) (fun _ _ _ _ _ => ()) (fun _ => ()) (fun _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl) ({},{},{}) articles
  change (declarations articles).map (fun _ => ()) = _ at projected
  unfold declarationGeometryValid at valid
  rw [← projected] at valid
  cases h : declarations articles with
  | error issue => simp [h, Except.map, Except.isOk, Except.toBool] at valid
  | ok tables => exact ⟨tables,rfl⟩

private def destinationList (rows : List (Export E)) (edition : E) :
    List (ProvisionId × Lean.Name) :=
  ((scopedRows rows Export.domain Export.scope edition).map fun e => (e.key,e.name)).eraseDups

private theorem destinationList_original (rows : List (Export E)) (edition : E) :
    destinationList rows edition =
      (rows.filterMap fun e =>
        if (e.domain.ordinal? edition).any e.scope.contains then some (e.key,e.name) else none).eraseDups := by
  unfold destinationList scopedRows
  congr 1
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    cases h : (row.domain.ordinal? edition).any row.scope.contains <;> simp [h,ih]

private def destinations (exports : Exports E) (edition : E) (name : Lean.Name) :
    List (ProvisionId × Lean.Name) :=
  destinationList (exports.getD name []) edition

private abbrev PreparedExports (E : Type) := ScopedTable Lean.Name E (Export E) Lean.Name.cmp

private def preparedDestinations (prepared : PreparedExports E) (edition : E) (name : Lean.Name) :
    List (ProvisionId × Lean.Name) :=
  ((prepared.read name edition).map fun row => (row.key,row.name)).eraseDups

private theorem preparedDestinations_exact (exports : Exports E) (edition : E) (name : Lean.Name) :
    preparedDestinations (prepareScopedTable exports Export.domain Export.scope) edition name =
      destinations exports edition name := by
  unfold preparedDestinations destinations destinationList
  rw [prepareScopedTable_exact]

/-- Postorder makes the selected subtree contiguous. Visit its tokens only,
without allocating a character list for the entire sentence per field. -/
def Cursor.spelling (c : Cursor selected) : String := Id.run do
  if let .token word := c.node.row.shape then return word
  let mut pieces := []
  for i in [c.node.start:c.id] do
    let some node := selected.record.tree.index.nodes[i]? | return ""
    if let .token word := node.row.shape then pieces := word :: pieces
  return String.join pieces.reverse

/-- Discontinuous names are discovery expressions, never contiguous
quotations. A selector names a whole child or one direct conjunct of
a shared-head modifier. No text search through unrelated descendants. -/
private def Cursor.segmentParts (c : Cursor selected) (name : Lean.Name) :
    Except Failure (List (Cursor selected)) := do
  let specs := c.node.row.grammar.segments.filter (·.1 == name)
  if specs.isEmpty then return []
  let [(_,selectors)] := specs | throw .conflict
  unless selectors.length ≥ 2 do throw .wrongSource
  let some parts := c.children | throw .invalidTree
  let mut choices := []
  for part in parts do
    choices := part :: choices
    if !part.adjunct then continue
    let some members := part.children | throw .invalidTree
    let words := members.filter fun m =>
      m.terminal != some (.lex .PART) && m.terminal != some (.lex .SCONJ)
    if let some layout := Cursor.directLayout words (fun _ => true) then
      if layout.shared.isEmpty then
        for i in layout.members do
          let some member := words[i]? | throw .invalidTree
          choices := member :: choices
  let mut result := []
  let mut stop := c.node.first
  for text in selectors do
    let [member] := choices.filter (·.spelling == text) | throw .wrongSource
    if [some (.lex .PUNCT), some (.lex .CCONJ), some (.lex .SCONJ)].contains member.terminal then
      throw .wrongSource
    unless stop ≤ member.node.first && !text.isEmpty do throw .wrongSource
    result := member :: result
    stop := member.node.stop
  return result.reverse

structure TermOccurrence (s : Selected db key) (name : Lean.Name) where
  private mk ::
  origin : Cursor s
  segments : List (Cursor s)
  unique : s.record.tree.index.terms[name]? = some [origin.id]
  declared : name ∈ origin.node.row.exports

def TermOccurrence.spelling {name : Lean.Name} (t : TermOccurrence selected name) : String :=
  if t.segments.isEmpty then t.origin.spelling else String.join (t.segments.map Cursor.spelling)

def Selected.term (s : Selected db key) (name : Lean.Name) :
    Except Failure (TermOccurrence s name) := do
  match unique : s.record.tree.index.terms[name]? with
  | some [id] =>
    match h : s.record.tree.index.nodes[id]? with
    | some node =>
      if declared : name ∈ node.row.exports then
        let c : Cursor s := ⟨id,node,h⟩
        return ⟨c,← c.segmentParts name,unique,declared⟩
      else throw .invalidTree
    | none => throw .invalidTree
  | none | some [] => throw .missingField
  | _ => throw .conflict

/-- A unique prepared source occurrence and its checked segments construct
the same success result as the ordinary term-selection API. No fresh search
or whole registry normalization is needed for this proof. -/
theorem Selected.term_fromOccurrence (s : Selected db key) (name : Lean.Name)
    (c : Cursor s) (segments : List (Cursor s))
    (unique : s.record.tree.index.terms[name]? = some [c.id])
    (declared : name ∈ c.node.row.exports)
    (checkedSegments : c.segmentParts name = .ok segments) :
    s.term name = .ok (⟨c,segments,unique,declared⟩ : TermOccurrence s name) := by
  cases c with
  | mk id node located =>
    change s.record.tree.index.terms[name]? = some [id] at unique
    change name ∈ node.row.exports at declared
    simp only [Selected.term]
    split
    · rename_i actualId indexHit
      have sameId : actualId = id := (List.cons.inj (Option.some.inj (indexHit.symm.trans unique))).1
      subst actualId
      split
      · rename_i actualNode nodeHit
        have sameNode : actualNode = node := Option.some.inj (nodeHit.symm.trans located)
        subst actualNode
        rw [dite_eq_left declared, checkedSegments]
        rfl
      · simp_all
    all_goals simp_all

/-- The common contiguous term case is still checked on the actual occurrence;
a claimed segmented declaration cannot use this simpler proof entrance. -/
theorem Selected.term_fromContiguousOccurrence (s : Selected db key) (name : Lean.Name)
    (c : Cursor s)
    (unique : s.record.tree.index.terms[name]? = some [c.id])
    (declared : name ∈ c.node.row.exports)
    (noSegments : c.node.row.grammar.segments.filter (·.1 == name) = []) :
    s.term name = .ok (⟨c,[],unique,declared⟩ : TermOccurrence s name) := by
  apply Selected.term_fromOccurrence
  simp [Cursor.segmentParts, noSegments]; rfl

/-- A proof-facing exact contiguous occurrence, using the already checked
cursor, actual exported name, and absence of segmented source. This is not
an alternative term reader; its ordinary result is proven below. -/
def TermOccurrence.checkedContiguous (s : Selected db key) (name : Lean.Name)
    (c : Cursor s) (unique : s.record.tree.index.terms[name]? = some [c.id])
    (declared : name ∈ c.node.row.exports)
    (_noSegments : c.node.row.grammar.segments.filter (·.1 == name) = []) :
    TermOccurrence s name := ⟨c,[],unique,declared⟩

theorem Selected.term_checkedContiguous (s : Selected db key) (name : Lean.Name)
    (c : Cursor s) (unique : s.record.tree.index.terms[name]? = some [c.id])
    (declared : name ∈ c.node.row.exports)
    (noSegments : c.node.row.grammar.segments.filter (·.1 == name) = []) :
    s.term name = .ok (TermOccurrence.checkedContiguous s name c unique declared noSegments) :=
  s.term_fromContiguousOccurrence name c unique declared noSegments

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
        (fun link => match link with | .alias .. => true | _ => false) ||
        !(namedCitations current.node.row).isEmpty then return current
    let parts ← current.children
    let [head] := parts.filter (fun part =>
      let g := part.node.row.grammar
      g.dependency.isNone && !g.adjunction &&
        ![UD.UPOS.PUNCT,.CCONJ,.PART].contains g.pos) | none
    current := head
  none

-- First iteration of the existing head walk stops on its exact declared
-- local source. The positive fuel is structural; no tree is expanded.
private theorem Cursor.head_ofLocal (c : Cursor source)
    (present : (c.node.row.value.isSome || c.node.row.grammar.references.any
      (fun link => match link with | .alias .. => true | _ => false) ||
      !(namedCitations c.node.row).isEmpty) = true) : c.head = some c := by
  have stop := present
  simp at stop
  simp [Cursor.head,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
    List.range'_succ,List.forIn_cons,stop] <;> rfl

/-- Two exact iterations of the ordinary head walk: a local unmodeled
constituent with one legitimate head child, whose actual payload is direct.
No arbitrary descendant, dependent or local declaration is bypassed. -/
theorem Cursor.head_fromUniqueDirectChild (c child : Cursor source)
    (fuel : 2 ≤ c.id - c.node.start + 1)
    (noDirect : c.node.row.value.isSome = false)
    (noReferences : c.node.row.grammar.references = [])
    (parts : List (Cursor source)) (actualParts : c.children = some parts)
    (unique : parts.filter (fun part =>
      let g := part.node.row.grammar
      g.dependency.isNone && !g.adjunction &&
        ![UD.UPOS.PUNCT,.CCONJ,.PART].contains g.pos) = [child])
    (direct : child.node.row.value.isSome = true) : c.head = some child := by
  obtain ⟨remaining,extent⟩ := Nat.exists_eq_add_of_le fuel
  have steps : c.id - c.node.start + 1 = remaining + 2 := by omega
  simp at unique
  simp [Cursor.head,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
    steps,Nat.add_assoc,List.range'_succ,List.forIn_cons,noDirect,noReferences,
    namedCitations,actualParts,unique,direct] <;> rfl

theorem Cursor.head_fromDirect (c : Cursor source) (present : c.node.row.value.isSome = true) :
    c.head = some c :=
  c.head_ofLocal (by simp [present])

theorem Cursor.head_fromAlias (c : Cursor source)
    (present : c.node.row.grammar.references.any
      (fun link => match link with | .alias .. => true | _ => false) = true) :
    c.head = some c :=
  c.head_ofLocal (by simp [present])

/-- Resolve only the actual declaration payloads on the selected lexical
head, including a uniquely named citation when no local model is present.
Different semantic payload kinds can coexist, but ambiguity or an
unresolved declaration never becomes absence. -/
private def Cursor.payloadsUsing {α : Type} (c : Cursor source)
    (directValue : SourcePayloadBinding → α) (resolvedValue : α → SourcePayloadBinding)
    (aliasValue : Lean.Name → Except Failure α) : Except Failure (List α) := do
  let some h := c.head | throw .missingField
  let aliases := h.node.row.grammar.references.filterMap fun link =>
    match link with | .alias name _ _ => some name | _ => none
  unless aliases.Nodup do throw .conflict
  let direct := (h.node.row.value.getD []).map directValue
  -- Existing explicit local semantic models still control their own payload.
  -- A pure named citation projects only its unique registered value, never a
  -- guessed value from a neighboring node or an unregistered term.
  let sources ← if direct.isEmpty && aliases.isEmpty then
      match namedCitations h.node.row with
      | [] => pure []
      | [(name,_)] => pure [name]
      | _ => throw .conflict
    else pure aliases
  let resolved : List α ← sources.mapM fun name => do
    unless h.node.row.names.contains name do throw .wrongSource
    aliasValue name
  let values := direct ++ resolved
  let declarations : List Lean.Name := values.filterMap (fun value => (resolvedValue value).declaration)
  unless declarations.Nodup do throw .conflict
  return values

/-- Ordinary queries keep their existing resolver and payload type. -/
def Cursor.semanticPayloads (c : Cursor source) : Except Failure (List SourcePayloadBinding) :=
  c.payloadsUsing (fun value => value) (fun value => value) (fun name => do
    let [value] ← registry.model key source.edition name | throw .conflict
    pure value)

/-- A single actual named alias is a proof of the same semantic reader,
not a replacement value. Its registered model callback and source-head
geometry must both have been checked. -/
theorem Cursor.semanticPayloads_fromAlias (c head : Cursor source)
    (name : Lean.Name) (value : SourcePayloadBinding)
    (actualHead : c.head = some head)
    (aliases : (head.node.row.grammar.references.filterMap fun link =>
      match link with | .alias n _ _ => some n | _ => none) = [name])
    (noDirect : head.node.row.value.getD [] = [])
    (named : head.node.row.names.contains name = true)
    (resolved : registry.model key source.edition name = .ok [value]) :
    c.semanticPayloads = .ok [value] := by
  have member : name ∈ head.node.row.names := List.contains_iff_mem.mp named
  have pureOk {A : Type} (x : A) : (pure x : Except Failure A) = .ok x := rfl
  cases declaration : value.declaration <;>
    simp [Cursor.semanticPayloads,Cursor.payloadsUsing,actualHead,aliases,noDirect,member,resolved,
      pureOk,List.mapM_cons,bind,Except.bind,declaration] <;> rfl

/-- A unique direct source payload is read without a model callback. -/
theorem Cursor.semanticPayloads_fromDirect (c head : Cursor source) (value : SourcePayloadBinding)
    (actualHead : c.head = some head)
    (aliases : (head.node.row.grammar.references.filterMap fun link =>
      match link with | .alias n _ _ => some n | _ => none) = [])
    (direct : head.node.row.value = some [value]) :
    c.semanticPayloads = .ok [value] := by
  have pureOk {A : Type} (x : A) : (pure x : Except Failure A) = .ok x := rfl
  cases declaration : value.declaration <;>
    simp [Cursor.semanticPayloads,Cursor.payloadsUsing,actualHead,aliases,direct,
      pureOk,List.mapM_cons,bind,Except.bind,declaration] <;> rfl

/-- A review query requests provenance through the same actual selected head
and alias lookup. A raw archive without trace metadata does not claim one. -/
def Cursor.semanticPayloadsWithOrigin (c : Cursor source) :
    Except Failure (List (ModelResolution SourcePayloadBinding)) :=
  c.payloadsUsing (fun value => ⟨value,[]⟩) (·.value) (fun name => do
    match registry.modelWithOrigin with
    | none =>
      let [value] ← registry.model key source.edition name | throw .conflict
      pure ⟨value,[]⟩
    | some resolver =>
      let result ← resolver key source.edition name
      let [value] := result.value | throw .conflict
      pure ⟨value,result.steps⟩)

def Cursor.bound (c : Cursor source) : Except Failure SourcePayloadBinding := do
  let values ← c.semanticPayloads
  let [value] := values | throw (if values.isEmpty then .missingField else .conflict)
  return value

/-- A consumer can ask one semantic type of a multi-payload lexical
occurrence. A second matching meaning is a conflict, not a default. -/
def Cursor.semanticMeaning {α : Type} (c : Cursor source)
    (read : SourceAtomicMeaning → Option α) : Except Failure α := do
  let values ← c.semanticPayloads
  let results := values.filterMap (fun value => value.meaning.bind read)
  let [value] := results | throw (if results.isEmpty then .missingField else .conflict)
  return value
def Cursor.binding (c : Cursor source) : Option SourcePayloadBinding :=
  c.bound.toOption

/-- Exact local declaration boundary. A bare constituent is not a semantic
source simply because its unique child has a value. A declared but
unresolved alias, on the other hand, is not an absent payload. -/
private def Cursor.localRolePayloads (c : Cursor source) :
    Except Failure (List SourcePayloadBinding) :=
  if c.node.row.value.isSome || c.node.row.grammar.references.any (fun link =>
      match link with | .alias .. => true | _ => false) || !(namedCitations c.node.row).isEmpty then
    c.semanticPayloads
  else .ok []

/-- Actual role sources chosen by the shared nominal/predicate geometry.
A phrasal role may carry its own payload or an immediate lexical payload;
a nested clause or unrelated sibling never donates a typed meaning.
Resolve actual local declarations through the same canonical semantic
reader. A missing/ambiguous declaration cannot turn another value into
the unique answer. Direct payloads need no model callback. -/
def Cursor.roleMeaningsIn (nodes : List (Cursor source)) (role : UD.DepRel)
    (accept : SourceAtomicMeaning → Bool) : Except Failure (List (Cursor source × SourcePayloadBinding)) := do
  let groups ← (nodes.filter (·.node.row.grammar.dependency == some role)).mapM fun node => do
    let some children := node.children | throw .invalidTree
    let sources := node :: (children.filter fun child =>
      child.node.children.isEmpty &&
      child.node.row.grammar.category == node.node.row.grammar.category &&
      child.node.row.grammar.dependency.isNone)
    let entries ← sources.mapM fun actual => do
      let values ← actual.localRolePayloads
      return (values.filter fun binding => binding.meaning.any accept).map (fun binding => (actual,binding))
    return entries.flatten
  return groups.flatten

/-- Reuse a verified local payload at its actual terminal role
occurrence in the original role reader. The caller's predicate still
decides whether the typed meaning is retained. -/
theorem Cursor.roleMeaningsIn_directLeaf (c : Cursor source) (role : UD.DepRel)
    (accept : SourceAtomicMeaning → Bool) (value : SourcePayloadBinding)
    (dependency : c.node.row.grammar.dependency = some role)
    (terminal : c.node.children = [])
    (declared : c.node.row.value.isSome = true)
    (resolved : c.semanticPayloads = .ok [value]) :
    Cursor.roleMeaningsIn [c] role accept =
      .ok (([value].filter (fun binding => binding.meaning.any accept)).map
        (fun binding => (c,binding))) := by
  have children : c.children = some [] := by simp [Cursor.children,terminal]
  have pureOk {A : Type} (x : A) : (pure x : Except Failure A) = .ok x := rfl
  simp [Cursor.roleMeaningsIn,Cursor.localRolePayloads,dependency,children,declared,
    resolved,List.mapM_cons,pureOk,bind,Except.bind] <;> rfl

def Cursor.uniqueRoleMeaningIn (nodes : List (Cursor source)) (role : UD.DepRel)
    (accept : SourceAtomicMeaning → Bool) : Except Failure (Option (Cursor source × SourcePayloadBinding)) := do
  match ← Cursor.roleMeaningsIn nodes role accept with
  | [] => return none
  | [value] => return some value
  | _ => throw .conflict

/-- A typed universal determiner scopes over the following conjuncts.
Keep that determiner on the parent and use the ordinary coordination grammar.

The quantifier belongs to its outer nominal constituent. A single
nested explicit group may carry the actual member list; the marker remains
an independent source occurrence and cannot be reassigned to a member. -/
def Cursor.universalGroupWithMarker (c : Cursor source) : Option (Cursor source × Group source) := do
  let quantifier :: rest ← c.children | none
  guard (quantifier.node.row.grammar.category == .lex .DET &&
    [none,some UD.DepRel.det].contains quantifier.node.row.grammar.dependency &&
    (← quantifier.binding).meaning == some (.quantifier .universal))
  let group ← (c.groupOf rest).orElse fun _ => do
    -- The same adjunct predicate used by directLayout: a contiguous,
    -- explicitly attached prefix may precede one nested marked group.
    -- No competing head or unmatched case particle is skipped.
    let shared := rest.takeWhile Cursor.adjunct
    let [nested] := rest.drop shared.length | none
    let pos := c.node.row.grammar.pos
    let parent := if [UD.UPOS.PROPN,.PRON].contains pos then UD.UPOS.NOUN else pos
    guard (nested.node.row.grammar.dependency.isNone && !nested.node.row.grammar.adjunction &&
      nested.node.row.group.isSome && coordinationCompatible parent nested.node.row.grammar.pos)
    let group ← nested.projectedGroup
    return { group with modifiers := shared ++ group.modifiers }
  return (quantifier,group)

def Cursor.universalGroup (c : Cursor source) : Option (Group source) :=
  (c.universalGroupWithMarker).map Prod.snd

def Cursor.identity (c : Cursor source) : Option Objects.ObjectId := do
  (← c.binding).identity

def Cursor.modality (c : Cursor source) : Option NKind := do
  match (← c.binding).meaning with
  | some (.modality kind) | some (.simpleEffect kind) | some (.relationalEffect kind _) => some kind
  | _ => none

/-- Exact selected head payload supplies the same modality for its
governing syntactic constituent. No default inference from a nearby word. -/
theorem Cursor.modality_fromHeadDirectPayload (c head : Cursor source)
    (value : SourcePayloadBinding) (kind : NKind)
    (actualHead : c.head = some head)
    (aliases : (head.node.row.grammar.references.filterMap fun link =>
      match link with | .alias n .. => some n | _ => none) = [])
    (direct : head.node.row.value = some [value])
    (meaning : value.meaning = some (.modality kind)) : c.modality = some kind := by
  have payload := c.semanticPayloads_fromDirect head value actualHead aliases direct
  have pureOk {A : Type} (x : A) : (pure x : Except Failure A) = .ok x := rfl
  simp [Cursor.modality,Cursor.binding,Cursor.bound,payload,meaning,Except.toOption,
    pureOk,bind,Except.bind,Option.bind] <;> rfl

/-- Read an explicitly modeled modality from the same actual direct payload.
The local head and absence of alias evidence are required; no registry
model, additional candidate, or inferred effect can replace the payload. -/
theorem Cursor.modality_fromDirectPayload (c : Cursor source) (value : SourcePayloadBinding)
    (kind : NKind)
    (aliases : (c.node.row.grammar.references.filterMap fun link =>
      match link with | .alias n _ _ => some n | _ => none) = [])
    (direct : c.node.row.value = some [value])
    (meaning : value.meaning = some (.modality kind)) : c.modality = some kind := by
  have head := c.head_fromDirect (by rw [direct]; rfl)
  exact c.modality_fromHeadDirectPayload c value kind head aliases direct meaning

def Cursor.operation (c : Cursor source) : Except Failure SourceOperation := do
  let some (.operation op) := (← c.bound).meaning | throw .missingField
  return op

/-- Read only an explicit annotation at this occurrence. Projecting a
head here could leak the first conjunct's modality into its siblings. -/
def Cursor.annotatedModal (c : Cursor source) : Bool :=
  (c.node.row.value.isSome || c.node.row.grammar.references.any
    (fun link => match link with | .alias .. => true | _ => false)) && c.modality.isSome

/-- Only an explicitly marked operator can govern an independent clause. -/
def Cursor.normativeOperator (c : Cursor source) : Bool :=
  c.annotatedModal &&
    c.modality.any (fun kind => match kind with
      | .prohibition | .duty | .right | .permission | .power => true
      | .exemption | .definition | .penalty | .effect | .procedure | .purpose | .other => false)

/-- An explicitly marked local modal belongs to one actual predicate host. -/
def Cursor.localAuxiliaryModal (part : Cursor source) : Bool :=
  let label := part.node.row.grammar
  let auxiliary := (label.category == .lex .AUX &&
      (label.dependency.isNone || label.dependency == some .aux)) ||
    (label.dependency == some .aux && (label.category == .lex .VERB ||
      (label.category == .lex .NOUN && part.normativeOperator)))
  auxiliary && !label.adjunction && part.annotatedModal

/-- A named content occurrence can be nominal or verbal. Its legal position
and the conduct itself have different identities. -/
structure AscribedContent (s : Selected registry key) where
  occurrence : Cursor s
  action : Objects.ObjectId
  identity : Objects.ObjectId

private def ascribedContent (member : Cursor source) : Option (AscribedContent source) := do
  guard (member.node.children.isEmpty &&
    [.lex .NOUN,.lex .VERB].contains member.node.row.grammar.category)
  let some bindings := member.node.row.value | none
  let [act] := bindings.filter (·.referent.isNone) | none
  let [right] := bindings.filter (·.referent.isSome) | none
  let action ← act.identity
  let identity ← right.identity
  guard (act.meaning.isNone && right.meaning.isNone &&
    right.referent == some (.object identity) && action != identity)
  return ⟨member,action,identity⟩

/-- Each ascribed position retains its occurrence and only those modifiers
whose distribution is established for this member. -/
structure Position (s : Selected registry key) where
  holder : Cursor s
  verb : Cursor s
  nominal : Cursor s
  kind : NKind
  modifiers : List (Cursor s)
  content : Option (AscribedContent s) := none

/-- In a coordinated relative clause, position identities belong to the
individual activities. The single nominal head supplies their shared kind. -/
private def sharedPositions (frame : Frame source) (verb : Cursor source) :
    Option (List (Position source)) := do
  let [acl,head] ← frame.object.children | none
  guard (frame.object.node.row.grammar.category == .lex .NOUN &&
    acl.node.row.grammar.adjunction && acl.node.row.grammar.dependency == some .acl &&
    acl.node.row.grammar.category == .lex .VERB && head.node.children.isEmpty &&
    head.node.row.grammar.category == .lex .NOUN && head.node.row.grammar.dependency.isNone)
  guard (!head.node.row.grammar.adjunction && acl.node.row.input.isNone)
  let values ← head.node.row.value
  let [kind] := values.filterMap (fun v => match v.meaning with
    | some (.modality k) => some k | _ => none) | none
  guard (kind.isAscribablePosition && (values.filter (·.meaning.isSome)).length == 1)
  let part :: rest := (← acl.children).reverse | none
  guard (part.node.row.grammar.category == .lex .PART && part.node.children.isEmpty)
  for ref in part.node.row.grammar.references do
    let .term target := ref | none
    guard (head.node.row.names.contains target)
  let children := rest.reverse
  let layout ← Cursor.directLayout children fun child =>
    [.lex .NOUN,.lex .VERB].contains child.node.row.grammar.category
  guard layout.shared.isEmpty
  let mut result : List (Position source) := []
  let mut seen : Std.TreeSet String := {}
  for index in layout.members do
    let content ← ascribedContent (← children[index]?)
    guard (!seen.contains content.identity.key)
    seen := seen.insert content.identity.key
    result := ⟨frame.subject,verb,head,kind,[],some content⟩ :: result
  return result.reverse

/-- Direct coordinated ascription. It does not decide membership, applicability,
performance or the content of a collective attachment. -/
private def Frame.ascribedPositions (frame : Frame source) : Option (List (Position source)) := do
  let verb ← frame.predicate.head
  let .ascription .ascribes ← (← verb.binding).meaning | none
  -- A competing local modal is not a separate historical reading.
  guard (!frame.predicate.annotatedModal &&
    !(frame.predicate.children.getD []).any Cursor.localAuxiliaryModal)
  if let some group := frame.object.projectedGroup then
    -- Memberwise normative positions cannot silently discard actual common
    -- content whose attachment distribution is collective or unresolved.
    guard (group.modifiers.all (fun modifier =>
      modifier.node.row.grammar.distribution == .distributive))
    return ← group.members.mapM fun member => do
      -- A distributive adjunct on an individual constituent is not evidence
      -- that its content was attached to this outer coordination.
      let parts ← member.children
      guard (!parts.any (fun part => part.adjunct &&
        part.node.row.grammar.distribution == .distributive))
      return ⟨frame.subject, verb, member, ← member.modality, ← group.modifiersFor member, none⟩
  if let some positions := sharedPositions frame verb then return positions
  -- A single real nominal may carry its own norm without an invented
  -- position identity. Do not collapse a failed named-position derivation
  -- to this reading: an explicit named position must be checked as such.
  guard (frame.subject.node.row.grammar.dependency == some .nsubj &&
    frame.object.node.row.grammar.category == .lex .NOUN)
  for id in [frame.object.node.start:frame.object.id+1] do
    let occurrence ← Cursor.at? source id
    guard (!(occurrence.node.row.value.any fun values => values.any fun value =>
      value.meaning.isNone && value.identity.isSome &&
      value.referent == value.identity.map Objects.ObjectRef.object))
  let head ← frame.object.head
  let kind ← head.modality
  guard (head.node.children.isEmpty && head.node.row.grammar.category == .lex .NOUN &&
    kind.isAscribablePosition)
  let parts ← frame.object.children
  if frame.object.id == head.id then
    guard parts.isEmpty
    return [⟨frame.subject,verb,head,kind,[],none⟩]
  let [directHead] := parts.filter (fun child =>
    !child.adjunct && child.node.row.grammar.dependency.isNone &&
      child.node.row.grammar.category == .lex .NOUN) | none
  guard (directHead.id == head.id)
  let modifiers := parts.filter (·.id != head.id)
  guard (modifiers.all fun child =>
    let g := child.node.row.grammar
    [some UD.DepRel.acl, some .nmod, some .amod, some .compound].contains g.dependency &&
    (g.adjunction || [some UD.DepRel.amod,some .compound,some .nmod].contains g.dependency))
  return [⟨frame.subject,verb,head,kind,modifiers,none⟩]

def Cursor.ascriptions (c : Cursor source) : Option (List (Position source)) :=
  c.frame.bind Frame.ascribedPositions

def Cursor.ascriptionsAt (c branch : Cursor source) : Option (List (Position source)) :=
  (c.frameAt branch).bind Frame.ascribedPositions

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
  segments : List (Cursor target)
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
        let origin ← target.term term
        return ⟨targetKey, term, target, origin.origin, origin.segments, cited, resolved, exactChoice,
          origin.unique, origin.declared⟩
      else throw .wrongSource
    | _ => throw .conflict
  else throw .wrongSource

/-- Compose actual citation evidence with exact selected target and term
success, yielding the same result as resolveIn. Source compatibility and
the target's chosen edition remain necessary premises. -/
theorem Cursor.resolveIn_fromOccurrence {D : Type} [DecidableEq D]
    (citing : Cursor source) (written : Lean.Name) (destination : Registry D)
    (choice : Edition.WindowLookup D) (targetKey : ProvisionId) (name : Lean.Name)
    (target : Selected destination targetKey) (origin : TermOccurrence target name)
    (cited : Link.exported written ∈ citing.node.row.grammar.references)
    (resolved : registry.targets key source.edition written = [(targetKey,name)])
    (selected : select destination targetKey choice = .ok target)
    (compatible : ¬ (source.ref.instrument == target.ref.instrument && source.ref != target.ref))
    (exactChoice : choice = .unique target.edition target.ref)
    (found : target.term name = .ok origin) :
    citing.resolveIn written destination choice =
      .ok (⟨targetKey,name,target,origin.origin,origin.segments,cited,resolved,
        exactChoice,origin.unique,origin.declared⟩ : Citation citing written destination choice) := by
  simp only [Cursor.resolveIn, dite_eq_left cited]
  split
  · simp_all
  · rename_i actualKey actualName targetHit
    have samePair : (actualKey,actualName) = (targetKey,name) :=
      (List.cons.inj (targetHit.symm.trans resolved)).1
    have sameKey : actualKey = targetKey := congrArg Prod.fst samePair
    have sameName : actualName = name := congrArg Prod.snd samePair
    subst actualKey
    subst actualName
    simp only [bind, Except.bind, selected]
    rw [ite_eq_right compatible, dite_eq_left exactChoice]
    simp [found]; rfl
  · simp_all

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

/-- Choose the actual declaration roster before looking at active windows.
Distinct owners remain ambiguous, and a sole neutral definition survives
inactivity (legal citations still independently select their source). -/
private def definitionRoster (options : List (DefinitionAt E))
    (read : E → List (DefinitionAt E)) : E → List (ProvisionId × Definition) :=
  let fixed := (options.map (·.owner)).eraseDups.length > 1 || options.length == 1
  let all := options.map (fun d => (d.owner,d.value))
  fun edition => if fixed then all else (read edition).map (fun d => (d.owner,d.value))

private def effectiveDefinitionList (options : List (DefinitionAt E)) (caller : ProvisionId)
    (edition : E) : List (ProvisionId × Definition) :=
  let nearby := options.filter (·.owner == caller)
  let inScope := if nearby.isEmpty then options else nearby
  definitionRoster inScope (scopedRows inScope DefinitionAt.domain DefinitionAt.scope) edition

private theorem effectiveDefinitionList_original (options : List (DefinitionAt E))
    (caller : ProvisionId) (edition : E) :
    effectiveDefinitionList options caller edition =
      let nearby := options.filter (·.owner == caller)
      let inScope := if nearby.isEmpty then options else nearby
      let active := inScope.filter (fun d => (d.domain.ordinal? edition).any d.scope.contains)
      let chosen := if (inScope.map (·.owner)).eraseDups.length > 1 then inScope
        else if active.isEmpty && inScope.length == 1 then inScope else active
      chosen.map (fun d => (d.owner,d.value)) := by
  unfold effectiveDefinitionList definitionRoster scopedRows
  dsimp only
  generalize (if (options.filter (·.owner == caller)).isEmpty then options
    else options.filter (·.owner == caller)) = inScope
  cases inScope with
  | nil => rfl
  | cons row tail =>
    cases tail with
    | nil =>
      cases h : (row.domain.ordinal? edition).any row.scope.contains <;> simp [h]
    | cons second rest =>
      simp
      split <;> rfl

private def effectiveDefinitions (table : Definitions E) (caller : ProvisionId) (edition : E)
    (name : Lean.Name) : List (ProvisionId × Definition) :=
  effectiveDefinitionList (table.getD name []) caller edition

private inductive PreparedDefinitionRoster (E : Type) where
  | fixed (values : List (ProvisionId × Definition))
  | varying (rows : Thunk (ScopedRowIndex E (DefinitionAt E)))

private def PreparedDefinitionRoster.read (prepared : PreparedDefinitionRoster E) (edition : E) :
    List (ProvisionId × Definition) :=
  match prepared with
  | .fixed values => values
  | .varying rows => (rows.get.read edition).map fun d => (d.owner,d.value)

@[noinline] private def prepareDefinitionRoster (options : List (DefinitionAt E)) :
    PreparedDefinitionRoster E :=
  if (options.map (·.owner)).eraseDups.length > 1 || options.length == 1 then
    .fixed (options.map fun d => (d.owner,d.value))
  else .varying (Thunk.mk fun _ => prepareScopedRows options DefinitionAt.domain DefinitionAt.scope)

private theorem prepareDefinitionRoster_exact (options : List (DefinitionAt E)) (edition : E) :
    (prepareDefinitionRoster options).read edition =
      definitionRoster options (scopedRows options DefinitionAt.domain DefinitionAt.scope) edition := by
  unfold prepareDefinitionRoster definitionRoster
  split
  · rfl
  · simp only [PreparedDefinitionRoster.read, Thunk.get]
    rw [prepareScopedRows_exact]

private abbrev OwnerReaders (E : Type) :=
  Std.HashMap String (Bool × Thunk (PreparedDefinitionRoster E))

private inductive PreparedDefinitionName (E : Type) where
  | uniform (roster : PreparedDefinitionRoster E)
  | multiple (shared : Thunk (PreparedDefinitionRoster E)) (owners : OwnerReaders E)

private def PreparedDefinitionName.read (prepared : PreparedDefinitionName E)
    (caller : ProvisionId) (edition : E) : List (ProvisionId × Definition) :=
  match prepared with
  | .uniform roster => roster.read edition
  | .multiple shared owners => match owners[caller.key]? with
    | some (false,read) => read.get.read edition
    | _ => shared.get.read edition

/-- Build exact owner rosters once, preserving original list order. The
prepared result is concrete data, not a higher-arity function application. -/
@[noinline] private def prepareMultipleDefinitionName (options : List (DefinitionAt E)) :
    PreparedDefinitionName E :=
  let shared := Thunk.mk fun _ => prepareDefinitionRoster options
  let owners := Edition.groupedRows (fun row => row.owner.key) options
  let readers := owners.map fun _ rows =>
    (rows.isEmpty,Thunk.mk fun _ => prepareDefinitionRoster rows)
  .multiple shared readers

private theorem prepareMultipleDefinitionName_exact (options : List (DefinitionAt E))
    (caller : ProvisionId) (edition : E) :
    (prepareMultipleDefinitionName options).read caller edition = effectiveDefinitionList options caller edition := by
  unfold prepareMultipleDefinitionName PreparedDefinitionName.read effectiveDefinitionList
  dsimp only
  rw [Std.HashMap.getElem?_map]
  have ownerExact : (Edition.groupedRows (fun row : DefinitionAt E => row.owner.key) options).getD caller.key [] =
      options.filter (·.owner == caller) := by
    rw [Edition.groupedRows_getD]
    apply List.filter_congr
    intro row h
    by_cases same : row.owner = caller
    · simp [same]
    · have different : row.owner.key ≠ caller.key := by
        intro eq
        apply same
        exact congrArg ProvisionId.mk eq
      rw [show (row.owner.key == caller.key) = false from beq_eq_false_iff_ne.mpr different,
        show (row.owner == caller) = false from beq_eq_false_iff_ne.mpr same]
  rw [Std.HashMap.getD_eq_getD_getElem?] at ownerExact
  cases h : (Edition.groupedRows (fun row : DefinitionAt E => row.owner.key) options)[caller.key]? with
  | none =>
    simp only [h,Option.getD_none] at ownerExact
    rw [← ownerExact]
    simp [Thunk.get,prepareDefinitionRoster_exact]
  | some rows =>
    simp only [h,Option.getD_some] at ownerExact
    rw [← ownerExact]
    cases empty : rows.isEmpty <;> simp [empty,Thunk.get,prepareDefinitionRoster_exact]

/-- A sole actual owner has exactly the same roster for every caller.
Share its one prepared index instead of building separate local/global
copies of identical windows. -/
@[noinline] private def prepareDefinitionName (options : List (DefinitionAt E)) :
    PreparedDefinitionName E :=
  match options with
  | [] => .uniform (.fixed [])
  | first :: rest =>
    if rest.all (fun row => row.owner == first.owner) then
      .uniform (prepareDefinitionRoster options)
    else prepareMultipleDefinitionName options

private theorem prepareDefinitionName_exact (options : List (DefinitionAt E))
    (caller : ProvisionId) (edition : E) :
    (prepareDefinitionName options).read caller edition = effectiveDefinitionList options caller edition := by
  cases options with
  | nil => rfl
  | cons first rest =>
    unfold prepareDefinitionName
    dsimp only
    split
    · rename_i uniform
      have sameOwner : ∀ row ∈ first :: rest, row.owner = first.owner := by
        intro row present
        rcases List.mem_cons.mp present with eq | tail
        · rw [eq]
        · exact beq_iff_eq.mp (List.all_eq_true.mp uniform row tail)
      by_cases localOwner : caller = first.owner
      · have allLocal : (first :: rest).filter (·.owner == caller) = first :: rest := by
          apply List.filter_eq_self.mpr
          intro row present
          simp [sameOwner row present,localOwner]
        simp [PreparedDefinitionName.read,effectiveDefinitionList,allLocal,prepareDefinitionRoster_exact]
      · have noLocal : (first :: rest).filter (·.owner == caller) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro row present
          simp [sameOwner row present,Ne.symm localOwner]
        simp [PreparedDefinitionName.read,effectiveDefinitionList,noLocal,prepareDefinitionRoster_exact]
    · exact prepareMultipleDefinitionName_exact (first :: rest) caller edition

private abbrev PreparedDefinitions (E : Type) :=
  Std.TreeMap Lean.Name (Thunk (PreparedDefinitionName E)) Lean.Name.cmp

@[noinline] private def prepareEffectiveDefinitions (table : Definitions E) : PreparedDefinitions E :=
  table.map fun _ options => Thunk.mk fun _ => prepareDefinitionName options

private def preparedEffectiveDefinitions (prepared : PreparedDefinitions E)
    (caller : ProvisionId) (edition : E) (name : Lean.Name) : List (ProvisionId × Definition) :=
  match prepared[name]? with
  | some read => read.get.read caller edition
  | none => []

private theorem preparedEffectiveDefinitions_exact (table : Definitions E) (caller : ProvisionId)
    (edition : E) (name : Lean.Name) :
    preparedEffectiveDefinitions (prepareEffectiveDefinitions table) caller edition name =
      effectiveDefinitions table caller edition name := by
  unfold preparedEffectiveDefinitions prepareEffectiveDefinitions effectiveDefinitions
  rw [Std.TreeMap.getElem?_map,Std.TreeMap.getD_eq_getD_getElem?]
  cases h : table[name]? with
  | none => rfl
  | some options => exact prepareDefinitionName_exact options caller edition

private def declarationProjectionAt (articles : List (Article E Label Bindings))
    (needle : Lean.Name) (caller : ProvisionId) : Except Failure (DeclarationProjection E) :=
  declarationTraverse (declarationStartProjected caller) (declarationVisitProjected needle)
    (declarationProject needle caller (({}, {}, {}) : DeclarationTables E)) articles

private theorem declarationProjectionAt_exact (articles : List (Article E Label Bindings))
    (tables : DeclarationTables E) (declared : declarations articles = .ok tables)
    (needle : Lean.Name) (caller : ProvisionId) :
    declarationProjectionAt articles needle caller = .ok (declarationProject needle caller tables) := by
  have h := declarations_projection articles needle caller
  simpa [declarationProjectionAt,declared,Except.map] using h.symm

private def projectedContains (articles : List (Article E Label Bindings))
    (caller : ProvisionId) (needle : Lean.Name) : Bool :=
  (declarationProjectionAt articles needle caller).toOption.any (fun row => row.1.isSome)

/-- Proof-side exact scoped lookup from the existing per-name projection. -/
def projectedModelName (articles : List (Article E Label Bindings))
    (caller : ProvisionId) (written : Lean.Name) : Except Failure Lean.Name := do
  let projection ← declarationProjectionAt articles written caller
  return lookupScopedNameAt projection.2.2 written (projectedContains articles caller)

/-- Proof-side actual candidates, with the same scope/edition filtering. -/
def projectedModelDefinitions (articles : List (Article E Label Bindings))
    (caller : ProvisionId) (edition : E) (resolved : Lean.Name) :
    Except Failure (List (ProvisionId × Definition)) := do
  let projection ← declarationProjectionAt articles resolved caller
  return effectiveDefinitionList (projection.1.getD []) caller edition

private theorem projectedModelName_exact (articles : List (Article E Label Bindings))
    (table : Definitions E) (exports : Exports E) (scopes : Scopes)
    (declared : declarations articles = .ok (table,exports,scopes))
    (caller : ProvisionId) (written : Lean.Name) :
    projectedModelName articles caller written =
      .ok (lookupScopedName scopes caller written table.contains) := by
  have lookupEq : projectedContains articles caller = table.contains := by
    funext needle
    unfold projectedContains
    rw [declarationProjectionAt_exact _ _ declared needle caller]
    change table[needle]?.isSome = table.contains needle
    exact (Std.TreeMap.contains_eq_isSome_getElem?).symm
  unfold projectedModelName
  rw [declarationProjectionAt_exact _ _ declared written caller]
  change Except.ok (lookupScopedNameAt (scopes.getD caller.key .anonymous) written
    (projectedContains articles caller)) = _
  rw [lookupEq]
  rfl

private theorem projectedModelDefinitions_exact (articles : List (Article E Label Bindings))
    (table : Definitions E) (exports : Exports E) (scopes : Scopes)
    (declared : declarations articles = .ok (table,exports,scopes))
    (caller : ProvisionId) (edition : E) (resolved : Lean.Name) :
    projectedModelDefinitions articles caller edition resolved =
      .ok (effectiveDefinitions table caller edition resolved) := by
  simp [projectedModelDefinitions,declarationProjectionAt_exact _ _ declared,declarationProject,
    effectiveDefinitions,Std.TreeMap.getD_eq_getD_getElem?,bind,Except.bind] <;> rfl

private structure AtomResolution where
  value : SourcePayloadBinding
  origin : Thunk (List ModelTraceStep)

/-- This is optional source evidence for a *declaration*, not a new active
legal citation. Only the same independently selected version and exact
local declared atom can supply the actual source position. -/
private def localModelEvidence [DecidableEq E] (db : Registry E) (e : E)
    (owner : ProvisionId) (name : Lean.Name) (valid : SourcePayloadBinding → Bool)
    (link : Option Link := none) : Option Evidence := do
  let ref ← db.reference e
  let selected ← (select db owner (.unique e ref)).toOption
  let hit ← (query selected name).toOption
  let validSource : Bool := match link with
    | none => (hit.node.row.value.getD []).any valid
    | some expected => hit.node.row.grammar.references.contains expected && hit.node.row.names.contains name
  guard validSource
  return evidence hit

private def atomEvidence [DecidableEq E] (db : Registry E) (e : E)
    (owner : ProvisionId) (value : SourcePayloadBinding) : Option Evidence := do
  let name ← value.declaration
  localModelEvidence db e owner name (· == value)

private def traceKind : AliasView → ModelTraceKind
  | .unchanged => .unchangedAlias
  | .identity => .identityAlias
  | .specific => .specificAlias
  | .category system => .categoryAlias system
  | .categoryDeclaration _ => .categoryDeclaration

/-- One semantic resolution and one optional deferred origin trace. The
ordinary path projects `value` without forcing a trace or materializing a
source just for provenance. -/
private def resolveAtomWith [DecidableEq E] (db : Registry E) (e : E)
    (scopes : Scopes) (table : Definitions E)
    (read : ProvisionId → E → Lean.Name → List (ProvisionId × Definition))
    (caller : ProvisionId) (name : Lean.Name)
    (visited : Std.TreeSet Lean.Name Lean.Name.cmp) : Nat → Except Failure AtomResolution
  | 0 => .error .conflict
  | fuel + 1 => do
    let name := lookupScopedName scopes caller name table.contains
    if visited.contains name then throw .conflict
    let visited := visited.insert name
    match read caller e name with
    | [] => throw .missingEvidence
    | [(owner, .atom value)] =>
      return ⟨value,Thunk.mk fun _ => [⟨owner,name,.atom,none,none,atomEvidence db e owner value⟩]⟩
    | [(owner, .citation localName term)] =>
      let some ref := db.reference e | throw .missingEvidence
      let origin ← select db owner (.unique e ref)
      let hit ← query origin localName
      let citation ← hit.cursor.resolve term
      let some head := citation.origin.head | throw .missingField
      let aliases := head.node.row.grammar.references.filterMap fun link =>
        match link with | .alias n .. => some n | _ => none
      let stem : Thunk (List ModelTraceStep) := Thunk.mk fun _ =>
        [⟨owner,name,.citation,some term,some citation.targetKey,some ⟨citation.target.record.site,citation.term,citation.origin.id,citation.origin.node.first,citation.origin.node.stop⟩⟩]
      match head.node.row.value, aliases with
      | some [value], [] => return ⟨value,stem⟩
      | none, [target] =>
        unless head.node.row.names.contains target do throw .wrongSource
        let next ← resolveAtomWith db e scopes table read citation.targetKey target visited fuel
        return ⟨next.value,Thunk.mk fun _ => stem.get ++ next.origin.get⟩
      | none, [] =>
        -- A re-exported occurrence is a genuine intervening legal source,
        -- not a second atom. Follow its actual named citation through the
        -- same resolver, visited set and bounded declaration-table fuel.
        match namedCitations head.node.row with
        | [(target,_)] =>
          let next ← resolveAtomWith db e scopes table read citation.targetKey target visited fuel
          return ⟨next.value,Thunk.mk fun _ => stem.get ++ next.origin.get⟩
        | [] => throw .missingEvidence
        | _ => throw .conflict
      | _, _ => throw .conflict
    | [(owner, .alias localKey target view)] =>
      let result ← resolveAtomWith db e scopes table read owner target visited fuel
      let value := result.value
      let steps := Thunk.mk fun _ =>
        let rest := result.origin.get
        let source := match view with
          | .categoryDeclaration _ => localModelEvidence db e owner localKey (fun _ => false)
              (some (.alias localKey target view))
          | _ => none
        ⟨owner,name,traceKind view,some target,rest.head?.map (·.owner),source⟩ :: rest
      if view == .unchanged then return ⟨value,steps⟩
      match view with
      | .unchanged => return ⟨value,steps⟩
      | .categoryDeclaration kind =>
        -- The actual referenced system is an identity, not a category selector.
        let some sys := value.identity | throw .wrongSource
        if let some (.category _ declared) := value.referent then
          unless sys == declared do throw .conflict
        return ⟨⟨some name,some kind,some (.category sys kind),none⟩,steps⟩
      | .identity =>
        match value.referent with
        | some (.category system kind) =>
          unless value.identity.all (· == kind) do throw .conflict
          return ⟨⟨some name,some kind,some (.category system kind),none⟩,steps⟩
        | _ =>
          let some id := value.identity | throw .wrongSource
          return ⟨⟨some name,some id,none,none⟩,steps⟩
      | .specific =>
        if let some (.category ..) := value.referent then throw .wrongSource
        let some id := value.identity | throw .wrongSource
        return ⟨⟨some name,none,some (.object id),none⟩,steps⟩
      | .category system =>
        let source ← resolveAtomWith db e scopes table read owner system visited fuel
        let some sys := source.value.identity | throw .wrongSource
        if let some (.category _ declared) := source.value.referent then
          unless sys == declared do throw .conflict
        let id ← match value.referent with
          | some (.category actual kind) =>
            unless actual == sys && value.identity.all (· == kind) do throw .wrongSource
            pure kind
          | none =>
            unless value.meaning.isNone do throw .wrongSource
            let some id := value.identity | throw .wrongSource
            pure id
          | _ => throw .wrongSource
        let steps := Thunk.mk fun _ =>
          let tail := source.origin.get
          steps.get ++ [⟨owner,name,.categorySystem,some system,tail.head?.map (·.owner),none⟩] ++ tail
        return ⟨⟨some name,none,some (.category sys id),none⟩,steps⟩
    | _ => throw .conflict

private def resolveAtomCore [DecidableEq E] (db : Registry E) (e : E)
    (scopes : Scopes) (table : Definitions E) (caller : ProvisionId) (name : Lean.Name)
    (visited : Std.TreeSet Lean.Name Lean.Name.cmp) (fuel : Nat) : Except Failure AtomResolution :=
  resolveAtomWith db e scopes table (effectiveDefinitions table) caller name visited fuel

private def resolveAtom [DecidableEq E] (db : Registry E) (e : E) (scopes : Scopes) (table : Definitions E)
    (caller : ProvisionId) (name : Lean.Name) (visited : Std.TreeSet Lean.Name Lean.Name.cmp) (fuel : Nat) :
    Except Failure SourcePayloadBinding :=
  (resolveAtomCore db e scopes table caller name visited fuel).map (·.value)

-- These are local proof steps of the existing interpreter, not a second
-- evaluator. They do not prove that the declaration table was populated:
-- that remains the scoped declaration-index correctness obligation.
theorem resolveAtom_fromDirect {E : Type} [DecidableEq E]
    (db : Registry E) (e : E) (scopes : Scopes) (table : Definitions E)
    (caller owner : ProvisionId) (name resolvedName : Lean.Name)
    (visited : Std.TreeSet Lean.Name Lean.Name.cmp) (fuel : Nat) (value : SourcePayloadBinding)
    (scopeExact : lookupScopedName scopes caller name table.contains = resolvedName)
    (fresh : ¬ visited.contains resolvedName)
    (found : effectiveDefinitions table caller e resolvedName = [(owner,.atom value)]) :
    resolveAtom db e scopes table caller name visited (fuel+1) = .ok value := by
  simp [resolveAtom, resolveAtomCore, resolveAtomWith, scopeExact, fresh, found, Except.map]; rfl

theorem resolveAtom_fromUnchangedAlias {E : Type} [DecidableEq E]
    (db : Registry E) (e : E) (scopes : Scopes) (table : Definitions E)
    (caller owner : ProvisionId) (name resolvedName localKey target : Lean.Name)
    (visited : Std.TreeSet Lean.Name Lean.Name.cmp) (fuel : Nat) (value : SourcePayloadBinding)
    (scopeExact : lookupScopedName scopes caller name table.contains = resolvedName)
    (fresh : ¬ visited.contains resolvedName)
    (found : effectiveDefinitions table caller e resolvedName = [(owner,.alias localKey target .unchanged)])
    (next : resolveAtom db e scopes table owner target (visited.insert resolvedName) fuel = .ok value) :
    resolveAtom db e scopes table caller name visited (fuel+1) = .ok value := by
  unfold resolveAtom at next ⊢
  simp [resolveAtomCore,resolveAtomWith,scopeExact,fresh,found]
  unfold resolveAtomCore at next
  generalize step : resolveAtomWith db e scopes table (effectiveDefinitions table) owner target (visited.insert resolvedName) fuel = result at next ⊢
  cases result with
  | error issue => simp [Except.map] at next
  | ok result =>
    simp [Except.map] at next
    change Except.ok result.value = Except.ok value
    exact congrArg Except.ok next

theorem resolveAtom_fromDirectCitation {E : Type} [DecidableEq E]
    (db : Registry E) (e : E) (scopes : Scopes) (table : Definitions E)
    (caller owner : ProvisionId) (name resolvedName localName term : Lean.Name)
    (visited : Std.TreeSet Lean.Name Lean.Name.cmp) (fuel : Nat)
    (value : SourcePayloadBinding) (ref : Edition.Reference)
    (origin : Selected db owner) (hit : Hit origin localName)
    (citation : Reference hit.cursor term) (head : Cursor citation.target)
    (scopeExact : lookupScopedName scopes caller name table.contains = resolvedName)
    (fresh : ¬ visited.contains resolvedName)
    (found : effectiveDefinitions table caller e resolvedName = [(owner,.citation localName term)])
    (referenced : db.reference e = some ref)
    (selected : select db owner (.unique e ref) = .ok origin)
    (located : query origin localName = .ok hit)
    (resolved : hit.cursor.resolve term = .ok citation)
    (lexical : citation.origin.head = some head)
    (binding : head.node.row.value = some [value])
    (noAliases : (head.node.row.grammar.references.filterMap fun link =>
        match link with | .alias n .. => some n | _ => none) = []) :
    resolveAtom db e scopes table caller name visited (fuel+1) = .ok value := by
  simp [resolveAtom, resolveAtomCore, resolveAtomWith, scopeExact, fresh, found, referenced, selected,
    located, resolved, lexical, binding, noAliases, bind, Except.bind, Except.map]; rfl

private def resolveDefinitionUsing [DecidableEq E] (db : Registry E) (scopes : Scopes)
    (table : Definitions E) (read : ProvisionId → E → Lean.Name → List (ProvisionId × Definition))
    (caller : ProvisionId) (e : E) (name : Lean.Name) : Except Failure Bindings := do
  let atom ← (resolveAtomWith db e scopes table read caller name {} (table.size + 1)).map (·.value)
  return [atom]

private def resolveDefinition [DecidableEq E] (db : Registry E) (scopes : Scopes) (table : Definitions E)
    (caller : ProvisionId) (e : E) (name : Lean.Name) : Except Failure Bindings :=
  do return [← resolveAtom db e scopes table caller name {} (table.size + 1)]

private def resolveDefinitionWithOriginUsing [DecidableEq E] (db : Registry E) (scopes : Scopes)
    (table : Definitions E) (read : ProvisionId → E → Lean.Name → List (ProvisionId × Definition))
    (caller : ProvisionId) (e : E) (name : Lean.Name) : Except Failure (ModelResolution Bindings) := do
  let result ← resolveAtomWith db e scopes table read caller name {} (table.size + 1)
  return ⟨[result.value],result.origin.get⟩

private def resolveDefinitionWithOrigin [DecidableEq E] (db : Registry E) (scopes : Scopes) (table : Definitions E)
    (caller : ProvisionId) (e : E) (name : Lean.Name) : Except Failure (ModelResolution Bindings) :=
  do
    let result ← resolveAtomCore db e scopes table caller name {} (table.size + 1)
    return ⟨[result.value],result.origin.get⟩

@[simp] private theorem resolveDefinitionUsing_raw [DecidableEq E] (db : Registry E)
    (scopes : Scopes) (table : Definitions E) :
    resolveDefinitionUsing db scopes table (effectiveDefinitions table) =
      resolveDefinition db scopes table := rfl

@[simp] private theorem resolveDefinitionWithOriginUsing_raw [DecidableEq E] (db : Registry E)
    (scopes : Scopes) (table : Definitions E) :
    resolveDefinitionWithOriginUsing db scopes table (effectiveDefinitions table) =
      resolveDefinitionWithOrigin db scopes table := rfl

/-- The exact registry callback projects the existing ordinary model value. -/
private theorem resolveDefinitionWithOrigin_projects [DecidableEq E] (db : Registry E)
    (scopes : Scopes) (table : Definitions E) (caller : ProvisionId) (e : E) (name : Lean.Name) :
    (resolveDefinitionWithOrigin db scopes table caller e name).map (·.value) =
      resolveDefinition db scopes table caller e name := by
  unfold resolveDefinitionWithOrigin resolveDefinition resolveAtom
  cases resolved : resolveAtomCore db e scopes table caller name {} (table.size + 1) with
  | error issue => rfl
  | ok result => rfl

private def mergeTargets (localTargets explicit : List (ProvisionId × Lean.Name)) :
    List (ProvisionId × Lean.Name) :=
  if explicit.isEmpty then localTargets
  else if localTargets.isEmpty || explicit == localTargets then explicit
  else localTargets ++ explicit

private def registryTargetsUsing (read : E → Lean.Name → List (ProvisionId × Lean.Name)) (exports : Exports E) (scopes : Scopes)
    (targets : ProvisionId → E → Lean.Name → List (ProvisionId × Lean.Name))
    (key : ProvisionId) (edition : E) (name : Lean.Name) :
    List (ProvisionId × Lean.Name) :=
  mergeTargets (read edition (lookupScopedName scopes key name exports.contains))
    (targets key edition name)

private def registryTargets (exports : Exports E) (scopes : Scopes)
    (targets : ProvisionId → E → Lean.Name → List (ProvisionId × Lean.Name))
    (key : ProvisionId) (edition : E) (name : Lean.Name) : List (ProvisionId × Lean.Name) :=
  registryTargetsUsing (destinations exports) exports scopes targets key edition name

@[simp] private theorem registryTargetsUsing_raw (exports : Exports E) (scopes : Scopes)
    (targets : ProvisionId → E → Lean.Name → List (ProvisionId × Lean.Name)) :
    registryTargetsUsing (destinations exports) exports scopes targets =
      registryTargets exports scopes targets := rfl

/-- The two actual callback closures are returned together as a value.
Both model readers share the same prepared definition table. -/
private structure DeclarationReaders (E : Type) where
  definitions : ProvisionId → E → Lean.Name → List (ProvisionId × Definition)
  destinations : E → Lean.Name → List (ProvisionId × Lean.Name)

private def rawDeclarationReaders (table : Definitions E) (exports : Exports E) : DeclarationReaders E :=
  ⟨effectiveDefinitions table,destinations exports⟩

@[noinline] private def indexedDeclarationReaders (table : Definitions E) (exports : Exports E) :
    DeclarationReaders E :=
  let prepared := prepareEffectiveDefinitions table
  let exported := prepareScopedTable exports Export.domain Export.scope
  ⟨preparedEffectiveDefinitions prepared,preparedDestinations exported⟩

private theorem indexedDeclarationReaders_exact : @indexedDeclarationReaders E = @rawDeclarationReaders E := by
  funext table exports
  have definitions :
      preparedEffectiveDefinitions (prepareEffectiveDefinitions table) = effectiveDefinitions table := by
    funext caller edition name
    exact preparedEffectiveDefinitions_exact table caller edition name
  have exportsExact :
      preparedDestinations (prepareScopedTable exports Export.domain Export.scope) = destinations exports := by
    funext edition name
    exact preparedDestinations_exact exports edition name
  unfold indexedDeclarationReaders rawDeclarationReaders
  dsimp only
  rw [definitions,exportsExact]


private def registryUsing
    (prepare : Definitions E → Exports E → DeclarationReaders E)
    (reference : E → Option Edition.Reference)
    (corpus : ProvisionId → Edition.Reference → Option Site)
    (pin : ProvisionId → E → Option Site) (articles : List (Article E Label Bindings))
    (targets : ProvisionId → E → Lean.Name → List (ProvisionId × Lean.Name) := fun _ _ _ => []) :
    Except Failure (Registry E) := do
  let first :: _ := articles | throw .missingEvidence
  unless articles.all (·.instrument == first.instrument) do throw .wrongSource
  let (table,exports,scopes) ← declarations articles
  let readers := prepare table exports
  let resolve := registryTargetsUsing readers.destinations exports scopes targets
  let read := readers.definitions
  let db ← register reference corpus (← articles.mapM (·.entries pin)).flatten resolve
  return { db with
    model := @resolveDefinitionUsing E first.domain.equal db scopes table read
    modelWithOrigin := some (@resolveDefinitionWithOriginUsing E first.domain.equal db scopes table read)
    sourceOwners := addressOwnerLookup articles }

/-- Proof reduction uses the ordinary exact source selectors. Both runtime
callbacks are prepared once by the certified compilation replacement. -/
def registry (reference : E → Option Edition.Reference)
    (corpus : ProvisionId → Edition.Reference → Option Site)
    (pin : ProvisionId → E → Option Site) (articles : List (Article E Label Bindings))
    (targets : ProvisionId → E → Lean.Name → List (ProvisionId × Lean.Name) := fun _ _ _ => []) :
    Except Failure (Registry E) :=
  registryUsing rawDeclarationReaders reference corpus pin articles targets

private def registryIndexed (reference : E → Option Edition.Reference)
    (corpus : ProvisionId → Edition.Reference → Option Site)
    (pin : ProvisionId → E → Option Site) (articles : List (Article E Label Bindings))
    (targets : ProvisionId → E → Lean.Name → List (ProvisionId × Lean.Name)) :
    Except Failure (Registry E) :=
  registryUsing indexedDeclarationReaders reference corpus pin articles targets

@[csimp] theorem registry_compiled : @registry = @registryIndexed := by
  funext E reference corpus pin articles targets
  unfold registry registryIndexed
  rw [indexedDeclarationReaders_exact]

/-- Actual registry construction pairs the optional provenance reader with
its ordinary value reader; raw caller-supplied archives do not acquire this
property from an arbitrary pair of callbacks. -/
theorem registry_modelWithOrigin_projection (reference : E → Option Edition.Reference)
    (corpus : ProvisionId → Edition.Reference → Option Site)
    (pin : ProvisionId → E → Option Site) (articles : List (Article E Label Bindings))
    (targets : ProvisionId → E → Lean.Name → List (ProvisionId × Lean.Name))
    (db : Registry E) (built : registry reference corpus pin articles targets = .ok db) :
    ∃ reader, db.modelWithOrigin = some reader ∧
      ∀ owner e name, (reader owner e name).map (·.value) = db.model owner e name := by
  cases articles with
  | nil => simp [registry,registryUsing] at built
  | cons first rest =>
    by_cases instrument : (first :: rest).all (·.instrument == first.instrument) = true
    · cases declared : declarations (first :: rest) with
      | error issue => simp [registry,registryUsing,instrument,declared,bind,Except.bind] at built
      | ok tables =>
        rcases tables with ⟨table,exports,scopes⟩
        cases entries : (first :: rest).mapM (·.entries pin) with
        | error issue => simp [registry,registryUsing,instrument,declared,entries,bind,Except.bind] at built
        | ok rows =>
          cases source : register reference corpus rows.flatten (registryTargets exports scopes targets) with
          | error issue => simp [registry,registryUsing,rawDeclarationReaders,instrument,declared,entries,source,bind,Except.bind] at built
          | ok base =>
            simp [registry,registryUsing,rawDeclarationReaders,instrument,declared,entries,source,bind,Except.bind] at built
            change Except.ok { base with
              model := @resolveDefinition E first.domain.equal base scopes table
              modelWithOrigin := some (@resolveDefinitionWithOrigin E first.domain.equal base scopes table)
              sourceOwners := addressOwnerLookup (first :: rest) } = Except.ok db at built
            have exactDb := Except.ok.inj built
            subst db
            refine ⟨_,rfl,?_⟩
            intro owner e name
            exact @resolveDefinitionWithOrigin_projects E first.domain.equal base scopes table owner e name
    · simp [registry,registryUsing,instrument,bind,Except.bind] at built

/-- The actual registered printed-address reader is precisely the source
address index. Point proofs can use the local owner roster instead of
reducing all registered declaration/model callbacks. -/
theorem registry_sourceOwners_exact (reference : E → Option Edition.Reference)
    (corpus : ProvisionId → Edition.Reference → Option Site)
    (pin : ProvisionId → E → Option Site) (articles : List (Article E Label Bindings))
    (targets : ProvisionId → E → Lean.Name → List (ProvisionId × Lean.Name))
    (db : Registry E) (built : registry reference corpus pin articles targets = .ok db) :
    db.sourceOwners = addressOwnerLookup articles := by
  cases articles with
  | nil => simp [registry,registryUsing] at built
  | cons first rest =>
    by_cases instrument : (first :: rest).all (·.instrument == first.instrument) = true
    · cases declared : declarations (first :: rest) with
      | error issue => simp [registry,registryUsing,instrument,declared,bind,Except.bind] at built
      | ok tables =>
        rcases tables with ⟨table,exports,scopes⟩
        cases entries : (first :: rest).mapM (·.entries pin) with
        | error issue => simp [registry,registryUsing,instrument,declared,entries,bind,Except.bind] at built
        | ok rows =>
          cases registered : register reference corpus rows.flatten (registryTargets exports scopes targets) with
          | error issue =>
            simp [registry,registryUsing,rawDeclarationReaders,instrument,declared,entries,registered,
              bind,Except.bind] at built
          | ok base =>
            simp [registry,registryUsing,rawDeclarationReaders,instrument,declared,entries,registered,
              bind,Except.bind] at built
            change Except.ok { base with
              model := @resolveDefinition E first.domain.equal base scopes table
              modelWithOrigin := some (@resolveDefinitionWithOrigin E first.domain.equal base scopes table)
              sourceOwners := addressOwnerLookup (first :: rest) } = Except.ok db at built
            have exactDb := Except.ok.inj built
            subst db
            rfl
    · simp [registry,registryUsing,instrument,bind,Except.bind] at built

/-- The exact registered source base is preserved by construction. The model
and source-owner callbacks are the only replaced fields. -/
private theorem registry_fromComponents_exact {E : Type}
    (reference : E → Option Edition.Reference)
    (corpus : ProvisionId → Edition.Reference → Option Site)
    (pin : ProvisionId → E → Option Site) (first : Article E Label Bindings)
    (rest : List (Article E Label Bindings))
    (targets : ProvisionId → E → Lean.Name → List (ProvisionId × Lean.Name))
    (table : Definitions E) (exports : Exports E) (scopes : Scopes)
    (entries : List (List (Entry E Label Bindings))) (base db : Registry E)
    (instrument : (first :: rest).all (·.instrument == first.instrument) = true)
    (declared : declarations (first :: rest) = .ok (table,exports,scopes))
    (sourceEntries : (first :: rest).mapM (·.entries pin) = .ok entries)
    (registered : register reference corpus entries.flatten (registryTargets exports scopes targets) = .ok base)
    (built : registry reference corpus pin (first :: rest) targets = .ok db) :
    db = { base with
      model := @resolveDefinition E first.domain.equal base scopes table
      modelWithOrigin := some (@resolveDefinitionWithOrigin E first.domain.equal base scopes table)
      sourceOwners := addressOwnerLookup (first :: rest) } := by
  simp [registry,registryUsing,rawDeclarationReaders,instrument,declared,sourceEntries,registered,bind,Except.bind] at built
  change Except.ok { base with
    model := @resolveDefinition E first.domain.equal base scopes table
    modelWithOrigin := some (@resolveDefinitionWithOrigin E first.domain.equal base scopes table)
    sourceOwners := addressOwnerLookup (first :: rest) } = Except.ok db at built
  exact (Except.ok.inj built).symm

/-- The actual model callback is the same checked resolver over the registered
source base and actual declarations. A record certificate cannot be mistaken
for a proof that an arbitrary role binding resolved. -/
theorem registry_model_fromComponents {E : Type}
    (reference : E → Option Edition.Reference)
    (corpus : ProvisionId → Edition.Reference → Option Site)
    (pin : ProvisionId → E → Option Site) (first : Article E Label Bindings)
    (rest : List (Article E Label Bindings))
    (targets : ProvisionId → E → Lean.Name → List (ProvisionId × Lean.Name))
    (table : Definitions E) (exports : Exports E) (scopes : Scopes)
    (entries : List (List (Entry E Label Bindings))) (base db : Registry E)
    (instrument : (first :: rest).all (·.instrument == first.instrument) = true)
    (declared : declarations (first :: rest) = .ok (table,exports,scopes))
    (sourceEntries : (first :: rest).mapM (·.entries pin) = .ok entries)
    (registered : register reference corpus entries.flatten (registryTargets exports scopes targets) = .ok base)
    (built : registry reference corpus pin (first :: rest) targets = .ok db) :
    db.model = @resolveDefinition E first.domain.equal base scopes table := by
  rw [registry_fromComponents_exact reference corpus pin first rest targets table exports scopes
    entries base db instrument declared sourceEntries registered built]

/-- One checked atomic resolution lifts to the same top-level model payload.
The actual fuel and visited set are unchanged. -/
theorem resolveDefinition_fromAtom [DecidableEq E] (db : Registry E)
    (scopes : Scopes) (table : Definitions E) (caller : ProvisionId) (edition : E)
    (name : Lean.Name) (value : SourcePayloadBinding)
    (resolved : resolveAtom db edition scopes table caller name {} (table.size + 1) = .ok value) :
    resolveDefinition db scopes table caller edition name = .ok [value] := by
  change (do let atom ← resolveAtom db edition scopes table caller name {} (table.size + 1); pure [atom]) = _
  simp [resolved, bind, Except.bind] <;> rfl

/-- Proof-facing projection of the existing declaration resolver. The base
must be the actual registered source witness before this can certify a model.
No separate lookup or reference resolution is implemented here. -/
def modelFromDeclarations {E : Type} (base : Registry E)
    (first : Article E Label Bindings) (rest : List (Article E Label Bindings))
    (caller : ProvisionId) (edition : E) (name : Lean.Name) : Except Failure Bindings := do
  let (table,_,scopes) ← declarations (first :: rest)
  @resolveDefinition E first.domain.equal base scopes table caller edition name

/-- An actual successful registry uses precisely the same resolver over its
registered source base. This separates proofs of local declared atoms/aliases
from normalization of the whole source registry. -/
theorem registry_sourceModel_usesDeclarations {E : Type}
    (reference : E → Option Edition.Reference)
    (corpus : ProvisionId → Edition.Reference → Option Site)
    (pin : ProvisionId → E → Option Site) (first : Article E Label Bindings)
    (rest : List (Article E Label Bindings))
    (targets : ProvisionId → E → Lean.Name → List (ProvisionId × Lean.Name))
    (db : Registry E) (built : registry reference corpus pin (first :: rest) targets = .ok db) :
    ∃ base, db.model = modelFromDeclarations base first rest ∧
      base.reference = db.reference ∧ base.record = db.record ∧
      base.corpus = db.corpus ∧ base.targets = db.targets := by
  by_cases instrument : (first :: rest).all (·.instrument == first.instrument) = true
  · cases declared : declarations (first :: rest) with
    | error issue => simp [registry,registryUsing,instrument,declared,bind,Except.bind] at built
    | ok tables =>
      rcases tables with ⟨table,exports,scopes⟩
      cases entries : (first :: rest).mapM (·.entries pin) with
      | error issue => simp [registry,registryUsing,instrument,declared,entries,bind,Except.bind] at built
      | ok rows =>
        cases registered : register reference corpus rows.flatten (registryTargets exports scopes targets) with
        | error issue => simp [registry,registryUsing,rawDeclarationReaders,instrument,declared,entries,registered,bind,Except.bind] at built
        | ok base =>
          rw [registry_fromComponents_exact reference corpus pin first rest targets table exports scopes
            rows base db instrument declared entries registered built]
          refine ⟨base,?_,rfl,rfl,rfl,rfl⟩
          funext caller edition name
          simp [modelFromDeclarations,declared,bind,Except.bind] <;> rfl
  · simp [registry,registryUsing,instrument,bind,Except.bind] at built

/-- An actual successful registry uses precisely the same resolver over its
registered source base. This separates proofs of local declared atoms/aliases
from normalization of the whole source registry. -/
theorem registry_model_usesDeclarations {E : Type}
    (reference : E → Option Edition.Reference)
    (corpus : ProvisionId → Edition.Reference → Option Site)
    (pin : ProvisionId → E → Option Site) (first : Article E Label Bindings)
    (rest : List (Article E Label Bindings))
    (targets : ProvisionId → E → Lean.Name → List (ProvisionId × Lean.Name))
    (db : Registry E) (built : registry reference corpus pin (first :: rest) targets = .ok db) :
    ∃ base, db.model = modelFromDeclarations base first rest := by
  obtain ⟨base,model,_,_,_,_⟩ :=
    registry_sourceModel_usesDeclarations reference corpus pin first rest targets db built
  exact ⟨base,model⟩

/-- The actual declaration-target projection for proofs. This uses the
same scoped exported-name lookup as the production registry, and preserves
failure of the declarations themselves. -/
def targetsFromDeclarations {E : Type}
    (first : Article E Label Bindings) (rest : List (Article E Label Bindings))
    (targets : ProvisionId → E → Lean.Name → List (ProvisionId × Lean.Name))
    (caller : ProvisionId) (edition : E) (name : Lean.Name) :
    Except Failure (List (ProvisionId × Lean.Name)) := do
  let (_,exports,scopes) ← declarations (first :: rest)
  return registryTargets exports scopes targets caller edition name

private def projectedExportContains (articles : List (Article E Label Bindings))
    (caller : ProvisionId) (needle : Lean.Name) : Bool :=
  (declarationProjectionAt articles needle caller).toOption.any (fun row => row.2.1.isSome)

/-- Proof-facing target lookup uses the same single-name declaration fold,
scope resolution, active windows and explicit-target merge as the registry.
The presence of an export key is distinct from its effective destination list. -/
def projectedTargets (articles : List (Article E Label Bindings))
    (targets : ProvisionId → E → Lean.Name → List (ProvisionId × Lean.Name))
    (caller : ProvisionId) (edition : E) (written : Lean.Name) :
    Except Failure (List (ProvisionId × Lean.Name)) := do
  let initial ← declarationProjectionAt articles written caller
  let resolved := lookupScopedNameAt initial.2.2 written (projectedExportContains articles caller)
  let projection ← declarationProjectionAt articles resolved caller
  return mergeTargets (destinationList (projection.2.1.getD []) edition) (targets caller edition written)

/-- The projected lookup is exactly the existing checked declaration reader,
not a second target resolver. An actual registry's selected records and
contiguous cited occurrence must still be independently authenticated. -/
theorem projectedTargets_exact {E : Type} (first : Article E Label Bindings)
    (rest : List (Article E Label Bindings))
    (targets : ProvisionId → E → Lean.Name → List (ProvisionId × Lean.Name))
    (caller : ProvisionId) (edition : E) (written : Lean.Name)
    (geometry : declarationGeometryValid (first :: rest) = true) :
    projectedTargets (first :: rest) targets caller edition written =
      targetsFromDeclarations first rest targets caller edition written := by
  obtain ⟨⟨table,exports,scopes⟩,declared⟩ := declarations_complete (first :: rest) geometry
  have lookupEq : projectedExportContains (first :: rest) caller = exports.contains := by
    funext needle
    unfold projectedExportContains
    rw [declarationProjectionAt_exact _ _ declared needle caller]
    change exports[needle]?.isSome = exports.contains needle
    exact (Std.TreeMap.contains_eq_isSome_getElem?).symm
  unfold projectedTargets
  rw [declarationProjectionAt_exact _ _ declared written caller]
  change (do
    let projection ← declarationProjectionAt (first :: rest)
      (lookupScopedNameAt (scopes.getD caller.key .anonymous) written
        (projectedExportContains (first :: rest) caller)) caller
    pure (mergeTargets (destinationList (projection.2.1.getD []) edition)
      (targets caller edition written))) = _
  rw [lookupEq, declarationProjectionAt_exact _ _ declared]
  unfold targetsFromDeclarations
  rw [declared]
  simp only [registryTargets, registryTargetsUsing, destinations, lookupScopedName, Std.TreeMap.getD_eq_getD_getElem?] <;>
    rfl

/-- The actual successful registry uses exactly its checked target callback.
This is source declaration lookup evidence, not a selected target record or
legal interpretation; those are required separately by Cursor.resolveIn. -/
theorem registry_targets_usesDeclarations {E : Type}
    (reference : E → Option Edition.Reference)
    (corpus : ProvisionId → Edition.Reference → Option Site)
    (pin : ProvisionId → E → Option Site) (first : Article E Label Bindings)
    (rest : List (Article E Label Bindings))
    (targets : ProvisionId → E → Lean.Name → List (ProvisionId × Lean.Name))
    (db : Registry E) (built : registry reference corpus pin (first :: rest) targets = .ok db) :
    ∀ caller edition name, .ok (db.targets caller edition name) =
      targetsFromDeclarations first rest targets caller edition name := by
  intro caller edition name
  by_cases instrument : (first :: rest).all (·.instrument == first.instrument) = true
  · cases declared : declarations (first :: rest) with
    | error issue => simp [registry,registryUsing,instrument,declared,bind,Except.bind] at built
    | ok tables =>
      rcases tables with ⟨table,exports,scopes⟩
      cases entries : (first :: rest).mapM (·.entries pin) with
      | error issue => simp [registry,registryUsing,instrument,declared,entries,bind,Except.bind] at built
      | ok rows =>
        cases registered : register reference corpus rows.flatten (registryTargets exports scopes targets) with
        | error issue => simp [registry,registryUsing,rawDeclarationReaders,instrument,declared,entries,registered,bind,Except.bind] at built
        | ok base =>
          simp [registry,registryUsing,rawDeclarationReaders,instrument,declared,entries,registered,bind,Except.bind] at built
          change Except.ok { base with
            model := @resolveDefinition E first.domain.equal base scopes table
            modelWithOrigin := some (@resolveDefinitionWithOrigin E first.domain.equal base scopes table)
            sourceOwners := addressOwnerLookup (first :: rest) } = Except.ok db at built
          have exactDb := Except.ok.inj built
          subst db
          have targetEq := register_targets_exact reference corpus rows.flatten
            (registryTargets exports scopes targets) base registered
          simp [targetsFromDeclarations,declared,targetEq,bind,Except.bind] <;> rfl
  · simp [registry,registryUsing,instrument,bind,Except.bind] at built

/-- One exact projected declaration atom proves the existing model reader,
without normalizing its complete declaration table. -/
theorem modelFromDeclarations_fromProjectedDirect {E : Type} (base : Registry E)
    (first : Article E Label Bindings) (rest : List (Article E Label Bindings))
    (caller owner : ProvisionId) (edition : E) (written resolved : Lean.Name)
    (value : SourcePayloadBinding)
    (geometry : declarationGeometryValid (first :: rest) = true)
    (lookup : projectedModelName (first :: rest) caller written = .ok resolved)
    (atom : projectedModelDefinitions (first :: rest) caller edition resolved = .ok [(owner,.atom value)]) :
    modelFromDeclarations base first rest caller edition written = .ok [value] := by
  obtain ⟨⟨table,exports,scopes⟩,declared⟩ := declarations_complete (first :: rest) geometry
  have scopeExact := Except.ok.inj ((projectedModelName_exact _ _ _ _ declared caller written).symm.trans lookup)
  have found := Except.ok.inj ((projectedModelDefinitions_exact _ _ _ _ declared caller edition resolved).symm.trans atom)
  have read := @resolveAtom_fromDirect E first.domain.equal base edition scopes table caller owner
    written resolved {} table.size value scopeExact (by rw [Std.TreeSet.contains_emptyc]; decide) found
  have model := @resolveDefinition_fromAtom E first.domain.equal base scopes table caller edition written value read
  simpa [modelFromDeclarations,declared,bind,Except.bind] using model

/-- A named citation is not an alias to an arbitrary atom. Preserve the
actual source-base selection, named source occurrence, exported resolution,
and exact direct target payload when composing its projected declaration. -/
theorem modelFromDeclarations_fromProjectedCitation {E : Type} (base : Registry E)
    (first : Article E Label Bindings) (rest : List (Article E Label Bindings))
    (caller owner : ProvisionId) (edition : E) (written resolved localName term : Lean.Name)
    (value : SourcePayloadBinding) (ref : Edition.Reference)
    (origin : Selected base owner) (hit : Hit origin localName)
    (citation : Reference hit.cursor term) (head : Cursor citation.target)
    (geometry : declarationGeometryValid (first :: rest) = true)
    (lookup : projectedModelName (first :: rest) caller written = .ok resolved)
    (declaration : projectedModelDefinitions (first :: rest) caller edition resolved =
      .ok [(owner,.citation localName term)])
    (referenced : base.reference edition = some ref)
    (selected : select base owner (.unique edition ref) = .ok origin)
    (located : query origin localName = .ok hit)
    (cited : letI : DecidableEq E := first.domain.equal; hit.cursor.resolve term = .ok citation)
    (lexical : citation.origin.head = some head)
    (binding : head.node.row.value = some [value])
    (noAliases : (head.node.row.grammar.references.filterMap fun link =>
      match link with | .alias n .. => some n | _ => none) = []) :
    modelFromDeclarations base first rest caller edition written = .ok [value] := by
  obtain ⟨⟨table,exports,scopes⟩,declared⟩ := declarations_complete (first :: rest) geometry
  have scopeExact := Except.ok.inj ((projectedModelName_exact _ _ _ _ declared caller written).symm.trans lookup)
  have found := Except.ok.inj ((projectedModelDefinitions_exact _ _ _ _ declared caller edition resolved).symm.trans declaration)
  have read := @resolveAtom_fromDirectCitation E first.domain.equal base edition scopes table
    caller owner written resolved localName term {} table.size value ref origin hit citation head
    scopeExact (by rw [Std.TreeSet.contains_emptyc]; decide) found referenced selected located cited lexical binding noAliases
  have model := @resolveDefinition_fromAtom E first.domain.equal base scopes table caller edition written value read
  simpa [modelFromDeclarations,declared,bind,Except.bind] using model

/-- One actual unchanged alias and its actual direct target. The existing
resolver's scope, uniqueness, visited-set and table-size fuel are checked,
not replaced by the two projected declarations. -/
theorem modelFromDeclarations_fromProjectedAliasAtom {E : Type} (base : Registry E)
    (first : Article E Label Bindings) (rest : List (Article E Label Bindings))
    (caller owner targetOwner : ProvisionId) (edition : E)
    (written resolved localKey target targetResolved : Lean.Name) (value : SourcePayloadBinding)
    (geometry : declarationGeometryValid (first :: rest) = true)
    (lookup : projectedModelName (first :: rest) caller written = .ok resolved)
    (alias : projectedModelDefinitions (first :: rest) caller edition resolved =
      .ok [(owner,.alias localKey target .unchanged)])
    (targetLookup : projectedModelName (first :: rest) owner target = .ok targetResolved)
    (atom : projectedModelDefinitions (first :: rest) owner edition targetResolved =
      .ok [(targetOwner,.atom value)])
    (distinct : resolved ≠ targetResolved) :
    modelFromDeclarations base first rest caller edition written = .ok [value] := by
  obtain ⟨⟨table,exports,scopes⟩,declared⟩ := declarations_complete (first :: rest) geometry
  have scopeExact := Except.ok.inj ((projectedModelName_exact _ _ _ _ declared caller written).symm.trans lookup)
  have found := Except.ok.inj ((projectedModelDefinitions_exact _ _ _ _ declared caller edition resolved).symm.trans alias)
  have targetScope := Except.ok.inj ((projectedModelName_exact _ _ _ _ declared owner target).symm.trans targetLookup)
  have targetFound := Except.ok.inj ((projectedModelDefinitions_exact _ _ _ _ declared owner edition targetResolved).symm.trans atom)
  have present : table.contains resolved = true := by
    rw [Std.TreeMap.contains_eq_isSome_getElem?]
    cases h : table[resolved]? with
    | none => simp [effectiveDefinitions,Std.TreeMap.getD_eq_getD_getElem?,h,effectiveDefinitionList,definitionRoster,scopedRows] at found
    | some entries => rfl
  have emptyFalse := Std.TreeMap.isEmpty_eq_false_of_contains present
  have sizeNZ : table.size ≠ 0 := by
    intro zero
    rw [Std.TreeMap.isEmpty_eq_size_eq_zero,zero] at emptyFalse
    contradiction
  have fresh : ¬ (({} : Std.TreeSet Lean.Name Lean.Name.cmp).insert resolved).contains targetResolved := by
    have unequal : Lean.Name.cmp resolved targetResolved ≠ .eq :=
      fun h => distinct (Std.LawfulEqCmp.eq_of_compare h)
    rw [Std.TreeSet.contains_insert,Std.TreeSet.contains_emptyc]
    cases h : Lean.Name.cmp resolved targetResolved with
    | lt => decide
    | eq => exact False.elim (unequal h)
    | gt => decide
  obtain ⟨fuel,sizeEq⟩ := Nat.exists_eq_succ_of_ne_zero sizeNZ
  have next := @resolveAtom_fromDirect E first.domain.equal base edition scopes table owner
    targetOwner target targetResolved (({} : Std.TreeSet Lean.Name Lean.Name.cmp).insert resolved)
    fuel value targetScope fresh targetFound
  have nextExact : @resolveAtom E first.domain.equal base edition scopes table owner target
      (({} : Std.TreeSet Lean.Name Lean.Name.cmp).insert resolved) table.size = .ok value := by
    rw [sizeEq]
    exact next
  have read := @resolveAtom_fromUnchangedAlias E first.domain.equal base edition scopes table caller
    owner written resolved localKey target {} table.size value scopeExact (by rw [Std.TreeSet.contains_emptyc]; decide) found nextExact
  have model := @resolveDefinition_fromAtom E first.domain.equal base scopes table caller edition written value read
  simpa [modelFromDeclarations,declared,bind,Except.bind] using model

/-- A proof-side witness of one actual unchanged alias and its direct atom.
Every field equality is obtained from the existing selected-name projection;
no source, resolution or model value is chosen by a second resolver. -/
structure ProjectedAliasWitness (articles : List (Article E Label Bindings))
    (caller : ProvisionId) (edition : E) (written : Lean.Name) where
  owner : ProvisionId
  targetOwner : ProvisionId
  resolved : Lean.Name
  localKey : Lean.Name
  target : Lean.Name
  targetResolved : Lean.Name
  value : SourcePayloadBinding
  lookup : projectedModelName articles caller written = .ok resolved
  alias : projectedModelDefinitions articles caller edition resolved =
    .ok [(owner,.alias localKey target .unchanged)]
  targetLookup : projectedModelName articles owner target = .ok targetResolved
  atom : projectedModelDefinitions articles owner edition targetResolved = .ok [(targetOwner,.atom value)]
  distinct : resolved ≠ targetResolved

/-- One checked proof witness, using the existing projected readers only.
Incorrect, cyclic, ambiguous, or non-atom endpoints yield no witness.
The ordinary registry resolver is not replaced or called recursively here. -/
def projectedAliasWitness (articles : List (Article E Label Bindings))
    (caller : ProvisionId) (edition : E) (written : Lean.Name) :
    Option (ProjectedAliasWitness articles caller edition written) :=
  match h₁ : projectedModelName articles caller written with
  | .error _ => none
  | .ok resolved =>
    match h₂ : projectedModelDefinitions articles caller edition resolved with
    | .ok [(owner,.alias localKey target .unchanged)] =>
      match h₃ : projectedModelName articles owner target with
      | .error _ => none
      | .ok targetResolved =>
        match h₄ : projectedModelDefinitions articles owner edition targetResolved with
        | .ok [(targetOwner,.atom value)] =>
          if h₅ : resolved ≠ targetResolved then
            some ⟨owner,targetOwner,resolved,localKey,target,targetResolved,value,h₁,h₂,h₃,h₄,h₅⟩
          else none
        | _ => none
    | _ => none

/-- Existing model reader, with its original bounded source checks,
certified by one proof witness. No repeated closed lookup proof is needed. -/
theorem ProjectedAliasWitness.model {E : Type} (base : Registry E)
    (first : Article E Label Bindings) (rest : List (Article E Label Bindings))
    (caller : ProvisionId) (edition : E) (written : Lean.Name)
    (geometry : declarationGeometryValid (first :: rest) = true)
    (w : ProjectedAliasWitness (first :: rest) caller edition written) :
    modelFromDeclarations base first rest caller edition written = .ok [w.value] :=
  modelFromDeclarations_fromProjectedAliasAtom base first rest caller w.owner w.targetOwner
    edition written w.resolved w.localKey w.target w.targetResolved w.value
    geometry w.lookup w.alias w.targetLookup w.atom w.distinct

-- Generic actual registry construction, using register_lookup and preserving
-- the declaration and term target state of the production interpreter.
private theorem registry_fromDeclaredComponents {E : Type}
    (reference : E → Option Edition.Reference)
    (corpus : ProvisionId → Edition.Reference → Option Site)
    (pin : ProvisionId → E → Option Site) (first : Article E Label Bindings)
    (rest : List (Article E Label Bindings))
    (targets : ProvisionId → E → Lean.Name → List (ProvisionId × Lean.Name))
    (table : Definitions E) (exports : Exports E) (scopes : Scopes)
    (entries : List (List (Entry E Label Bindings)))
    (instrument : (first :: rest).all (·.instrument == first.instrument) = true)
    (declared : declarations (first :: rest) = .ok (table,exports,scopes))
    (sourceEntries : (first :: rest).mapM (·.entries pin) = .ok entries)
    (unique : (entries.flatten.map (·.identity.key)).Nodup)
    (nonempty : ∀ entry ∈ entries.flatten, ¬ entry.identity.key.isEmpty) :
    ∃ db, registry reference corpus pin (first :: rest) targets = .ok db ∧
      db.reference = reference ∧ db.corpus = corpus ∧
      db.targets = registryTargets exports scopes targets ∧
      (∀ entry ∈ entries.flatten, ∀ edition,
        db.record entry.identity edition = entry.read edition) := by
  obtain ⟨base, built, ref, pinned, resolved, records, _⟩ :=
    register_lookup reference corpus entries.flatten (registryTargets exports scopes targets)
      unique nonempty
  refine ⟨{ base with
    model := @resolveDefinition E first.domain.equal base scopes table
    modelWithOrigin := some (@resolveDefinitionWithOrigin E first.domain.equal base scopes table)
    sourceOwners := addressOwnerLookup (first :: rest) }, ?_,
    ref,pinned,resolved,records⟩
  simp [registry,registryUsing,rawDeclarationReaders, instrument, declared, sourceEntries, bind, Except.bind, built]; rfl

/-- Register the actual source rows after proving only their structural
declaration success and the actual local entry roster. The registry's concrete
maps remain the runtime authority. -/
theorem registry_record_complete {E : Type}
    (reference : E → Option Edition.Reference)
    (corpus : ProvisionId → Edition.Reference → Option Site)
    (pin : ProvisionId → E → Option Site) (first : Article E Label Bindings)
    (rest : List (Article E Label Bindings))
    (targets : ProvisionId → E → Lean.Name → List (ProvisionId × Lean.Name))
    (entries : List (List (Entry E Label Bindings)))
    (instrument : (first :: rest).all (·.instrument == first.instrument) = true)
    (geometry : declarationGeometryValid (first :: rest) = true)
    (sourceEntries : (first :: rest).mapM (·.entries pin) = .ok entries)
    (unique : (entries.flatten.map (·.identity.key)).Nodup)
    (nonempty : ∀ entry ∈ entries.flatten, ¬ entry.identity.key.isEmpty) :
    ∃ db, registry reference corpus pin (first :: rest) targets = .ok db ∧
      db.reference = reference ∧ db.corpus = corpus ∧
      (∀ entry ∈ entries.flatten, ∀ edition,
        db.record entry.identity edition = entry.read edition) := by
  obtain ⟨⟨table,exports,scopes⟩, declared⟩ := declarations_complete (first :: rest) geometry
  obtain ⟨db,built,ref,pinned,_,records⟩ := registry_fromDeclaredComponents reference corpus pin
    first rest targets table exports scopes entries instrument declared sourceEntries unique nonempty
  exact ⟨db,built,ref,pinned,records⟩

end CnLaw.Syntax.Static
