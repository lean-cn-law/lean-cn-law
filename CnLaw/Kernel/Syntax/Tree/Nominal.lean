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
  if role == .obj then
    let some closing := children[2]? | none
    guard (closing.node.children.isEmpty && !closing.node.row.grammar.adjunction)
  return (head,complement)

/-- Select one independently typed identity/reference without discarding
other semantic kinds on the actual lexical node. Exported references
keep their verified origin; a competing local identity is not an alias. -/
def payloadReference (value : SourcePayloadBinding) : Except Failure ObjectRef := do
  match value.identity, value.referent with
  | some id, none => return .object id
  | none, some (.object id) => return .object id
  | some id, some (.object other) =>
    if id == other then return .object id
    throw .conflict
  | none, some (.category system kind) => return .category system kind
  | some id, some (.category system kind) =>
    if id == kind then return .category system kind
    throw .conflict
  | _, _ => throw .missingEvidence

/-- An explicitly authored category may reuse a cited *plain identity key*
for its category identity. This does not infer a category from a key or a
membership observation. An explicit source referent (including a concrete
object or an existing category) still requires exact referent equality. -/
def reconcileReferencePayload (canonical localValue : SourcePayloadBinding) :
    Except Failure SourcePayloadBinding := do
  let original ← payloadReference canonical
  let localRef ← payloadReference localValue
  if localRef == original then return canonical
  match canonical.identity, canonical.referent, canonical.meaning, localRef with
  | some id, none, none, .category _ kind =>
    if id == kind then return localValue else throw .conflict
  | _, _, _, _ => throw .conflict

private def Cursor.objectReferenceUsing (c : Cursor s)
    (accept : SourcePayloadBinding → Bool)
    (reject : SourcePayloadBinding → Bool := fun _ => false) : Except Failure ObjectRef := do
  let terms := c.node.row.grammar.references.filterMap fun link =>
    match link with | .exported term => some term | _ => none
  let localValues ← if !terms.isEmpty && c.node.row.value.isNone &&
      !c.node.row.grammar.references.any (fun link => match link with
        | .alias .. => true | _ => false) then pure [] else c.semanticPayloads
  unless !localValues.any reject do throw .wrongSource
  let identityBearing := fun (v : SourcePayloadBinding) =>
    accept v && (v.identity.isSome || v.referent.isSome)
  let values ← match terms with
    | [] => pure localValues
    | [term] => do
      let source ← c.resolve term
      let original ← source.origin.semanticPayloads
      unless !original.any reject do throw .wrongSource
      let candidates := original.filter identityBearing
      let [canonical] := candidates | throw (if candidates.isEmpty then .missingEvidence else .conflict)
      match localValues.filter identityBearing with
      | [] => pure [canonical]
      | [localRef] => pure [← reconcileReferencePayload canonical localRef]
      | _ => throw .conflict
    | _ => throw .conflict
  let candidates := values.filter identityBearing
  let [value] := candidates | throw (if candidates.isEmpty then .missingEvidence else .conflict)
  payloadReference value

def Cursor.objectReference (c : Cursor s) : Except Failure ObjectRef :=
  c.objectReferenceUsing (fun _ => true)

/-- The actual exported occurrence and local alias must each resolve to a
single identity-bearing payload and pass existing reconciliation. This
proof does not identify objects by equal spelling, or bypass source checks. -/
theorem Cursor.objectReference_fromExport (c : Cursor s) (term : Lean.Name)
    (reference : Reference c term) (canonical localValue chosen : SourcePayloadBinding)
    (terms : (c.node.row.grammar.references.filterMap fun link =>
      match link with | .exported n => some n | _ => none) = [term])
    (alias : c.node.row.grammar.references.any (fun link =>
      match link with | .alias .. => true | _ => false) = true)
    (localResolved : c.semanticPayloads = .ok [localValue])
    (sourceResolved : c.resolve term = .ok reference)
    (canonicalResolved : reference.origin.semanticPayloads = .ok [canonical])
    (localBearing : (localValue.identity.isSome || localValue.referent.isSome) = true)
    (canonicalBearing : (canonical.identity.isSome || canonical.referent.isSome) = true)
    (reconciled : reconcileReferencePayload canonical localValue = .ok chosen)
    (chosenBearing : (chosen.identity.isSome || chosen.referent.isSome) = true) :
    c.objectReference = payloadReference chosen := by
  have pureOk {A : Type} (x : A) : (pure x : Except Failure A) = .ok x := rfl
  simp [Cursor.objectReference,Cursor.objectReferenceUsing,terms,alias,localResolved,
    sourceResolved,canonicalResolved,localBearing,canonicalBearing,reconciled,chosenBearing,
    pureOk,List.filter_cons,bind,Except.bind] <;> rfl

/-- A pure exported occurrence carries no local semantic model. Its exact
selected target supplies the unique identity-bearing payload, without
inventing a local alias or inferring identity from spelling. -/
theorem Cursor.objectReference_fromPureExport (c : Cursor s) (term : Lean.Name)
    (reference : Reference c term) (canonical : SourcePayloadBinding)
    (terms : (c.node.row.grammar.references.filterMap fun link =>
      match link with | .exported n => some n | _ => none) = [term])
    (noDirect : c.node.row.value.isNone = true)
    (noAlias : (c.node.row.grammar.references.any fun link =>
      match link with | .alias .. => true | _ => false) = false)
    (sourceResolved : c.resolve term = .ok reference)
    (canonicalResolved : reference.origin.semanticPayloads = .ok [canonical])
    (bearing : (canonical.identity.isSome || canonical.referent.isSome) = true) :
    c.objectReference = payloadReference canonical := by
  have pureOk {A : Type} (x : A) : (pure x : Except Failure A) = .ok x := rfl
  simp [Cursor.objectReference,Cursor.objectReferenceUsing,terms,noDirect,noAlias,
    sourceResolved,canonicalResolved,bearing,pureOk,List.filter_cons,bind,Except.bind] <;> rfl

/-- A positive antecedent may be an ordinary cited object or category. Read
the actual local payload and the verified exported origin exactly once;
neither may itself carry a referential constraint. A pure citation need
not pretend to declare a local object identity. -/
def Cursor.antecedentReference (c : Cursor s) : Except Failure ObjectRef :=
  c.objectReferenceUsing (fun _ => true) (fun value => match value.meaning with
    | some (.referentConstraint _) => true
    | _ => false)

/-- A lexical action is a unique plain identity, not a separately typed
normative position on the same source occurrence. Multiple plain
identities remain ambiguous. -/
def Cursor.actionIdentity (c : Cursor s) : Except Failure ObjectId := do
  let .object id ← c.objectReferenceUsing (fun value => value.meaning.isNone) | throw .wrongSource
  return id

/-- A resolved local plain identity must pass the original action filter,
not an identity inferred from an annotated or foreign occurrence. -/
theorem Cursor.actionIdentity_fromPayload (c : Cursor s) (value : SourcePayloadBinding)
    (id : ObjectId)
    (noTerms : (c.node.row.grammar.references.filterMap fun link =>
      match link with | .exported term => some term | _ => none) = [])
    (resolved : c.semanticPayloads = .ok [value])
    (plain : value.meaning = none)
    (bearing : (value.identity.isSome || value.referent.isSome) = true)
    (reference : payloadReference value = .ok (.object id)) :
    c.actionIdentity = .ok id := by
  have pureOk {A : Type} (x : A) : (pure x : Except Failure A) = .ok x := rfl
  simp [Cursor.actionIdentity,Cursor.objectReferenceUsing,noTerms,resolved,plain,bearing,
    reference,pureOk,bind,Except.bind] <;> rfl
/-- Bare grammatical verbs have no modeled action. Actual term citations,
including anonymous citations, use the ordinary checked reference reader.
An explicitly modeled but unresolved, empty or contradictory value is an error. -/
private def Cursor.optionalActionIdentity (c : Cursor s) : Except Failure (Option ObjectId) := do
  if c.node.row.grammar.references.any (fun link => match link with
      | .exported _ => true | _ => false) then
    return some (← c.actionIdentity)
  -- On a terminal, head detects actual semantic models and aliases, and
  -- cannot borrow a value from another node.
  if c.head.isNone then return none
  let values ← c.semanticPayloads
  unless !values.isEmpty && values.all (fun v =>
      v.identity.isSome || v.referent.isSome || v.meaning.isSome) do throw .missingEvidence
  match values.filter (fun v => v.meaning.isNone && (v.identity.isSome || v.referent.isSome)) with
  | [] => return none
  | [value] =>
    let .object id ← payloadReference value | throw .wrongSource
    return some id
  | _ => throw .conflict

/-- One exact source coordinate is looked up before the consumer reads it.
The consumer cannot borrow an occurrence from another selected record. -/
def Selected.occurrencePoint {α : Type} (s : Selected db key)
    (read : Cursor s → Except Failure (Option α)) (i : Nat) : Except Failure (Option α) := do
  let some node := Cursor.at? s i | throw .invalidTree
  read node

/-- One ordered source-coordinate scan. Missing coordinates and consumer
failures propagate in their original order; only explicit nonmatches are dropped. -/
def Cursor.occurrenceMatches {α : Type} (root : Cursor s)
    (read : Cursor s → Except Failure (Option α)) : Except Failure (List α) := do
  let values ← (List.range' root.node.start (root.id+1-root.node.start)).mapM (s.occurrencePoint read)
  return values.filterMap _root_.id

/-- Use the original ordinary model reader on the exact lexical action. -/
def Cursor.actionMatch {α : Type} (node : Cursor s) (project : ObjectId → Option α) :
    Except Failure (Option (α × Cursor s)) := do
  unless node.node.children.isEmpty && node.node.row.grammar.category == .lex .VERB do return none
  return (← node.optionalActionIdentity).bind fun id => (project id).map (fun result => (result,node))

/-- Read typed lexical action occurrences, with exact source order. -/
def Cursor.actionOccurrencesMatching {α : Type} (root : Cursor s)
    (project : ObjectId → Option α) : Except Failure (List (α × Cursor s)) :=
  root.occurrenceMatches (fun node => node.actionMatch project)

/-- Decode only an actual terminal's original identity. Unlike an action
reader, an absent identity or nonmatching role was never an error. -/
def Cursor.identityMatch {α : Type} (node : Cursor s) (decode : ObjectId → Option α) :
    Except Failure (Option α) :=
  .ok (if node.node.children.isEmpty then node.identity.bind decode else none)

/-- The same ordered source traversal for ordinary lexical roles. -/
def Cursor.identityOccurrencesMatching {α : Type} (root : Cursor s)
    (decode : ObjectId → Option α) : Except Failure (List α) :=
  root.occurrenceMatches (fun node => node.identityMatch decode)

/-- An application of the ordinary selected action projection to a verified
numbered member. The existing action reader, not enumeration, decides its
actual governing spine and conditions. A matching wrong-spine action fails. -/
def PowerItem.exercisesMatching {α : Type} (p : PowerItem s)
    (project : ObjectId → Option α) : Except Failure (List (α × Exercise s)) := do
  let members ← p.item.actionOccurrencesMatching project
  members.mapM fun (identity,node) => do return (identity, ← p.actionAt node)

/-- Category keys are used in class-to-class relationships. They do not
supply a concrete object or establish membership. The requested system is
part of this read, not a default reconstructed from the key spelling. -/
def Cursor.categoryKeyFor (c : Cursor s) (system : ObjectId) : Except Failure ObjectId := do
  let ref ← c.objectReference
  let some key := ref.categoryKeyFor? system | throw .wrongSource
  return key

/-- A single verified source payload without an exported-term reference
has precisely the existing reference projection. No category membership
or foreign reference is inferred. -/
theorem Cursor.objectReference_fromPayload (c : Cursor s) (value : SourcePayloadBinding)
    (noTerms : (c.node.row.grammar.references.filterMap fun link =>
      match link with | .exported term => some term | _ => none) = [])
    (resolved : c.semanticPayloads = .ok [value])
    (bearing : (value.identity.isSome || value.referent.isSome) = true) :
    c.objectReference = payloadReference value := by
  have pureOk {A : Type} (x : A) : (pure x : Except Failure A) = .ok x := rfl
  simp [Cursor.objectReference,Cursor.objectReferenceUsing,noTerms,resolved,bearing,
    pureOk,List.filter_cons,bind,Except.bind] <;> rfl

def Cursor.objectId (c : Cursor s) : Except Failure ObjectId := do
  let .object id ← c.objectReference | throw .missingEvidence
  return id
omit [DecidableEq E] in
private def Cursor.nominalSpine {α : Type} (c : Cursor s) (initial : α)
    (step : α → List (Cursor s) → α) (single : Bool := false)
    (allowHeadless : Bool := false) : Except Failure (Option (Cursor s) × α) := do
  let mut node := c
  let mut acc := initial
  for _ in [:c.id - c.node.start + 1] do
    if node.node.children.isEmpty then return (some node,acc)
    let some children := node.children | throw .invalidTree
    if single && children.any (·.node.row.grammar.dependency == some .conj) then
      throw .conflict
    -- A nominal modifier can contain its own clause, but a direct core
    -- argument of this nominal projection is not a nominal qualification.
    if single && [.lex .NOUN,.lex .PROPN,.lex .PRON,.lex .NUM].contains
        node.node.row.grammar.category && children.any (fun c =>
          c.node.row.grammar.dependency.any (fun r => [UD.DepRel.obj,.iobj,.nsubj,.csubj].contains r))
      then throw .wrongSource
    -- A bare determiner can express an actual elliptical nominal scope.
    -- Only the selected container with a single direct modifier qualifies;
    -- no guessed head, competing child, or nested borrowed determiner.
    if allowHeadless && node.id == c.id && node.node.row.grammar.category == .lex .NOUN then
      if let [marker] := children then
        let g := marker.node.row.grammar
        if g.category == .lex .DET && g.dependency == some .det &&
            !g.adjunction && marker.node.children.isEmpty then
          return (none,step acc children)
    let [head] := children.filter (fun p =>
      let g := p.node.row.grammar
      g.dependency.isNone && !g.adjunction &&
        ![.lex .PUNCT,.lex .PART,.lex .CCONJ,.lex .DET].contains g.category) | throw .conflict
    acc := step acc children
    node := head
  throw .invalidTree

omit [DecidableEq E] in
def Cursor.nominalHead (c : Cursor s) : Except Failure (Cursor s) := do
  let some head := (← c.nominalSpine () (fun a _ => a)).1 | throw .missingField
  return head

/-- An expressly bound whole nominal (such as a compound legal power) is
the source object, rather than its lexical head. Without a whole identity,
ordinary lexical head projection still applies. A conflicting or unresolved
whole source binding never silently falls through to the head. -/
def Cursor.nominalValueOccurrence (c : Cursor s) : Except Failure (Cursor s × ObjectRef) := do
  if c.node.row.grammar.references.any (fun link => match link with
      | .exported _ => true | _ => false) then
    return (c,← c.objectReference)
  -- semanticPayloads can follow an unbound constituent to its lexical head.
  -- Only a value declared on this actual occurrence may bind the whole.
  if c.head.any (·.id == c.id) then
    let values ← c.semanticPayloads
    if values.any (fun value => value.identity.isSome || value.referent.isSome) then
      return (c,← c.objectReference)
  let head ← c.nominalHead
  return (head,← head.objectReference)

def Cursor.nominalValueReference (c : Cursor s) : Except Failure ObjectRef :=
  (c.nominalValueOccurrence).map Prod.snd

omit [DecidableEq E] in
/-- Read the actual dependents from the same nominal spine as its head.
Only an explicitly allowed bare determiner has no overt head. -/
def Cursor.nominalScopeWithDependents (c : Cursor s) (keep : UD.DepRel → Bool)
    (single : Bool := false) (allowHeadless : Bool := false) :
    Except Failure (Option (Cursor s) × List (Cursor s)) := do
  let (head,levels) ← c.nominalSpine ([] : List (List (Cursor s))) (fun acc children =>
    children.filter (fun child => child.node.row.grammar.dependency.any keep) :: acc) single allowHeadless
  return (head,levels.flatten)

omit [DecidableEq E] in
/-- A strict nominal query requires an actual head. -/
def Cursor.nominalWithDependents (c : Cursor s) (keep : UD.DepRel → Bool)
    (single : Bool := false) : Except Failure (Cursor s × List (Cursor s)) := do
  let (head,dependents) ← c.nominalScopeWithDependents keep single
  let some head := head | throw .missingField
  return (head,dependents)

omit [DecidableEq E] in
/-- A strict nominal with its actual immediate lexical head and verified
dependents is two iterations of the original nominal-spine reader.
A competing conjunct, direct core argument or unqualified head remains
an error; the theorem does not read any semantic payload. -/
theorem Cursor.nominalWithDependents_fromDirectHead
    (nominal head : Cursor s) (keep : UD.DepRel → Bool) (fuel : Nat)
    (room : nominal.id - nominal.node.start = fuel+1)
    (parts : List (Cursor s)) (nonterminal : nominal.node.children ≠ [])
    (children : nominal.children = some parts)
    (single : parts.any (·.node.row.grammar.dependency == some .conj) = false)
    (noCore : parts.any (fun c => c.node.row.grammar.dependency.any
      (fun r => [UD.DepRel.obj,.iobj,.nsubj,.csubj].contains r)) = false)
    (uniqueHead : parts.filter (fun p =>
      let g := p.node.row.grammar
      g.dependency.isNone && !g.adjunction &&
        ![.lex .PUNCT,.lex .PART,.lex .CCONJ,.lex .DET].contains g.category) = [head])
    (terminal : head.node.children = []) :
    nominal.nominalWithDependents keep true =
      .ok (head,parts.filter (fun child => child.node.row.grammar.dependency.any keep)) := by
  have pureOk {A : Type} (x : A) : (pure x : Except Failure A) = .ok x := rfl
  -- Preserve the original checks after the range and ForIn state have
  -- normalized their Boolean predicates to membership propositions.
  have noConj : ¬ ∃ x, x ∈ parts ∧
      x.node.row.grammar.dependency = some UD.DepRel.conj := by
    intro ⟨x,member,dep⟩
    exact (List.any_eq_false.mp single x member) (by simp [dep])
  have noArguments : ¬ ∃ x, x ∈ parts ∧
      x.node.row.grammar.dependency.any
        (fun r => decide (r = UD.DepRel.obj) ||
          (decide (r = UD.DepRel.iobj) ||
            (decide (r = UD.DepRel.nsubj) || decide (r = UD.DepRel.csubj)))) = true := by
    intro ⟨x,member,core⟩
    apply List.any_eq_false.mp noCore x member
    simpa using core
  have normalizedHead := uniqueHead
  simp at normalizedHead
  simp [Cursor.nominalWithDependents,Cursor.nominalScopeWithDependents,Cursor.nominalSpine,
    Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,room,List.range'_succ,
    List.forIn_cons,nonterminal,children,noConj,noArguments,normalizedHead,terminal,pureOk,
    bind,Except.bind] <;> rfl

omit [DecidableEq E] in
def Cursor.nominalDependents (c : Cursor s) (keep : UD.DepRel → Bool) :
    Except Failure (List (Cursor s)) := do
  return (← c.nominalWithDependents keep).2

/-- One source demonstrative and its actual nominal head, referring to
the current instrument identity from the selected record. It does not
identify the head's independent object with a law-registration key or
supply a legal applicability judgment. -/
structure CurrentInstrumentReference (s : Selected db key) where
  private mk ::
  marker : Cursor s
  head : Cursor s
  instrument : LawSource.LawIdentity

def Cursor.currentInstrumentReference (marker : Cursor s) :
    Except Failure (CurrentInstrumentReference s) := do
  unless marker.node.children.isEmpty && marker.node.row.grammar.category == .lex .DET &&
      marker.node.row.grammar.dependency == some .det do throw .wrongSource
  let [payload] ← marker.semanticPayloads | throw .conflict
  unless payload.identity.isNone && payload.referent.isNone &&
      payload.meaning == some (.referentConstraint .currentInstrument) do throw .wrongSource
  let some parent := marker.parent? | throw .invalidTree
  unless [.lex .NOUN,.lex .PROPN].contains parent.node.row.grammar.category do throw .wrongSource
  let (head,markers) ← parent.nominalWithDependents (· == .det) true
  unless markers.map Cursor.id == [marker.id] && head.id != marker.id do throw .wrongSource
  let instrument := s.record.site.source.provision.law
  -- An explicitly named instrument may agree, but cannot override the
  -- verified source selected by the caller.
  let values ← head.semanticPayloads
  let named := values.filterMap (fun v => match v.meaning with
    | some (.lawIdentity law) => some law
    | _ => none)
  unless named.isEmpty || named == [instrument] do throw .wrongSource
  unless named.length == 1 || head.objectReference.isOk do throw .missingEvidence
  return ⟨marker,head,instrument⟩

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
  let some head := head | throw .missingField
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
private def Cursor.nominalAttachment (object : Cursor s) (request : Option Lean.Name) :
    Except Failure (Option (AttachmentChoice s)) := do
  let some name := request | return none
  let [choice] := (← s.attachments).filter (·.key == name) | throw .missingField
  let [[host]] := choice.groups | throw .wrongSource
  let [prior] := choice.prior | throw .wrongSource
  let h := host.node.row.grammar
  unless host.id == choice.host.id && h.adjunction && h.distribution == .distributive &&
      h.dependency.any (fun role => [UD.DepRel.acl,.nmod,.amod,.compound].contains role) do
    throw .wrongSource
  let some parent := host.parent? | throw .wrongSource
  let some parts := parent.children | throw .invalidTree
  unless parts.any (·.id == prior.id) && host.id < prior.node.start do throw .wrongSource
  let some actual := object.projectedGroup | throw .wrongSource
  let some original := prior.coordination | throw .wrongSource
  unless actual.modifiers.any (·.id == host.id) &&
      actual.members.map (·.id) == original.members.map (·.id) &&
      original.members.any (·.id == choice.target.id) do throw .wrongSource
  return some choice

omit [DecidableEq E] in
private def nominalMembers (fuel : Nat) (object : Cursor s) (shared : List (Cursor s))
    (collective : Bool) (choice : Option (AttachmentChoice s)) : Except Failure (List (NominalSelection s)) := do
  match fuel with
  | 0 => throw .invalidTree
  | n+1 =>
    if let some group := object.universalGroup.orElse (fun _ => object.projectedGroup) then
      let unresolved := collective || group.modifiers.any (fun m => m.node.row.grammar.distribution != .distributive)
      let members ← group.members.mapM fun member => do
        let some assigned := group.modifiersFor member | throw .wrongSource
        let selected := assigned.filter fun modifier => !choice.any (fun alt => alt.host.id == modifier.id &&
          !(alt.target.node.start ≤ member.node.start && member.id ≤ alt.target.id))
        nominalMembers n member (shared ++ selected) unresolved choice
      return members.flatten
    let (head,attached) ← object.nominalStructure
    return [⟨object,head,shared,attached,collective⟩]
termination_by structural fuel

omit [DecidableEq E] in
/-- One source selection through nested nominal groups; only actual
shared/distributive attachments cross a group boundary. -/
def Cursor.nominalSelectionsFor (object : Cursor s) (choice : Option Lean.Name) :
    Except Failure (List (NominalSelection s)) := do
  let selected ← object.nominalAttachment choice
  nominalMembers (object.id - object.node.start + 1) object [] false selected

omit [DecidableEq E] in
def Cursor.nominalSelections (object : Cursor s) : Except Failure (List (NominalSelection s)) :=
  object.nominalSelectionsFor none

omit [DecidableEq E] in
/-- A local nominal role uses the same typed source collector as the
predicate path. A nested qualifier has its own nominal scope. -/
def Cursor.nominalRoleMeaning (c : Cursor s) (role : UD.DepRel)
    (accept : SourceAtomicMeaning → Bool) : Except Failure (Option (Cursor s × SourcePayloadBinding)) := do
  Cursor.uniqueRoleMeaningIn (← c.nominalDependents (· == role)) role accept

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

/-- Structural apposition and a resolved independent interpretation are
not the same fact. Without an interpretation, the actual members remain
visible but acquire neither identity nor specification. -/
structure AppositionGeometry (s : Selected db key) where
  private mk ::
  head : Cursor s
  host : Cursor s
  supplement : Cursor s
  governor : Cursor s
  content : Cursor s
  reading : Option Interpretation.AppositionReading

private def apposNominal (c : Cursor s) : Bool :=
  [.lex .NOUN,.lex .PROPN,.lex .PRON].contains c.node.row.grammar.category

omit [DecidableEq E] in
private def appositionMaterial (supplement : Cursor s) :
    Except Failure (Cursor s × Option Interpretation.AppositionReading) := do
  let some children := supplement.children | throw .invalidTree
  let markers := children.filter (fun c => c.node.row.grammar.dependency == some .advmod)
  if markers.isEmpty then return (supplement,none)
  let [marker] := markers | throw .conflict
  let [content] := children.filter (fun c => c.id != marker.id) | throw .wrongSource
  unless marker.node.row.grammar.category == .lex .ADV && marker.node.children.isEmpty &&
      apposNominal content && content.node.row.grammar.dependency.isNone do throw .wrongSource
  let reading ← match marker.node.row.value with
    | none => pure none
    | some [binding] => match binding.meaning with
      | none => pure none
      | some (.appositionReading reading) => pure (some reading)
      | _ => throw .wrongSource
    | _ => throw .conflict
  return (content,reading)

omit [DecidableEq E] in
private def directApposition (head : Cursor s) : Except Failure (AppositionGeometry s) := do
  let mut host := head
  for _ in [head.id:s.record.tree.index.nodes.size] do
    let g := host.node.row.grammar
    unless apposNominal host && !g.adjunction &&
        g.dependency.isNone && g.details.confirmedApposition.isNone do throw .wrongSource
    let some parent := host.parent? | throw .missingField
    unless apposNominal parent do throw .wrongSource
    let some children := parent.children | throw .invalidTree
    let parts := children.filter (·.node.row.grammar.category != .lex .PUNCT)
    if parts.any (·.node.row.grammar.dependency == some .appos) then
      let [anchor,supplement] := parts | throw .conflict
      let label := supplement.node.row.grammar
      unless anchor.id == host.id && label.dependency == some .appos &&
          apposNominal supplement && host.id < supplement.node.start &&
          label.details.confirmedApposition.isNone &&
          (← host.nominalHead).id == head.id do throw .wrongSource
      let (content,reading) ← appositionMaterial supplement
      return ⟨head,host,supplement,parent,content,reading⟩
    host := parent
  throw .missingField

omit [DecidableEq E] in
/-- The supplement belongs to the actual governor, and an explicitly
confirmed target must have a unique claimant on this selected source.
A local lexical reading cannot contradict its confirmed interpretation. -/
def Cursor.appositionGeometry (head : Cursor s) : Except Failure (AppositionGeometry s) := do
  let some host := head.parent? | throw .missingField
  let g := host.node.row.grammar
  if g.details.confirmedApposition.isNone then return ← directApposition head
  unless !g.details.syntaxRefs.isEmpty do throw .missingField
  let some edge := g.details.confirmedApposition | throw .missingEvidence
  let links ← s.syntaxLinks
  for name in g.details.syntaxRefs do
    unless (← links.endpoint name).id == host.id do throw .wrongSource
  unless apposNominal host && (← host.nominalHead).id == head.id do throw .wrongSource
  let supplement ← links.endpoint edge.supplement
  let claimants := links.appositionClaims.filter (fun (_,claim) => claim.supplement == edge.supplement)
  unless claimants.map Prod.fst == [host.id] do throw .conflict
  let label := supplement.node.row.grammar
  unless label.dependency == some .appos && apposNominal supplement &&
      label.details.confirmedApposition.isNone && host.id < supplement.node.start do throw .wrongSource
  let some parent := host.parent? | throw .invalidTree
  let governor ← if parent.node.row.grammar.category == .lex .ADP then do
      let some (_,complement) := parent.adposition .obl | throw .wrongSource
      unless complement.id == host.id do throw .wrongSource
      let some outer := parent.parent? | throw .invalidTree
      pure outer
    else pure parent
  unless governor.node.children.contains supplement.id do throw .wrongSource
  let (content,reading) ← appositionMaterial supplement
  unless reading.all (· == edge.reading) do throw .conflict
  return ⟨head,host,supplement,governor,content,some edge.reading⟩

omit [DecidableEq E] in
def AppositionGeometry.members (a : AppositionGeometry s) : Except Failure (List (NominalSelection s)) :=
  a.content.nominalSelections

omit [DecidableEq E] in
/-- The interpreted view requires independent meaning, not merely a
grammatically valid apposition. It uses the same checked source geometry. -/
def Cursor.apposition (head : Cursor s) : Except Failure (Apposition s) := do
  let a ← head.appositionGeometry
  let some reading := a.reading | throw .missingEvidence
  return ⟨a.head,a.host,a.supplement,a.governor,reading⟩

open CnLaw.Quantitative

omit [DecidableEq E] in
/-- The direct numeric dependent and its unit use one source geometry
for measured and ordinal readings. The optional trailing temporal
delimiter is permitted only for ordinal calendar expressions, and
retains its independently typed meaning rather than being discarded. -/
def Cursor.numberUnitPair (phrase : Cursor s) (allowTemporalSuffix := false) :
    Except Failure (Cursor s × Cursor s × Option (Cursor s × Tense.Connective.Relation)) := do
  let some parts := phrase.children | throw .invalidTree
  let pair : Cursor s × Cursor s × Option (Cursor s × Tense.Connective.Relation) ← match parts with
    | [number,unit] => pure (number,unit,none)
    | [number,unit,marker] => do
      unless allowTemporalSuffix && marker.node.children.isEmpty &&
          marker.node.row.grammar.dependency == some .case &&
          [.lex .ADP,.lex .PART].contains marker.node.row.grammar.category do throw .wrongSource
      let some (.eventTimeRelation relation) := (← marker.bound).meaning | throw .missingEvidence
      pure (number,unit,some (marker,relation))
    | _ => throw .wrongSource
  let (number,unit,suffix) := pair
  unless number.node.row.grammar.category == .lex .NUM &&
      number.node.row.grammar.dependency == some .nummod &&
      unit.node.row.grammar.dependency.isNone && number.node.children.isEmpty &&
      unit.node.children.isEmpty do throw .wrongSource
  return (number,unit,suffix)

omit [DecidableEq E] in
/-- The original number-unit reader on its verified two-child source.
Neither a copied amount nor a source spelling can supply a missing unit. -/
theorem Cursor.numberUnitPair_fromChildren (phrase number unit : Cursor s)
    (children : phrase.children = some [number,unit])
    (numberCategory : number.node.row.grammar.category = .lex .NUM)
    (numberDependency : number.node.row.grammar.dependency = some .nummod)
    (unitDependency : unit.node.row.grammar.dependency = none)
    (numberTerminal : number.node.children = [])
    (unitTerminal : unit.node.children = []) :
    phrase.numberUnitPair = .ok (number,unit,none) := by
  have pureOk {A : Type} (x : A) : (pure x : Except Failure A) = .ok x := rfl
  simp [Cursor.numberUnitPair,children,numberCategory,numberDependency,unitDependency,
    numberTerminal,unitTerminal,pureOk,bind,Except.bind] <;> rfl

structure IndefiniteMeasure (s : Selected db key) where
  private mk ::
  number : Cursor s
  unit : Cursor s
  cardinality : IndefiniteCardinality
  measure : CnLaw.Quantitative.Unit

omit [DecidableEq E] in
/-- A source-indefinite measure has no numerical magnitude. -/
def Cursor.indefiniteMeasurePhrase (phrase : Cursor s) : Except Failure (IndefiniteMeasure s) := do
  let (number,unit,_) ← phrase.numberUnitPair
  let some (.indefiniteCardinality n) := (← number.bound).meaning | throw .missingEvidence
  let some (.quantityUnit u) := (← unit.bound).meaning | throw .missingEvidence
  return ⟨number,unit,n,u⟩

omit [DecidableEq E] in
/-- Absence is distinct from an explicitly indefinite quantity. Malformed
or competing measurements never become an implicit zero or one. -/
def Cursor.indefiniteMeasure (member : Cursor s) :
    Except Failure (Option (IndefiniteMeasure s)) := do
  let some children := member.children | throw .invalidTree
  let measures := children.filter (·.node.row.grammar.dependency == some .nummod)
  if measures.isEmpty then return none
  let [phrase] := measures | throw .conflict
  return some (← phrase.indefiniteMeasurePhrase)

omit [DecidableEq E] in
/-- Recover the explicit correspondence from each actual right member to a
local left endpoint. Every left member is covered, and no lexical child or
nested unrelated occurrence may contribute a second relation. -/
def Cursor.associatedMembers (subjects qualifiers : Cursor s) :
    Except Failure (List (Cursor s × Cursor s)) := do
  let some lhs := subjects.projectedGroup | throw .missingField
  let some rhs := qualifiers.projectedGroup | throw .missingField
  let links ← s.syntaxLinks
  for i in [qualifiers.node.start:qualifiers.id+1] do
    let some node := Cursor.at? s i | throw .invalidTree
    if node.node.row.grammar.details.pairedWith.isSome &&
        !(rhs.members.any (·.id == i)) then throw .wrongSource
  let pairs ← rhs.members.mapM fun member => do
    let some ref := member.node.row.grammar.details.pairedWith | throw .missingEvidence
    let owner ← links.endpoint ref
    unless lhs.members.any (·.id == owner.id) do throw .wrongSource
    return (owner,member)
  unless lhs.members.all (fun member => pairs.any (fun pair => pair.1.id == member.id))
    do throw .missingEvidence
  return pairs

omit [DecidableEq E] in
/-- The bijective reading is the explicitly associated relation with
unique left endpoints, not a positional zip. -/
def Cursor.pairedMembers (subjects qualifiers : Cursor s) :
    Except Failure (List (Cursor s × Cursor s)) := do
  let pairs ← subjects.associatedMembers qualifiers
  let ids := pairs.map (·.1.id)
  unless ids.eraseDups.length == ids.length do throw .conflict
  return pairs

end CnLaw.Syntax.Static
