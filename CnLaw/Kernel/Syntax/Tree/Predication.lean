import CnLaw.Kernel.Syntax.Tree.Nominal

/-! Bind a transitive predicate at its actual position. Coordination can
share an argument without transferring another conjunct's modal operator. -/
namespace CnLaw.Syntax.Static

variable {E : Type} {db : Registry E} {key : ProvisionId} {s : Selected db key}

structure Predication (s : Selected db key) where
  private mk ::
  predicate : Cursor s
  subject : Cursor s
  object : Cursor s
  modal : Option (Cursor s)
  distributed : List (Cursor s)

def Predication.modality (p : Predication s) : Option NKind :=
  p.modal.bind Cursor.modality

/-- Read only an explicit annotation at this occurrence. Projecting a
head here could leak the first conjunct's modality into its siblings. -/
private def annotatedModal (c : Cursor s) : Bool :=
  (c.node.row.value.isSome || c.node.row.grammar.references.any
    (fun link => match link with | .alias .. => true | _ => false)) && c.modality.isSome

/-- Only an explicitly marked operator can govern an independent clause. -/
def Cursor.normativeOperator (c : Cursor s) : Bool :=
  annotatedModal c &&
    c.modality.any (fun kind => match kind with
      | .prohibition | .duty | .right | .permission | .power => true
      | .exemption | .definition | .penalty | .effect | .procedure | .purpose | .other => false)

/-- A normative operator and the parties on its own side of the clause
boundary. A statutory adjunct belongs to the issuing authority alone. -/
structure GoverningModal (s : Selected db key) where
  private mk ::
  operator : Cursor s
  principal : Option (Cursor s)
  basis : Option (Cursor s)

private def governingModal (clause : Cursor s) : Option (GoverningModal s) := do
  let g := clause.node.row.grammar
  guard (g.category == .S && g.dependency == some .ccomp && !g.adjunction)
  let matrix ← clause.parent?
  let m := matrix.node.row.grammar
  guard (m.category == .lex .VERB && !m.adjunction &&
    [none,some UD.DepRel.conj].contains m.dependency)
  let parts ← matrix.children
  let (head,body,basis) ← match parts with
    | [h,c] => some (h,c,none)
    | [a,h,c] => do
      let label := a.node.row.grammar
      guard (label.adjunction && label.dependency == some .obl)
      let (prep,law) ← a.adposition .obl
      guard (prep.binding.bind (·.meaning) == some (.legalBasis .sourceRequired))
      some (h,c,some law)
    | _ => none
  let h := head.node.row.grammar
  guard (body.id == clause.id && h.category == .lex .VERB && h.dependency.isNone &&
    !h.adjunction && head.node.children.isEmpty && head.normativeOperator)
  let host ← matrix.parent?
  let actors := (← host.children).filter (·.node.row.grammar.dependency == some .nsubj)
  guard (host.node.row.grammar.category == .S && actors.length ≤ 1)
  return ⟨head,actors.head?,basis⟩

def Predication.governor (p : Predication s) : Option (GoverningModal s) := do
  let clause ← p.subject.parent?
  let gov ← governingModal clause
  guard ((← p.modal).id == gov.operator.id)
  return gov

/-- A purpose or instrument has its own object. Only explicit subject
control permits treating its predicate as a predication of the host. -/
structure OpenComplement (s : Selected db key) where
  private mk ::
  predicate : Cursor s
  preposition : Cursor s
  complement : Cursor s
  subject : Option (Cursor s)
  object : Cursor s

/-- Start at the named verbal leaf. Stop at the first clause. A local
object overrides an inherited one. An attachment or subordinate event
cannot borrow its host's participants. Multiple modal scopes require
a separate interpretation and are not silently collapsed. -/
private def predicatePath {α : Type} (verb : Cursor s)
    (finish : Option (Cursor s) → Option (Cursor s) → Option (Cursor s) → List (Cursor s) →
      Option (Cursor s × Cursor s) → Except Failure α)
    (boundary : Option (Cursor s) := none) : Except Failure α := do
  unless verb.node.children.isEmpty do throw .wrongSource
  let mut current := verb
  let mut controlled : Option (Cursor s) := none
  let mut object : Option (Cursor s) := none
  let mut modal : Option (Cursor s) := none
  let mut scopes := []
  for _ in [verb.id:s.record.tree.index.nodes.size] do
    let g := current.node.row.grammar
    if g.dependency == some .xcomp then
      unless controlled.isNone && g.category == .lex .VERB && !g.adjunction && g.details.controlledSubjectFrom.isNone do
        throw .wrongSource
      let some phrase := current.parent? | throw .invalidTree
      let label := phrase.node.row.grammar
      unless label.adjunction && label.dependency == some .advcl do throw .wrongSource
      let some (prep,body) := phrase.adposition .xcomp | throw .wrongSource
      let some clause := phrase.parent? | throw .invalidTree
      unless body.id == current.id && clause.node.row.grammar.category == .S do throw .wrongSource
      let subject ← if g.details.controlledSubject then do
          let some actor := clause.role .nsubj | throw .missingEvidence
          pure (some actor)
        else pure none
      return ← finish subject object modal scopes.reverse (some (prep,body))
    unless g.category == .lex .VERB && !g.adjunction &&
        [none,some UD.DepRel.conj].contains g.dependency do throw .wrongSource
    if annotatedModal current then
      if modal.isSome then throw .conflict
      modal := some current
    let some parent := current.parent? | throw .invalidTree
    let some parts := parent.children | throw .invalidTree
    -- A subsequent conjunct may predicate something of the object
    -- just introduced by its sibling. Require an explicit local link.
    if let some name := g.details.controlledSubjectFrom then
      unless boundary.isNone && controlled.isNone && g.dependency == some .conj && !g.details.controlledSubject &&
          parent.node.row.grammar.category == .lex .VERB do throw .wrongSource
      let [prior] := parts.filter (fun p => p.id < current.node.start &&
        p.node.row.grammar.category == .lex .VERB && !p.node.row.grammar.adjunction &&
        p.node.row.grammar.dependency.isNone) | throw .conflict
      let some target := prior.role .obj | throw .missingField
      unless (← s.syntaxEndpoint name true).id == target.id do throw .wrongSource
      controlled := some target
    let atBoundary := boundary.any (·.id == parent.id)
    let actors := parts.filter (·.node.row.grammar.dependency == some .nsubj)
    if parent.node.row.grammar.category == .S && !atBoundary then
      if boundary.isSome then throw .wrongSource
      let [subject] := actors | throw .missingField
      if let some governor := governingModal parent then
        if modal.isSome then throw .conflict
        modal := some governor.operator
      return ← finish (some (controlled.getD subject)) object modal scopes.reverse none
    if !actors.isEmpty && !(atBoundary && parent.node.row.grammar.category == .S) then
      throw .wrongSource
    let mut targets := parts.filter (·.node.row.grammar.dependency == some .obj)
    for part in parts do
      let label := part.node.row.grammar
      if label.category == .lex .ADP && label.adjunction && label.dependency == some .obl then
        if let some (head,complement) := part.adposition .obl then
          if (head.binding.bind (·.meaning)) == some (.participantRole .theme) then
            targets := complement :: targets
            continue
      if label.adjunction then
        if label.distribution == .distributive then scopes := part :: scopes
        else if boundary.isSome then
          -- Local qualifying material is not shared across sibling predicates.
          if parts.any (fun p => p.node.row.grammar.category == .lex .VERB &&
              p.node.row.grammar.dependency == some .conj) then throw .conflict
          scopes := part :: scopes
      -- A verbal auxiliary keeps its lexical POS. Only a local auxiliary
      -- relation licenses it to govern other predicate heads.
      let auxiliary := label.category == .lex .AUX ||
        (label.category == .lex .VERB && label.dependency == some .aux)
      if auxiliary && !label.adjunction && annotatedModal part then
        if modal.isSome then throw .conflict
        modal := some part
    match targets with
    | [] => pure ()
    | [target] => if object.isNone then object := some target
    | _ => throw .conflict
    if atBoundary then
      if parts.any (·.node.row.grammar.dependency == some .csubj) then throw .wrongSource
      let subject ← match actors with
        | [] => pure none
        | [actor] => pure (some actor)
        | _ => throw .conflict
      return ← finish subject object modal scopes.reverse none
    current := parent
  throw .invalidTree

/-- Resolve a condition predicate's own explicit actor. A higher clause
cannot supply a missing actor or pass through another normative operator. -/
def Cursor.conditionSubject (verb : Cursor s) : Except Failure (Cursor s) :=
  predicatePath verb fun subject _ modal _ controller => do
    unless modal.isNone && controller.isNone do throw .wrongSource
    let some actor := subject | throw .missingEvidence
    return actor

def Cursor.openComplement (verb : Cursor s) : Except Failure (OpenComplement s) :=
  predicatePath verb fun subject object _ _ parent => do
    let some (prep,body) := parent | throw .wrongSource
    let some target := object | throw .missingField
    return ⟨verb,prep,body,subject,target⟩

def Cursor.predication (verb : Cursor s) : Except Failure (Predication s) :=
  predicatePath verb fun subject object modal scopes _ => do
    let some subject := subject | throw .missingEvidence
    let some target := object | throw .missingField
    return ⟨verb,subject,target,modal,scopes⟩

/-- Compile the independent predicate's actual shared subject and local
condition scopes. The lexical verb and modal must belong to this direct
governing phrase; a sibling cannot lend its condition or modality. -/
def Cursor.predicationAssessment (root verb : Cursor s) :
    Except ConditionError (CompiledCondition Facts ConditionAssessment) := do
  let .ok p := verb.predication | throw .invalidScope
  let some modal := p.modal | throw .invalidScope
  let some children := root.children | throw .invalidScope
  unless children.any (·.id == verb.id) && children.any (·.id == modal.id) do
    throw .invalidScope
  let subject := p.subject
  let contains := root.node.start ≤ subject.node.start && subject.id ≤ root.id
  let disjoint := subject.id < root.node.start || root.id < subject.node.start
  unless contains || disjoint do throw .invalidScope
  let localPlan ← interpretAssessmentAt (s := s) root.id root.node root.located
  let shared ← if contains then pure none else
    interpretAssessmentAt (s := s) subject.id subject.node subject.located
  let plans := [shared, localPlan].filterMap (fun plan => plan)
  match plans with
  | [] => return ⟨fun _ => ⟨.established, [], []⟩, []⟩
  | [plan] => return plan
  | _ =>
    let some plan ← CompiledCondition.ofChildren ConditionAssessment.group (some .all) plans |
      throw .invalidScope
    unless plan.inputs.eraseDups.length == plan.inputs.length do throw .duplicateInput
    return plan

/-- A predicate in the content of an ascribed nominal norm. Holder and
explicit embedded actor remain distinct; no missing object or actor is invented. -/
structure AscribedAction (s : Selected db key) where
  private mk ::
  position : Position s
  predicate : Cursor s
  subject : Option (Cursor s)
  object : Option (Cursor s)
  modifiers : List (Cursor s)

/-- The norm's actual relative-clause modifier licenses the boundary, not
an arbitrary ancestor containing the same lexical action. -/
def Cursor.ascribedAction (root verb : Cursor s) : Except Failure (AscribedAction s) := do
  let some positions := root.ascriptions | throw .wrongSource
  let candidates := positions.flatMap fun position =>
    position.modifiers.filterMap fun modifier =>
      if modifier.node.row.grammar.dependency == some .acl && modifier.node.row.grammar.adjunction &&
          modifier.node.start ≤ verb.id && verb.id ≤ modifier.id then
        some (position,modifier) else none
  let [(position,boundary)] := candidates |
    throw (if candidates.isEmpty then .wrongSource else .conflict)
  unless position.holder.node.row.grammar.dependency == some .nsubj do throw .wrongSource
  predicatePath verb (fun subject object modal scopes controller => do
    unless modal.isNone && controller.isNone do throw .wrongSource
    return ⟨position,verb,subject,object,scopes⟩) (some boundary)

/-- An explicit clausal object has a predicate of its own. Require that
exact predicate as part of the request, and never infer an actor for it.
This view exposes its content only when it is the sole complement. -/
def Cursor.reportedContent (verb inner : Cursor s) : Except Failure (Predication s) :=
  predicatePath verb fun subject object modal scopes _ => do
    let some subject := subject | throw .missingEvidence
    if object.isSome then throw .conflict
    let some parent := verb.parent? | throw .wrongSource
    let some clause := parent.role .ccomp | throw .missingField
    let some head := clause.head | throw .missingEvidence
    unless clause.node.row.grammar.category == .S && head.id == inner.id &&
        head.node.row.grammar.category == .lex .VERB && head.node.children.isEmpty do
      throw .wrongSource
    let some target := clause.role .obj | throw .missingField
    return ⟨verb,subject,target,modal,scopes⟩

/-- A governed activity without a direct object. Its subject belongs to
the embedded clause, not to the authority governing that clause. -/
structure Activity (s : Selected db key) where
  private mk ::
  predicate : Cursor s
  subject : Cursor s
  modal : Cursor s
  distributed : List (Cursor s)

def Cursor.activity (verb : Cursor s) : Except Failure (Activity s) :=
  predicatePath verb fun subject object modal scopes _ => do
    let some subject := subject | throw .missingEvidence
    if object.isSome then throw .wrongSource
    let some operator := modal | throw .missingField
    return ⟨verb,subject,operator,scopes⟩

/-- A bound target retains its source occurrence. In particular, two
objects governed by one verb need not have the same evidence. -/
structure BoundTarget (s : Selected db key) where
  private mk ::
  frame : Predication s
  member : Cursor s
  modifiers : List (Cursor s)
  nominalAttachments : List (Cursor s)
  hasCollectiveNominalAttachment : Bool

/-- Within a single argument a local condition requires no distribution
marker. Follow the nominal spine only, stopping at nested coordination
or an ambiguous head. Do not descend into possessor or relative clauses. -/
private def argumentAttachments (arg : Cursor s) : Except Failure (List (Cursor s)) := do
  let mut node := arg
  let mut result := []
  for _ in [:arg.id - arg.node.start + 1] do
    if node.node.children.isEmpty || node.coordination.isSome then break
    let some children := node.children | throw .invalidTree
    for part in children do
      let row := part.node.row
      if row.grammar.adjunction || row.grammar.dependency.any (fun d =>
          [UD.DepRel.nmod,.amod,.compound,.acl].contains d) then
        result := part :: result
    let [head] := children.filter (fun p =>
      let g := p.node.row.grammar
      g.dependency.isNone && !g.adjunction &&
        [.lex .NOUN, .lex .PROPN, .lex .PRON, .lex .NUM].contains g.category) | break
    node := head
  return result.reverse

private def localConditions (attachments : List (Cursor s)) : List (Cursor s) :=
  attachments.filter fun part =>
    let row := part.node.row
    row.grammar.adjunction && (row.input.isSome || row.group.isSome)

/-- Distribute only explicitly marked modifiers. A shared qualification
belongs to the enclosing group unless the author marked distribution. -/
def Predication.targets (frame : Predication s) : Except Failure (List (BoundTarget s)) := do
  if let some group := frame.object.projectedGroup then
    return ← group.members.mapM fun member => do
      let some shared := group.modifiersFor member | throw .wrongSource
      let attached ← argumentAttachments member
      return ⟨frame,member,frame.distributed ++ shared ++ localConditions attached, shared ++ attached,
        group.modifiers.any (fun modifier => modifier.node.row.grammar.distribution != .distributive)⟩
  let attached ← argumentAttachments frame.object
  return [⟨frame,frame.object,frame.distributed ++ localConditions attached,attached,false⟩]

/-- A coordinated subject is not its first member. This projection
retains real occurrences, without assigning thematic agency. -/
def Predication.subjectMembers (frame : Predication s) : Except Failure (List (Cursor s)) := do
  if let some group := frame.subject.projectedGroup then
    unless group.modifiers.isEmpty do throw .missingEvidence
    return group.members
  return [frame.subject]

/-- A selected embedded lexical predicate, including an intransitive or
subjectless one. The caller must validate the attachment boundary. -/
structure EmbeddedPredication (s : Selected db key) where
  private mk ::
  clause : Cursor s
  predicate : Cursor s
  subject : Option (Cursor s)
  object : Option (Cursor s)
  modifiers : List (Cursor s)

private def embeddedAt (clause verb : Cursor s) : Except Failure (EmbeddedPredication s) :=
  predicatePath verb (fun subject object modal modifiers controller => do
    unless modal.isNone && controller.isNone do throw .wrongSource
    return ⟨clause,verb,subject,object,modifiers⟩) (some clause)

/-- Enumerate the actual verbal projection, not arbitrary descendants.
Independent embedded clauses are kept out of the host predicate list. -/
private def embeddedMembers (clause : Cursor s) : Except Failure (List (Cursor s)) := do
  let some parts := clause.children | throw .invalidTree
  let verbs := parts.filter fun part =>
    let g := part.node.row.grammar
    g.category == .lex .VERB && !g.adjunction &&
      [none,some UD.DepRel.conj].contains g.dependency
  let [host] := verbs | throw .missingField
  if let some group := host.projectedGroup then
    unless group.modifiers.isEmpty do throw .missingEvidence
    return ← group.members.mapM fun member => do
      if member.node.children.isEmpty then return member
      let some verb := member.head | throw .missingField
      return verb
  if host.node.children.isEmpty then return [host]
  let some verb := host.head | throw .missingField
  return [verb]

def Cursor.relativePredications (clause : Cursor s) : Except Failure (List (EmbeddedPredication s)) := do
  let g := clause.node.row.grammar
  -- An explicitly verbal lexical relative is itself the selected predicate.
  -- A missing expressed participant is not the host's participant.
  if g.dependency == some .acl && g.category == .lex .VERB && clause.node.children.isEmpty then
    return [⟨clause,clause,none,none,[]⟩]
  unless g.adjunction && g.dependency == some .acl &&
      [PhraseStructure.Cat.S,.lex .VERB].contains g.category do throw .wrongSource
  (← embeddedMembers clause).mapM (embeddedAt clause)

/-- A real clausal complement of an adposition, not an arbitrary
descendant bearing matching text or an inferred subject. -/
def Cursor.clausalModifierPredications (scope : Cursor s) : Except Failure (List (EmbeddedPredication s)) := do
  let g := scope.node.row.grammar
  unless g.adjunction && g.dependency == some .advmod &&
      g.category == .lex .ADP do throw .wrongSource
  let some (prep,clause) := scope.adposition .advcl | throw .wrongSource
  -- This is a clausal adpositional modifier, not a claim that every
  -- such modifier is a teleological legal purpose.
  unless prep.node.children.isEmpty && clause.node.row.grammar.category == .S do throw .wrongSource
  (← embeddedMembers clause).mapM (embeddedAt clause)

/-- An observation is about a modifier at a particular action and object.
It cannot establish another conjunct by sharing only the modifier. -/
def BoundTarget.evaluate (t : BoundTarget s) (subject : Organization.FactStatus)
    (observe : Cursor s → Cursor s → Cursor s → Organization.FactStatus) :
    Organization.FactStatus :=
  subject.and (Organization.FactStatus.all
    (t.modifiers.map fun m => observe m t.frame.predicate t.member))

/-- The subject and every distributed observation must be established
for this very predicate and member. No closed-world assumption is used. -/
theorem BoundTarget.evaluate_established_iff (t : BoundTarget s)
    (subject : Organization.FactStatus)
    (observe : Cursor s → Cursor s → Cursor s → Organization.FactStatus) :
    t.evaluate subject observe = .established ↔
      subject = .established ∧
        ∀ m ∈ t.modifiers, observe m t.frame.predicate t.member = .established := by
  simp [evaluate, Organization.FactStatus.and_eq_established_iff,
    Organization.FactStatus.all_eq_established_iff]

end CnLaw.Syntax.Static
