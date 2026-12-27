import CnLaw.Kernel.Syntax.Query.Evidence

/-! Common source-query interface and typed factual query contracts. -/
namespace CnLaw.Syntax

open CnLaw.Organization
open Objects (ObjectId)

/-- Check the complete declared reference path against the selected target
query, including each actual source edition. Equal endpoint values or
spellings do not imply equal source occurrences. -/
def SourceQuery.referencesExactly (query target : SourceQuery Component Value) : Bool :=
  match query.reference, (query.withReference target).reference with
  | some actual, some expected =>
    actual.name == expected.name && actual.reading.source == expected.reading.source &&
      actual.path.map (fun (name, reading) => (name, reading.source)) ==
        expected.path.map (fun (name, reading) => (name, reading.source)) &&
      query.tree.matchesReading query.reading && target.tree.matchesReading target.reading
  | _, _ => false

/-- A caller selects a factual case contract, not a source wiring
procedure. The ordinary and shared-member evaluations use the same
source rule and its actual node identity. -/
class SourceQueryEvaluation (Value Case : Type) (Result : outParam Type) where
  evaluate {Component : Type u} : SourceQuery Component Value → Case → Result
  localOccurrence : Bool := false

def SourceQuery.evaluate (query : SourceQuery Component Value) (facts : Case)
    [SourceQueryEvaluation.{u} Value Case Result] : Result :=
  SourceQueryEvaluation.evaluate
    (if SourceQueryEvaluation.localOccurrence (Value := Value) (Case := Case) then query else query.resolved) facts

structure RuleCase (Facts : Type) where
  scope : FactStatus
  facts : Facts

instance [ConditionEvidence.{u} Facts Input] :
    SourceQueryEvaluation.{u} (RulePair.Rule (FactStatus × Input) Effect FactStatus)
      (RuleCase Facts) (Except ConditionError (ConditionalConclusion Effect)) where
  evaluate query facts := query.tree.queryRule query.model query.field
    facts.scope facts.facts (agreement := none)

/-- Use the same generated rule query when a case supplies subject and
local trigger facts through separate evidence providers. -/
def SourceQuery.subjectTriggerStatus
    (query : SourceQuery Component (RulePair.Rule (FactStatus × (ObjectId → FactStatus)) Effect FactStatus))
    (scope : FactStatus) (subject trigger : ObjectId → FactStatus) : Except ConditionError FactStatus :=
  (query.evaluate (RuleCase.mk scope (RoleConditionEvidence.subjectAndTrigger subject trigger))).map (·.status)

/-- Paired evidence has a certified source map. Keeping this case result
as a status retains the existing kernel proof for arbitrary providers,
rather than rechecking applicability by a decision on supplied facts. -/
structure PairedRuleCase where
  scope : FactStatus
  observe : ObjectId → ObjectId → FactStatus

instance :
    SourceQueryEvaluation.{u} (RulePair.Rule (FactStatus × (ObjectId → FactStatus)) Effect FactStatus)
      PairedRuleCase (Except ConditionError FactStatus) where
  evaluate query facts :=
    if valid : (query.tree.matchesReading query.reading &&
        (query.tree.pairedObjectBindings (sourceNode query.name)).toOption.isSome) = true then
      .ok (query.tree.derivePairedQuery query.model query.field facts.scope valid facts.observe)
    else .error .invalidScope

/-- Once the static source map is certified by the kernel, the public
evaluation is definitionally the same observed rule. Proofs about all case
facts need not normalize an entire structural error branch. -/
theorem SourceQuery.evaluatePaired_eq
    (query : SourceQuery Component (RulePair.Rule (FactStatus × (ObjectId → FactStatus)) Effect FactStatus))
    (facts : PairedRuleCase)
    (valid : (query.resolved.tree.matchesReading query.resolved.reading &&
      (query.resolved.tree.pairedObjectBindings (sourceNode query.resolved.name)).toOption.isSome) = true) :
    query.evaluate facts = .ok
      (query.resolved.tree.derivePairedQuery query.resolved.model query.resolved.field facts.scope valid facts.observe) := by
  change (if h : (query.resolved.tree.matchesReading query.resolved.reading &&
    (query.resolved.tree.pairedObjectBindings (sourceNode query.resolved.name)).toOption.isSome) = true then
      Except.ok (query.resolved.tree.derivePairedQuery query.resolved.model query.resolved.field facts.scope h facts.observe)
    else Except.error ConditionError.invalidScope : Except ConditionError FactStatus) = _
  rw [dite_eq_left valid]

/-- The authority of a selected content clause is the overt subject of
its actual governing verb. A relative, adverbial or other unmodeled
attachment cannot inherit an outer authority. -/
private def SourceQuery.governingSubject? (query : SourceQuery Component Value) : Option ObjectId := do
  let some (path, _, _) := (query.tree.ruleOccurrence (sourceNode query.name)).toOption | none
  let some clause := query.tree.enclosingClauseAt? path | none
  if clause.depth == 0 then return ← ClauseTree.subjectObject? query.tree clause
  let some selected := query.tree.subtreeAt clause | none
  guard (selected.value.cat.dependency == some .ccomp || selected.value.cat.dependency == some .xcomp)
  let parentPath : GornAddress := ⟨clause.toList.dropLast⟩
  let some parent := query.tree.subtreeAt parentPath | none
  guard (parent.value.cat.linguistic == some (.lex .VERB))
  let some outer := query.tree.enclosingClauseAt? parentPath | none
  ClauseTree.subjectObject? query.tree outer

/-- The actual party and independently assessable case observations.
The source's stipulated authority is resolved from the clause, never supplied
by the author of the query or guessed from an identity spelling. -/
structure ScopedAuthorityCase where
  scope : FactStatus
  party : ObjectId
  evidence : ScopedPredicateEvidence

instance :
    SourceQueryEvaluation.{u} (RulePair.Rule (FactStatus × (ObjectId → FactStatus)) Effect FactStatus)
      ScopedAuthorityCase (Except ConditionError (ConditionalConclusion Effect)) where
  evaluate query facts := do
    let some authority := query.governingSubject? | throw .invalidScope
    query.tree.queryRule query.model query.field
      (Observation.partyScope facts.scope authority facts.party) facts.evidence (agreement := none)

/-- A typed action case selects facts about its own actor, action and
matter. The actual rule already supplies the allowed tuples. -/
structure RelationActionCase (Actor Action Matter : Type) where
  actor : Actor
  action : Action
  matter : Matter
  facts : Matter → ObjectId → FactStatus

structure DatedRelationActionCase (Instant : Type) where
  evidence : RelationClaims.EvidenceAt Instant
  action : RelationClaims.ActionCase

private def SourceQuery.hasRuleSource (query : SourceQuery Component Value) : Bool :=
  query.tree.matchesReading query.reading && (query.tree.ruleOccurrence (sourceNode query.name)).isOk

instance [BEq Actor] [BEq Action] [BEq Matter] :
    SourceQueryEvaluation.{u}
      (RulePair.Rule (FactStatus × (ObjectId → FactStatus))
        (NKind × Actor × List (Action × Matter × Qualifiers)) FactStatus)
      (RelationActionCase Actor Action Matter) (Except ConditionError (Option FactStatus)) where
  evaluate query facts :=
    if query.hasRuleSource then
      .ok (RelationClaims.inScope query.value facts.actor facts.action facts.matter facts.facts)
    else .error .invalidScope

/-- A concrete source proof lets the kernel reduce arbitrary case facts
without repeatedly normalizing the source check. -/
theorem SourceQuery.evaluateRelation_eq [BEq Actor] [BEq Action] [BEq Matter]
    (query : SourceQuery Component
      (RulePair.Rule (FactStatus × (ObjectId → FactStatus))
        (NKind × Actor × List (Action × Matter × Qualifiers)) FactStatus))
    (facts : RelationActionCase Actor Action Matter)
    (valid : query.resolved.hasRuleSource = true) :
    query.evaluate facts = .ok (RelationClaims.inScope query.resolved.value facts.actor facts.action facts.matter facts.facts) := by
  change (if query.resolved.hasRuleSource then _ else _) = _
  simp [valid]

instance :
    SourceQueryEvaluation.{u}
      (RulePair.Rule (FactStatus × (ObjectId → FactStatus))
        (NKind × ObjectId × List (ObjectId × ObjectId × Qualifiers)) FactStatus)
      (DatedRelationActionCase Instant) (Except ConditionError (Option FactStatus)) where
  evaluate query facts :=
    if query.hasRuleSource then .ok (RelationClaims.inScopeAt query.value facts.evidence facts.action)
    else .error .invalidScope

/-- A model question asks for the selected source model itself, before
any case-specific facts are supplied. The same entry supports other
typed structural and legal case evaluations. -/
inductive SourceModelCase where
  | selected

instance : SourceQueryEvaluation.{u} (LegalModel Model) SourceModelCase
    (Except ConditionError (LegalModel Model)) where
  localOccurrence := true
  evaluate query
    | .selected =>
      if query.tree.matchesReading query.reading && query.value.reading.source == query.reading.source then
        .ok query.value
      else .error .invalidScope

/-- Select an existing competing interpretation by its declared key,
not by a caller-reconstructed list of source endpoints. -/
structure SyntaxChoiceCase where
  choice : Option Lean.Name

instance {defaultModel : Model} {observe : Model → Input → Output} :
    SourceQueryEvaluation.{u} (SyntaxModelAlternative defaultModel observe) SyntaxChoiceCase
      (Except SyntaxSelectionError Model) where
  evaluate query facts := do
    unless query.tree.matchesReading query.reading do throw .invalidCandidateTree
    let selected ← query.tree.selectSyntaxModel facts.choice defaultModel [query.value]
    if let some key := facts.choice then
      let some expected := query.syntaxOrigins | throw .invalidCandidateTree
      let some actual := query.tree.syntaxOrigins? | throw .invalidCandidateTree
      unless (expected.filter (·.key == key)) == (actual.filter (·.key == key)) &&
          (expected.filter (·.key == key)).length == 1 do
        throw .invalidCandidateTree
    return selected

/-- The concrete qualification frame already has the actual nominal
head binding. Reuse that binding for the ordinary argument view, rather
than walking the same source independently. Missing or category-only
qualification does not invalidate an otherwise valid grammatical head. -/
structure SourceNominalArgument where
  members : List (SourceBinding (Option ObjectId))
  geometry : List SourceNominalMember
  deriving BEq

def SourceNominalArgument.frames (argument : SourceNominalArgument) : List SourceNominalFrame :=
  (argument.geometry.mapM SourceNominalMember.frame?).getD []

def ClauseTree.nominalArgumentBindings? (node : ClauseTree Component) :
    Option SourceNominalArgument := do
  guard (node.value.cat.isNominalConstituent)
  let raw ← node.nominalMembersWithAttachments
  let members ← raw.mapM (·.headBinding)
  guard (!members.isEmpty)
  return ⟨members, raw⟩

private def ClauseTree.nominalMemberBindings? (node : ClauseTree Component) :
    Option (List (SourceBinding (Option ObjectId))) :=
  (ClauseTree.nominalArgumentBindings? node).map (·.members)

private def ClauseTree.nominalMembers? (node : ClauseTree Component) : Option (List ObjectId) :=
  (ClauseTree.nominalMemberBindings? node).bind (List.mapM (·.value))

/-- A locally realized verbal head. Unmarked competing predicate heads
are ambiguous; a bound verb in a dependent subtree cannot fill this role. -/
def ClauseTree.predicateHead? (node : ClauseTree Component) : Option ObjectId := do
  let binding ← node.uniqueSourceHead? fun child =>
    child.value.cat.linguistic == some (.lex .VERB) &&
      child.value.cat.dependency.isNone && (!child.value.cat.objectBindings.isEmpty)
  binding.value

/-- A nominal argument has actual resolved members. A clausal argument
is the complete source occurrence, not the identity of its inner head. -/
inductive SourceArgumentValue where
  | nominal (members : List (SourceBinding (Option ObjectId)))
  | clause (binding : Option (SourceBinding (Option ObjectId)))
  | dependent (binding : Option (SourceBinding (Option ObjectId)))
  deriving BEq

/-- Named grammatical arguments with their exact source occurrence. -/
structure SourceArgumentBinding where
  role : UD.DepRel
  source : GornAddress
  value : SourceArgumentValue
  nominalStructure : List SourceNominalMember := []
  /-- An actual adpositional head is distinct from its oblique referent.
  A grammatical-only head has a location without an invented identity. -/
  adposition : Option (GornAddress × Option (SourceBinding (Option ObjectId))) := none
  deriving BEq

def SourceArgumentBinding.nominalFrames (argument : SourceArgumentBinding) : List SourceNominalFrame :=
  (argument.nominalStructure.mapM SourceNominalMember.frame?).getD []

structure SourcePredicateFrame where
  source : GornAddress
  headSource : GornAddress
  headBinding : Option (SourceBinding (Option ObjectId))
  arguments : List SourceArgumentBinding
  /-- When the predicate is a nominal constituent, retain its actual head and
  qualification geometry (including a typed category referent). -/
  nominalHead : Option SourceNominalMember := none
  deriving BEq

def SourcePredicateFrame.head (frame : SourcePredicateFrame) : Option Lean.Name :=
  frame.headBinding.map (·.declaration)

def SourcePredicateFrame.predicate (frame : SourcePredicateFrame) : Option ObjectId :=
  frame.headBinding.bind (·.value)

def SourcePredicateFrame.argumentAt? (frame : SourcePredicateFrame) (role : UD.DepRel) :
    Option SourceArgumentBinding := do
  let [argument] := frame.arguments.filter (·.role == role) | none
  return argument

def SourcePredicateFrame.memberBindingsAt? (frame : SourcePredicateFrame) (role : UD.DepRel) :
    Option (List (SourceBinding (Option ObjectId))) := do
  let argument ← frame.argumentAt? role
  let .nominal members := argument.value | none
  return members

def SourcePredicateFrame.membersAt? (frame : SourcePredicateFrame) (role : UD.DepRel) :
    Option (List ObjectId) :=
  (frame.memberBindingsAt? role).bind (List.mapM (·.value))

def SourcePredicateFrame.clauseAt? (frame : SourcePredicateFrame) (role : UD.DepRel) :
    Option GornAddress := do
  let argument ← frame.argumentAt? role
  let .clause _ := argument.value | none
  return argument.source

/-- One argument may have several actual members, or one typed whole
clause/dependent. Never reach into a dependent clause for a convenient value. -/
def SourceArgumentBinding.bindings (argument : SourceArgumentBinding) :
    List (SourceBinding (Option ObjectId)) :=
  match argument.value with
  | .nominal members => members
  | .clause binding | .dependent binding => binding.toList

/-- A whole clause may have its own explicit typed model. It is not the
identity of an arbitrarily chosen lexical word inside the clause. -/
def SourcePredicateFrame.singleBindingAt? (frame : SourcePredicateFrame) (role : UD.DepRel) :
    Option (SourceBinding (Option ObjectId)) := do
  let argument ← frame.argumentAt? role
  let [binding] := argument.bindings | none
  return binding

/-- Project the actual independent typed payload while retaining the
source occurrence and all of its reference metadata. -/
def SourceBinding.projectMeaning? (binding : SourceBinding (Option ObjectId))
    (project : SourceAtomicMeaning → Option Value) : Option (SourceBinding Value) := do
  let meaning ← binding.meaning
  let value ← project meaning
  return ⟨binding.source, binding.declaration, binding.dependency, binding.semanticSlot,
    binding.referent, value, binding.meaning⟩

/-- Select a typed modifier by its actual governed source, native role
and independently typed payload. Two actual matching occurrences remain
ambiguous; equality of their values does not merge their sources. -/
def SourceNominalFrame.meaningBindingAt? (frame : SourceNominalFrame)
    (governed : GornAddress) (role : UD.DepRel)
    (project : SourceAtomicMeaning → Option Value) : Option (SourceBinding Value) := do
  let [binding] := (frame.meanings.filter (fun edge => edge.governed.source == governed && edge.role == role)).filterMap
    (fun edge => edge.modifier.projectMeaning? project) | none
  return binding

def SourceNominalFrame.quantifierAt? (frame : SourceNominalFrame) (governed : GornAddress)
    (role : UD.DepRel := .det) : Option LegalModel.ScopeQuantifier :=
  (frame.meaningBindingAt? governed role SourceAtomicMeaning.quantifier?).map (·.value)

def SourcePredicateFrame.meaningBindingsAt (frame : SourcePredicateFrame) (role : UD.DepRel)
    (project : SourceAtomicMeaning → Option Value) : List (SourceBinding Value) :=
  ((frame.arguments.filter (·.role == role)).flatMap (·.bindings)).filterMap (·.projectMeaning? project)

/-- Select the unique bound value of the requested semantic type and
actual role. Different kinds of modifier can share a syntactic dependency;
two matching typed occurrences are ambiguous even if their values agree. -/
def SourcePredicateFrame.meaningBindingAt? (frame : SourcePredicateFrame) (role : UD.DepRel)
    (project : SourceAtomicMeaning → Option Value) : Option (SourceBinding Value) := do
  let [binding] := frame.meaningBindingsAt role project | none
  return binding

/-- A quantifier comes from the actual typed payload, not a lexical guess
or an accidental unique adverbial label. -/
def SourcePredicateFrame.quantifierBindingAt? (frame : SourcePredicateFrame) (role : UD.DepRel) :
    Option (SourceBinding LegalModel.ScopeQuantifier) :=
  frame.meaningBindingAt? role SourceAtomicMeaning.quantifier?

def SourcePredicateFrame.quantifierAt? (frame : SourcePredicateFrame) (role : UD.DepRel) :
    Option LegalModel.ScopeQuantifier :=
  (frame.quantifierBindingAt? role).map (·.value)

/-- The explicit legal modality can be realized by the head or by its
actual auxiliary or copula. A grammatical marker without a modality payload does
not create one; simultaneous typed sources stay ambiguous. -/
def SourcePredicateFrame.modalityBinding? (frame : SourcePredicateFrame) :
    Option (SourceBinding CnLaw.NKind) := do
  let project := fun meaning => match meaning with
    | SourceAtomicMeaning.modality value => some value
    | _ => none
  let candidates := (frame.headBinding.bind (·.projectMeaning? project)).toList ++
    frame.meaningBindingsAt .aux project ++ frame.meaningBindingsAt .cop project
  let [binding] := candidates | none
  return binding

def SourcePredicateFrame.modality? (frame : SourcePredicateFrame) : Option CnLaw.NKind :=
  (frame.modalityBinding?).map (·.value)

/-- The actual lexical predication may independently assign its
understood participant's thematic role. It is no invented action ID. -/
def SourcePredicateFrame.participantRole? (frame : SourcePredicateFrame) :
    Option (SourceBinding ArgumentStructure.ThetaRole) :=
  frame.headBinding.bind (fun head => head.projectMeaning? fun meaning => match meaning with
    | .participantRole role => some role
    | _ => none)

/-- Only an actual interpreted legal-source preposition, in a resolved
adpositional argument, supplies this basis. Multiple source requirements
need their own scope, not a silently chosen instrument. -/
private def SourcePredicateFrame.legalBasisArgument? (frame : SourcePredicateFrame) :
    Option SourceArgumentBinding := do
  let [argument] := frame.arguments.filter (fun argument => argument.adposition.any (fun (_, head) =>
    head.any (fun binding => binding.meaning == some (.legalBasis .sourceRequired)))) | none
  return argument

def SourcePredicateFrame.legalBasisBinding? (frame : SourcePredicateFrame) : Option (SourceBinding ObjectId) := do
  let argument ← frame.legalBasisArgument?
  let .nominal [member] := argument.value | none
  member.object?

/-- A provision-specific authority is the actual legal-source argument's
unique qualified nominal. Reading a generic law does not invent a provision,
nor can an adjectival or another predicate's modifier supply its instrument. -/
def SourcePredicateFrame.legalProvision? (frame : SourcePredicateFrame) :
    Option (ObjectId × ObjectId) := do
  let argument ← frame.legalBasisArgument?
  let .nominal [member] := argument.value | none
  let [nominal] := argument.nominalFrames | none
  guard (nominal.headBinding.source == member.source && some nominal.head == member.value)
  Observation.ProvisionReference.operands nominal

/-- A single grammatical subject argument may contain several actual
nominal members. Their source occurrences are distinct; this does not
interpret coordination as individual legal responsibility. -/
def SourcePredicateFrame.subjectBindings? (frame : SourcePredicateFrame) :
    Option (List (SourceBinding (Option ObjectId))) := do
  let [subject] := frame.arguments.filter (fun arg => [.nsubj, .csubj].contains arg.role) | none
  let bindings := subject.bindings
  guard (!bindings.isEmpty)
  return bindings

def SourcePredicateFrame.subjectBinding? (frame : SourcePredicateFrame) :
    Option (SourceBinding (Option ObjectId)) := do
  let [binding] ← frame.subjectBindings? | none
  return binding

/-- Resolve one actual coordinated qualifier group adjacent to the
independently interpreted extent marker at the nominal scope. Both come
from the same nominal attachment frame, including nested qualifiers.
The caller may not replace the group or its scope by a matching name. -/
def ClauseTree.enumerationFor? (tree : ClauseTree Component) (frame : SourceNominalFrame) :
    Option (SourceBinding CnLaw.Interpretation.EnumerationExtent × List (SourceBinding ObjectId)) := do
  let [marker] := frame.meanings.filter (fun edge =>
    edge.governed.source == frame.headBinding.source &&
    [.det, .advmod].contains edge.role &&
    (edge.modifier.projectMeaning? (fun meaning => match meaning with
      | .enumerationExtent value => some value | _ => none)).isSome) | none
  let extent ← marker.modifier.projectMeaning? (fun meaning => match meaning with
    | .enumerationExtent value => some value | _ => none)
  guard (marker.attachment.depth == frame.source.depth + 1 &&
    marker.attachment.take frame.source.depth == frame.source)
  let some scopeNode := tree.subtreeAt frame.source | none
  let markerIndex ← marker.attachment.toList.getLast?
  let groups := (frame.qualifications.map (·.attachment)).eraseDups.filterMap fun path => do
    guard (path.depth > frame.source.depth && path.take frame.source.depth == frame.source)
    let branchIndex ← (path.take (frame.source.depth + 1)).toList.getLast?
    guard (branchIndex != markerIndex)
    guard (scopeNode.children.zipIdx.all (fun (child, index) =>
      !(min markerIndex branchIndex < index && index < max markerIndex branchIndex) ||
      (child.children.isEmpty && child.value.cat.linguistic == some (.lex .PUNCT))))
    let some group := tree.subtreeAt path | none
    let view ← (ClauseTree.layout group).tree? ((ClauseTree.components group).map (·.text))
    let _ ← Tree.coordinationMembers view
    let resolved ← ClauseTree.nominalArgumentBindings? group
    let members ← resolved.members.mapM (fun member => (member.rebase path).object?)
    guard (!members.isEmpty &&
      (frame.qualifications.filter (·.attachment == path)).map (·.modifier) == members)
    return members
  let [members] := groups | none
  return (extent, members)

/-- Additional membership is independent evidence keyed by the actual
scope category and the candidate. An open list does not settle that
evidence, and an exhaustive list cannot be expanded by it. -/
structure EnumerationMembershipCase where
  candidate : ObjectId
  additional : ObjectId → ObjectId → FactStatus

def ClauseTree.enumerationStatus (tree : ClauseTree Component)
    (frame : SourceNominalFrame) (facts : EnumerationMembershipCase) : Except ConditionError FactStatus := do
  let some (extent, members) := tree.enumerationFor? frame | throw .invalidScope
  if members.any (·.value == facts.candidate) then return .established
  match extent.value with
  | .exhaustive => return .negated
  | .nonExhaustive => return facts.additional frame.head facts.candidate

instance : SourceQueryEvaluation.{u} SourceNominalFrame EnumerationMembershipCase
    (Except ConditionError FactStatus) where
  evaluate query facts := do
    let some frame := query.tree.nominalFrameFor? query.name | throw .invalidScope
    unless frame == query.value do throw .incompatibleEffects
    query.tree.enumerationStatus frame facts

/-- The qualified object shares the nominal resolver, retaining local
governing heads and the actual qualification edges. -/
def SourcePredicateFrame.qualifiedObject? (frame : SourcePredicateFrame) : Option SourceNominalFrame := do
  let argument ← frame.argumentAt? .obj
  let [nominal] := argument.nominalFrames | none
  return nominal

/-- When a case provider asks one predicate/complement proposition,
read its actual single marked complement. Lack of evidence is unknown. -/
def SourcePredicateFrame.singleComplement? (frame : SourcePredicateFrame) : Option ObjectId := do
  let [argument] := frame.arguments.filter (fun (arg : SourceArgumentBinding) =>
    ([.obj, .obl, .ccomp, .xcomp] : List UD.DepRel).contains arg.role) | none
  (frame.singleBindingAt? argument.role).bind (·.value)

/-- Keep the structural lookup executable across condition
specialization. The source frame is closed, but its caller's evidence is
not; reducing the inductive role matcher into raw recursors would destroy
the executable case adapter. -/
@[irreducible] def Observation.predicateStatus (frame : SourcePredicateFrame)
    (observe : ObjectId → ObjectId → FactStatus) : FactStatus :=
  (do
    let predicate ← frame.predicate
    let complement ← frame.singleComplement?
    return observe predicate complement).getD .undetermined

instance : Observation SourcePredicateFrame (ObjectId → ObjectId → FactStatus) where
  read := Observation.predicateStatus

def Observation.predicateFirst (frame : SourcePredicateFrame)
    (observe : (ObjectId × ObjectId) → FactStatus) : FactStatus :=
  Observation.read frame (fun predicate complement => observe (predicate, complement))

/-- A caller's complement-first evidence contract observes the same
resolved proposition; its argument order does not alter the source scope. -/
def Observation.complementFirst (frame : SourcePredicateFrame)
    (observe : (ObjectId × ObjectId) → FactStatus) : FactStatus :=
  Observation.read frame (fun predicate complement => observe (complement, predicate))

/-- Observe a predicate's actually qualified object under an independently
identified governing role. Never substitute an unrelated modifier's object. -/
def Observation.qualifiedPredicateObject (frame : SourcePredicateFrame) (expected : ObjectId)
    (classify : ObjectId → FactStatus) (observe : ObjectId → ObjectId → FactStatus) : FactStatus :=
  match frame.predicate, frame.qualifiedObject? with
  | some predicate, some target =>
    if target.directQualifications.map (·.modifier.value) == [expected] then
      (classify predicate).and (observe predicate target.head)
    else .negated
  | _, _ => .undetermined

/-- A one-word lexical modifier may have a phrase-level attachment review.
Its actual lexical payload still belongs to the child occurrence. Do not
resolve a compound, a distinct grammatical role, or an explicitly named
but unbound phrase by guessing from its contents. -/
def ClauseTree.directModifierBinding? (node : ClauseTree Component)
    (source : GornAddress) : Option (SourceBinding (Option ObjectId)) :=
  match sourceBindingOf source node.value with
  | some binding => some binding
  | none =>
    match node.children with
    | [child] =>
      if node.value.cat.fields.isEmpty && child.children.isEmpty &&
          child.value.cat.linguistic == node.value.cat.linguistic &&
          child.value.cat.dependency.isNone then
        sourceBindingOf (source * ⟨[0]⟩) child.value
      else none
    | _ => none

/-- Explicit bindings never lose their own source to a lexical child. -/
theorem ClauseTree.directModifierBinding_explicit (node : ClauseTree Component)
    (source : GornAddress) (binding : SourceBinding (Option ObjectId))
    (actual : sourceBindingOf source node.value = some binding) :
    node.directModifierBinding? source = some binding := by
  simp [ClauseTree.directModifierBinding?, actual]

/-- A compound without a local binding cannot manufacture a unique source
by taking whichever embedded word happens to carry a payload. -/
theorem ClauseTree.directModifierBinding_compound (node : ClauseTree Component)
    (source : GornAddress) (first second : ClauseTree Component) (rest : List (ClauseTree Component))
    (actual : sourceBindingOf source node.value = none)
    (children : node.children = first :: second :: rest) :
    node.directModifierBinding? source = none := by
  simp [ClauseTree.directModifierBinding?, actual, children]

private def ClauseTree.argumentBinding? (node : ClauseTree Component)
    (role : UD.DepRel) (source : GornAddress) : Option SourceArgumentBinding := do
  if [.csubj, .ccomp, .xcomp].contains role then
    -- An open complement may realize a verbal phrase; an actual
    -- complement is kept as a whole, including any inner subject.
    guard (node.value.cat.linguistic == some .S ||
      (role == .xcomp && node.value.cat.linguistic == some (.lex .VERB)))
    if role == .xcomp && node.children.isEmpty && node.value.cat.linguistic == some (.lex .VERB) then
      return ⟨role, source, .dependent (sourceBindingOf source node.value), [], none⟩
    return ⟨role, source, .clause (sourceBindingOf source node.value), [], none⟩
  let adpositional := [.obl, .advmod].contains role &&
    node.value.cat.linguistic == some (.lex .ADP)
  let adposition : Option (GornAddress × Option (SourceBinding (Option ObjectId))) :=
    if adpositional then do
      let [(head, index)] := node.children.zipIdx.filter (fun (child, _) =>
        child.value.cat.dependency.isNone && child.value.cat.linguistic == some (.lex .ADP)) | none
      let path := source * (⟨[index]⟩ : GornAddress)
      return (path, sourceBindingOf path head.value)
    else none
  let nominal : Option (GornAddress × ClauseTree Component) :=
    if adpositional then do
      -- The outer dependency belongs to the prepositional phrase. Its
      -- nominal referent must be the marked oblique, not just any noun.
      let [(argument, index)] := node.children.zipIdx.filter fun (child, _) =>
        child.value.cat.dependency == some .obl &&
          child.value.cat.isNominalConstituent | none
      if adposition.isSome then some (source * ⟨[index]⟩, argument) else none
    else if [.nsubj, .obj, .iobj, .obl].contains role then some (source, node)
    else none
  -- An adverbial clause or a non-nominal modifier can still be represented
  -- as a dependent; it does not invent a nominal reference.
  if !([.nsubj, .obj, .iobj, .obl].contains role) && nominal.isNone then
    return ⟨role, source, .dependent (ClauseTree.directModifierBinding? node source), [], adposition⟩
  let some (origin, nominal) := nominal | none
  let resolved ← ClauseTree.nominalArgumentBindings? nominal
  guard (!resolved.members.isEmpty)
  return ⟨role, source, .nominal (resolved.members.map (·.rebase origin)),
    resolved.geometry.map (·.rebase origin), adposition⟩

private def predicateArgumentRole (role : UD.DepRel) : Bool :=
  decide role.IsCore || [.obl, .advmod, .amod, .nmod, .acl, .advcl, .aux].contains role

/-- One head projection chain, with every traversed layer kept so its
actual marked dependents are not dropped. Only a unique unmarked
verbal child can carry the head onward; an independent semantic sibling,
an overt lexical head, or an attached embedded clause is not transparent. -/
private def ClauseTree.predicateProjectionLayers (origin : ClauseTree Component) :
    List (GornAddress × ClauseTree Component) :=
  let rec walk (fuel : Nat) (current : ClauseTree Component) : List (GornAddress × ClauseTree Component) :=
    match fuel with
    | 0 => [(⟨[]⟩, current)]
    | fuel + 1 =>
      let label := current.value
      let sentence := label.cat.linguistic == some .S
      let eligible := sentence || (label.cat.linguistic == some (.lex .VERB) && label.cat.payloads.isEmpty)
      let nested := current.children.zipIdx.filter (fun (child, _) =>
        child.value.cat.linguistic == some (.lex .VERB) && child.value.cat.dependency.isNone &&
        !child.children.isEmpty &&
        (match child.value with | .phrase _ .adjunction => false | _ => true))
      let chain := if eligible then
        match nested with
        | [(next, index)] =>
          if current.children.zipIdx.all (fun (sibling, i) =>
            i == index || (sibling.value.cat.dependency.any predicateArgumentRole) ||
              (sibling.children.isEmpty && sibling.value.cat.payloads.isEmpty && sibling.value.cat.fields.isEmpty &&
                ([some (.lex .PART), some (.lex .PUNCT)].contains sibling.value.cat.linguistic ||
                  -- The connective belongs to this actual conjunct; it is
                  -- not an independent predicate or a lexical qualification.
                  (label.cat.dependency == some .conj &&
                    sibling.value.cat.linguistic == some (.lex .CCONJ) &&
                    sibling.value.cat.dependency == some .cc) ||
                  -- An explicitly marked grammatical support verb carries
                  -- the independently interpreted content projection, not
                  -- another action. A bound lexical verb is never transparent.
                  (sibling.value.cat.linguistic == some (.lex .VERB) &&
                    sibling.value.cat.dependency == some .compound))))
          then (walk fuel next).map (fun (localPath, layer) => (⟨[index]⟩ * localPath, layer))
          else []
        | _ => []
        else []
      (⟨[]⟩, current) :: chain
  -- Visit the unique selected projection chain, not all unrelated
  -- content subtrees. The input tree's height bounds every descent.
  walk (origin.height + 1) origin

/-- The same checked predicate-head and conjunct edges govern subject
inheritance within a main or explicitly controlled predicate projection. -/
private def ClauseTree.predicateProjectionPath (tree : ClauseTree Component)
    (fromPath path : GornAddress) : Bool :=
  path.depth ≥ fromPath.depth && path.take fromPath.depth == fromPath &&
    (List.range (path.depth - fromPath.depth)).all fun offset => Id.run do
      let depth := fromPath.depth + offset
      let parentPath := path.take depth
      let childPath := path.take (depth + 1)
      let some index := childPath.toList.getLast? | return false
      let some (parent : ClauseTree Component) := tree.subtreeAt parentPath | return false
      let projected := (ClauseTree.predicateProjectionLayers parent).any
        (fun (localPath, _) => localPath.toList == [index])
      if projected then return true
      unless parent.value.cat.linguistic == some (.lex .VERB) do return false
      let some view := (ClauseTree.layout parent).tree? ((ClauseTree.components parent).map (·.text)) | return false
      let some layout := Tree.coordinationLayout? view | return false
      return layout.members.contains index && layout.shared.all (fun (_, mode) => mode == .distributive)

/-- An author may settle genuine implicit-subject control at the actual
nonfinite clause boundary. The ordinary projection path remains independent:
a detached, finite, nominal or overt-subject construction cannot use this mark. -/
private def ClauseTree.controlledProjection? (tree : ClauseTree Component)
    (clause path : GornAddress) : Option GornAddress := do
  let candidates := (List.range (path.depth - clause.depth)).filterMap fun offset => do
    let root := path.take (clause.depth + offset + 1)
    match tree.subtreeAt root with
    | some node =>
      if node.value.cat.note.any PhraseReview.controlledSubject then some (root, node) else none
    | none => none
  let [(root, node)] := candidates | none
  guard (node.value.cat.linguistic == some (.lex .VERB) &&
    ([some .xcomp, some .advcl] : List (Option UD.DepRel)).contains node.value.cat.dependency &&
    !(node.children.any (fun child => [some .nsubj, some .csubj].contains child.value.cat.dependency)))
  -- Each intervening nonfinite verbal/adpositional projection belongs
  -- to this enclosing clause. A nominal or finite host is not a controller.
  guard ((List.range (root.depth - clause.depth - 1)).all fun offset => Id.run do
    let some host := tree.subtreeAt (root.take (clause.depth + offset + 1)) | return false
    return [some (.lex .VERB), some (.lex .ADP)].contains host.value.cat.linguistic &&
      !([some .ccomp, some .csubj, some .acl, some .obj, some .iobj, some .nmod].contains host.value.cat.dependency) &&
      !(host.children.any (fun child => [some .nsubj, some .csubj].contains child.value.cat.dependency)))
  guard (tree.predicateProjectionPath root path)
  return root

/-- A clause's overt subject belongs to its predicate projection. A nested
member can inherit it only along actual head-projection steps, validated
native conjunct edges, or an explicitly interpreted nonfinite controller. -/
private def ClauseTree.governingSubjectClause? (tree : ClauseTree Component)
    (path : GornAddress) (origin : ClauseTree Component) : Option GornAddress := do
  let clause ← tree.enclosingClauseAt? path
  if path == clause then return ← tree.coordinatedClauseSubject? path
  guard (path.depth > clause.depth)
  if path.depth == clause.depth + 1 && origin.value.cat.dependency.isNone then return clause
  guard (tree.predicateProjectionPath clause path || (tree.controlledProjection? clause path).isSome)
  return clause

/-- Resolve named dependent roles at an actual predicate occurrence.
A modal head can bind a typed legal effect instead of an ObjectId.
An overt subject in its own clause is independent of the subjects of
embedded clauses; an oblique argument retains its role and source. -/
private def ClauseTree.predicateFrameWithHeadAt? (tree : ClauseTree Component) (path : GornAddress)
    (chosenHead : Option GornAddress) : Option SourcePredicateFrame := do
  let some origin := tree.subtreeAt path | none
  let sentence := origin.value.cat.linguistic == some .S
  guard (sentence || [some (.lex .VERB), some (.lex .ADJ), some (.lex .ADP)].contains origin.value.cat.linguistic)
  let copulas := origin.children.filter (·.value.cat.dependency == some .cop)
  guard (copulas.length ≤ 1 && copulas.all (fun child =>
    [some (.lex .AUX), some (.lex .VERB)].contains child.value.cat.linguistic))
  let copular := sentence && !copulas.isEmpty
  let layers := if copular then [(path, origin)] else
    ((ClauseTree.predicateProjectionLayers origin).map fun (localPath, layer) => (path * localPath, layer))
  let some (nodePath, node) := layers.getLast? | none
  let eligible : ClauseTree Component → Bool := fun child =>
    child.value.cat.dependency.isNone &&
      (if copular then
        (child.value.cat.isNominalConstituent || child.value.cat.linguistic == some (.lex .ADJ))
       else if node.value.cat.linguistic == some (.lex .ADP) then
         child.value.cat.linguistic == some (.lex .ADP)
       else [some (.lex .VERB), some (.lex .ADJ)].contains child.value.cat.linguistic) &&
      (!child.value.cat.fields.isEmpty || !child.value.cat.payloads.isEmpty)
  let nominalHead : Option SourceNominalMember ← if copular then do
    let projections := node.children.zipIdx.filter fun (child, _) =>
      child.value.cat.dependency.isNone &&
        (child.value.cat.isNominalConstituent || child.value.cat.linguistic == some (.lex .ADJ))
    let [(part, index)] := projections | none
    if part.value.cat.isNominalConstituent then
      let resolved ← ClauseTree.nominalArgumentBindings? part
      let [member] := resolved.geometry | none
      guard member.headBinding.isSome
      pure (some (member.rebase (nodePath * (⟨[index]⟩ : GornAddress))))
    else pure none
  else pure none
  let heads := node.children.filter eligible
  let directLexical := heads.filter (·.children.isEmpty)
  let selected : Option (GornAddress × Option (SourceBinding (Option ObjectId))) ← match chosenHead with
    | none => do
      -- A single-frame query cannot silently select the first member of
      -- a coordinated lexical head. Plural queries use the verified paths.
      guard (!(node.children.any (fun child => child.value.cat.dependency == some .conj &&
        [some (.lex .VERB), some (.lex .ADJ)].contains child.value.cat.linguistic)))
      pure none
    | some head => do
      guard (!copular && head.depth == nodePath.depth + 1 && head.take nodePath.depth == nodePath)
      let some index := head.toList.getLast? | none
      let view ← (ClauseTree.layout node).tree? ((ClauseTree.components node).map (·.text))
      let layout ← Tree.coordinationLayout? view
      guard (layout.members.contains index &&
        layout.shared.all (fun (_, mode) => mode == .distributive))
      let some child := node.children[index]? | none
      guard (child.children.isEmpty &&
        [some (.lex .VERB), some (.lex .ADJ)].contains child.value.cat.linguistic)
      let binding := sourceBindingOf head child.value
      guard (binding.isSome || (child.value.cat.fields.isEmpty && child.value.cat.payloads.isEmpty))
      pure (some (head, binding))
  let candidate : Option (SourceBinding (Option ObjectId)) :=
    if let some (_, binding) := selected then binding
    else if let some member := nominalHead then member.headBinding
    else if !copular && node.value.cat.linguistic == some (.lex .VERB) &&
        directLexical.isEmpty then do
      -- An explicit model on the whole predicate is authoritative
      -- when there is no bound lexical head. A named subordinate
      -- coordination is not itself the governing predicate.
      let own := (sourceBindingOf nodePath node.value).filter
        (fun b => b.value.isSome || b.referent.isSome)
      if let some bound := own then return bound
      else
        let head ← ClauseTree.uniqueSourceHead? node eligible
        return head.rebase nodePath
    else do
      let head ← ClauseTree.uniqueSourceHead? node eligible
      return head.rebase nodePath
  -- A grammatical carrier has an actual source location but need not
  -- manufacture a semantic declaration or ObjectId. Never choose it as
  -- a fallback for multiple or invalid bound heads.
  let headSource : GornAddress ← match selected, candidate with
    | some (head, _), _ => some head
    | none, some binding => some binding.source
    | none, none => do
      guard (!copular && heads.isEmpty)
      let some (index, _) := ClauseTree.uniqueSourceChild? node (fun child =>
        child.children.isEmpty && child.value.cat.dependency.isNone &&
        [some (.lex .VERB), some (.lex .ADJ)].contains child.value.cat.linguistic &&
        child.value.cat.fields.isEmpty && child.value.cat.payloads.isEmpty) | none
      pure (nodePath * (⟨[index]⟩ : GornAddress))
  let mut arguments : List SourceArgumentBinding := []
  if let some clause := tree.governingSubjectClause? path origin then
    let some surrounding := tree.subtreeAt clause | none
    for (child, index) in surrounding.children.zipIdx do
      if let some role := child.value.cat.dependency then
        if [.nsubj, .csubj].contains role then
          let argument ← ClauseTree.argumentBinding? child role (clause * ⟨[index]⟩)
          guard (!(arguments.any (·.role == role)))
          arguments := arguments ++ [argument]
  for (layerPath, layer) in layers do
    for (child, index) in layer.children.zipIdx do
      if let some role := child.value.cat.dependency then
        if predicateArgumentRole role || (copular && role == .cop) then
          let argument ← ClauseTree.argumentBinding? child role (layerPath * ⟨[index]⟩)
          if decide role.IsCore then guard (!(arguments.any (·.role == role)))
          arguments := arguments ++ [argument]
  return ⟨path, headSource, candidate, arguments, nominalHead⟩

/-- Resolve a unique grammatical predicate without guessing a coordinated
member from token order. The plural source resolver uses the same function. -/
def ClauseTree.predicateFrameAt? (tree : ClauseTree Component) (path : GornAddress) :
    Option SourcePredicateFrame :=
  tree.predicateFrameWithHeadAt? path none

/-- A marked dependent of a nominal head's own projection. The head may
carry an independent typed meaning instead of an object identity. Do not
borrow a content clause from a different nominal or change legal effect. -/
private def ClauseTree.nominalMemberDependentsFrom? (actual : ClauseTree Component)
    (argument : SourceArgumentBinding) (member : SourceBinding (Option ObjectId))
    (role : UD.DepRel) : Option (List GornAddress) := do
  guard (actual.value.cat.dependency == some argument.role && argument.bindings.contains member)
  let [geometry] := argument.nominalStructure.filter (·.headBinding == some member) | none
  guard (geometry.headSource == member.source)
  return geometry.dependentAddresses role

/-- Public queries may receive an arbitrary candidate binding. Resolve
and check it against the actual argument once; internal frame construction
already owns the freshly derived binding and need not repeat this walk. -/
def ClauseTree.nominalMemberDependents? (tree : ClauseTree Component)
    (argument : SourceArgumentBinding) (member : SourceBinding (Option ObjectId))
    (role : UD.DepRel) : Option (List GornAddress) := do
  let some actual := tree.subtreeAt argument.source | none
  let resolved ← ClauseTree.argumentBinding? actual argument.role argument.source
  guard (resolved == argument)
  ClauseTree.nominalMemberDependentsFrom? actual resolved member role

def ClauseTree.predicateFrameFor? (tree : ClauseTree Component) (key : Lean.Name) :
    Option SourcePredicateFrame := do
  let some (path, _) := tree.fieldOccurrence? key | none
  tree.predicateFrameAt? path

def ClauseTree.predicateFrame (tree : ClauseTree Component) (key : Lean.Name)
    (valid : (tree.predicateFrameFor? key).isSome = true) : SourcePredicateFrame :=
  (tree.predicateFrameFor? key).get valid

/-- A condition can be an actual qualified nominal, an actual
predication, or an independently bound atomic object. The case provider
sees the selected structure and cannot replace its arguments. -/
inductive SourceConditionContent where
  | atomic
  | nominal (frame : SourceNominalFrame)
  | predicate (frame : SourcePredicateFrame)
  deriving BEq

structure SourceConditionBinding where
  binding : SourceBinding ObjectId
  role : UD.DepRel
  content : SourceConditionContent
  governed : Option (SourceBinding ObjectId) := none
  deriving BEq

private def ClauseTree.conditionNominalProjection? (tree : ClauseTree Component)
    (binding : SourceBinding ObjectId) (address : GornAddress) : Option SourceNominalFrame :=
  ((List.range (binding.source.depth + 1)).map binding.source.take |>.filter
    (fun parent => parent.depth ≥ address.depth)).findSome? fun parent => do
      let some part := tree.subtreeAt parent | none
      let resolved ← ClauseTree.nominalArgumentBindings? part
      let [frame] := (resolved.frames.map (·.rebase parent)).filter (·.headBinding == binding) | none
      return frame

/-- The actual nominal attachment, not the enclosing norm or an
unrelated ancestor, gives an explicitly selected modifier its owner.
A local nominal can appear in several ancestor projections; all such
views identify the same source occurrence. -/
private def ClauseTree.nominalConditionSources (tree : ClauseTree Component)
    (binding : SourceBinding ObjectId) : List SourceConditionBinding := Id.run do
  let ancestors := (List.range binding.source.depth).reverse.map binding.source.take
  let candidates : List SourceNominalAttachment := ancestors.flatMap fun parent =>
    if let some part := tree.subtreeAt parent then
      if part.value.cat.isNominalConstituent then
        ((ClauseTree.nominalFrames part |>.getD []).map (·.rebase parent)).flatMap (·.ordinaryAttachments)
      else []
    else []
  let results := candidates.eraseDups.filterMap fun edge => do
    match edge.facet with
    | .bound modifier =>
      guard (modifier == binding.optionalObject)
      let content := match tree.conditionNominalProjection? binding edge.attachment with
        | some nominal => .nominal nominal
        | none => .atomic
      return (⟨binding, edge.role, content, some edge.governed⟩ : SourceConditionBinding)
    | .predication _ =>
      guard (binding.source.take edge.attachment.depth == edge.attachment)
      let frame ← tree.predicateFrameAt? edge.attachment
      if frame.headSource == binding.source && frame.headBinding == some binding.optionalObject then
        return ⟨binding, edge.role, .predicate frame, some edge.governed⟩
      -- A condition may designate an actual member of the predicate's
      -- argument rather than the lexical predicate itself. Preserve the
      -- argument role, complete predication and nominal owner together.
      let [argument] := frame.arguments.filter (fun arg =>
        arg.bindings.contains binding.optionalObject) | none
      return ⟨binding, argument.role, .predicate frame, some edge.governed⟩
  return results.eraseDups

def ClauseTree.conditionSource? (tree : ClauseTree Component) (key : Lean.Name) :
    Option SourceConditionBinding := do
  let (path, object) ← tree.conditionObjectAt? key
  let some node := tree.subtreeAt path | none
  let binding ← (sourceBindingOf path node.value).bind SourceBinding.object?
  guard (binding.value == object)
  -- Only an actual native nominal-modifier edge can establish its owner.
  -- Conditions on an argument of the modifier remain independent.
  let hasModifier := ((List.range (path.depth + 1)).map path.take).any fun parent =>
    (tree.subtreeAt parent).any (fun part => part.value.cat.dependency.any
      (fun role => [UD.DepRel.nmod, .compound, .amod, .acl].contains role))
  if hasModifier then
    match tree.nominalConditionSources binding with
    | [qualified] => return qualified
    | [] => pure ()
    | _ => none
  let (role, address) ← tree.conditionAttachment? key [.nsubj, .csubj, .obj, .iobj, .advmod, .advcl]
  tree.checkConditionArgument? key role address
  let ancestors := (List.range (path.depth + 1)).map path.take |>.filter
    (fun parent => parent.depth ≥ address.depth)
  if let some frame := tree.conditionNominalProjection? binding address then
    return ⟨binding, role, .nominal frame, none⟩
  let predicate := ancestors.findSome? fun parent => do
    let frame ← tree.predicateFrameAt? parent
    guard (frame.headSource == path && frame.headBinding == some binding.optionalObject)
    return frame
  if let some frame := predicate then return ⟨binding, role, .predicate frame, none⟩
  return ⟨binding, role, .atomic, none⟩

/-- Case providers receive actual condition bindings and frames; the
same condition evaluator retains its observations and pending facts. -/
structure SourceConditionEvidence where
  observe : SourceConditionBinding → FactStatus

instance : ConditionEvidence.{u} SourceConditionEvidence (ObjectId → FactStatus) where
  reader source _ key := do
    let bound ← source.conditionSource? key
    return fun facts => facts.observe bound
  input source _ observations := source.objectObservationInput observations


/-- The normative effect of an explicitly modeled source predicate.
The type/role checks on the realized tree reject missing or multiple
modality sources rather than defaulting to a legal effect. -/
def ClauseTree.predicateModalityFor? (tree : ClauseTree Component) (key : Lean.Name) :
    Option CnLaw.NKind :=
  (tree.predicateFrameFor? key).bind SourcePredicateFrame.modality?

def ClauseTree.predicateModality (tree : ClauseTree Component) (key : Lean.Name)
    (valid : (tree.predicateModalityFor? key).isSome = true) : CnLaw.NKind :=
  (tree.predicateModalityFor? key).get valid

/-- The coordinated source predicate reader is independent of declaration
names. Both named phrases and structural item locations use the same
native coordination and per-member frame resolution. -/
private def ClauseTree.predicateExtentFrames? (tree : ClauseTree Component)
    (path : GornAddress) (coordinated : Bool) : Option (List SourcePredicateFrame) :=
  let rec readAt (fuel : Nat) (extent : GornAddress) (requiresGroup : Bool) :
      Option (List SourcePredicateFrame) := do
    match fuel with
    | 0 => none
    | fuel + 1 =>
      let some (part : ClauseTree Component) := tree.subtreeAt extent | none
      let some (localPath, node) := (ClauseTree.predicateProjectionLayers part).getLast? | none
      let group := extent * localPath
      -- An explicit clause link supplies two actual clause occurrences.
      -- Contrast is not itself a positive conjunct or a condition.
      if let some (.contrast, some support, some focus) := node.value.cat.link then
        guard (support != focus)
        let some supporting := node.children[support]? | none
        let some focal := node.children[focus]? | none
        guard ([some .S, some (.lex .VERB)].contains supporting.value.cat.linguistic &&
          [some .S, some (.lex .VERB)].contains focal.value.cat.linguistic)
        guard (node.children.zipIdx.all fun (child, index) =>
          index == support || index == focus ||
            (child.children.isEmpty && child.value.cat.payloads.isEmpty && child.value.cat.fields.isEmpty &&
              [some (.lex .CCONJ), some (.lex .PUNCT)].contains child.value.cat.linguistic))
        let left ← readAt fuel (group * ⟨[support]⟩) false
        let right ← readAt fuel (group * ⟨[focus]⟩) false
        return if support < focus then left ++ right else right ++ left
      let view ← (ClauseTree.layout node).tree? ((ClauseTree.components node).map (·.text))
      match Tree.coordinationLayout? view with
      | none =>
        guard (!requiresGroup)
        guard (!(node.children.any (fun child => child.value.cat.dependency == some .conj &&
          [some (.lex .VERB), some (.lex .ADJ)].contains child.value.cat.linguistic)))
        (tree.predicateFrameAt? extent).map (fun frame => [frame])
      | some layout =>
        guard (layout.shared.all fun (_, mode) => mode == .distributive)
        let some members := layout.members.mapM (fun index =>
          (node.children[index]?).map (index, ·)) | none
        if members.all (fun (_, child) => child.children.isEmpty) then
          -- A shared local argument is already read at the lexical group.
          layout.members.mapM fun index =>
            tree.predicateFrameWithHeadAt? extent (some (group * ⟨[index]⟩))
        else do
          guard (members.all (fun (_, child) => !child.children.isEmpty))
          let frames ← layout.members.mapM fun index =>
            readAt fuel (group * ⟨[index]⟩) false
          -- The validated distributive layout supplies one actual shared
          -- argument, never an independent copy of its source or meaning.
          let shared ← layout.shared.filterMapM fun (index, _) => do
            let some child := node.children[index]? | none
            if let some role := child.value.cat.dependency then
              if predicateArgumentRole role then
                return some (← ClauseTree.argumentBinding? child role (group * ⟨[index]⟩))
            pure none
          frames.flatten.mapM fun frame => do
            let args := (frame.arguments ++ shared).eraseDups
            guard (((args.filter fun arg => decide arg.role.IsCore).map (·.role)).eraseDups.length ==
              (args.filter fun arg => decide arg.role.IsCore).length)
            return { frame with arguments := args }
  readAt (tree.height + 1) path coordinated

def ClauseTree.predicateFramesAt? (tree : ClauseTree Component) (path : GornAddress) :
    Option (List SourcePredicateFrame) :=
  tree.predicateExtentFrames? path true

/-- Each actual nominal modality owns its own grammatical content.
The governing frame already identifies its holder and source assertion.
No author needs to enumerate roles or reconstruct a tuple of effects. -/
structure SourceNormativePosition where
  modality : SourceBinding CnLaw.NKind
  contents : List SourcePredicateFrame
  deriving BEq

/-- An actual predicative nominal qualifier is attached to its own
argument member, not automatically a normative action or a rule trigger. -/
structure SourceNominalPredication where
  target : SourceBinding (Option ObjectId)
  role : UD.DepRel
  predicate : SourcePredicateFrame
  deriving BEq

structure SourceNormativeFrame where
  governing : SourcePredicateFrame
  positions : List SourceNormativePosition
  qualifyingPredications : List SourceNominalPredication
  deriving BEq

/-- Read marked predicative qualifications of actual core nominal
arguments through the same local/shared attachment resolver used by
nominal normative positions. Never borrow another member's predicate. -/
private def ClauseTree.qualifyingPredications? (tree : ClauseTree Component)
    (frame : SourcePredicateFrame) (alreadyContent : List GornAddress) :
    Option (List SourceNominalPredication) := do
  let mut qualifications : List SourceNominalPredication := []
  for arg in frame.arguments do
    -- Concrete objects, categories and independently typed meanings all
    -- retain the same actual governed occurrence and attachment geometry.
    for member in arg.nominalStructure do
      for attachment in member.attachments do
        if let some (.predication _) := attachment.facet then
          unless attachment.appositionScope.isSome || alreadyContent.contains attachment.attachment do
            let governed ← attachment.governed
            let actual ← tree.predicateExtentFrames? attachment.attachment false
            qualifications := qualifications ++ (actual.filter fun predicate =>
              !alreadyContent.contains predicate.source).map fun predicate =>
                ⟨governed, attachment.role, predicate⟩
  return qualifications

private def ClauseTree.normativeQualifications? (tree : ClauseTree Component)
    (frame : SourcePredicateFrame) (positions : List SourceNormativePosition) :
    Option (List SourceNominalPredication) := do
  let contents := positions.flatMap (·.contents)
  let frames := (frame :: contents).eraseDups
  let qualifications ← frames.mapM (fun predicate =>
    tree.qualifyingPredications? predicate (contents.map (·.source)))
  return qualifications.flatten.eraseDups

/-- Only an independent typed ascription on the governing head can turn
mentioned nominal modalities into an asserted normative position. Read
all actual nominal members and their actual content, never a sibling's
content or a convenient inner predicate. -/
private def ClauseTree.ascribedPositions? (tree : ClauseTree Component) (frame : SourcePredicateFrame) :
    Option (List SourceNormativePosition) := do
  let head ← frame.headBinding
  guard (head.meaning == some (.ascription .ascribes))
  let directModalities := frame.meaningBindingsAt .aux (fun value => match value with
    | .modality kind => some kind
    | _ => none)
  guard directModalities.isEmpty
  let [holder] := frame.arguments.filter (fun argument => [.nsubj, .csubj].contains argument.role) | none
  guard (!holder.bindings.isEmpty)
  let argument ← frame.argumentAt? .obj
  let .nominal members := argument.value | none
  guard (!members.isEmpty)
  let some argumentNode := tree.subtreeAt argument.source | none
  let positions ← members.mapM fun member => do
    let modality ← member.projectMeaning? (fun value => match value with
      | .modality kind => some kind
      | _ => none)
    let paths ← ClauseTree.nominalMemberDependentsFrom? argumentNode argument member .acl
    guard (!paths.isEmpty)
    let contents ← paths.mapM (fun path => tree.predicateExtentFrames? path false)
    let contents := contents.flatten
    return (⟨modality, contents⟩ : SourceNormativePosition)
  return positions

def ClauseTree.normativeAscriptionFor? (tree : ClauseTree Component) (key : Lean.Name) :
    Option SourceNormativeFrame := do
  let frame ← tree.predicateFrameFor? key
  let positions ← tree.ascribedPositions? frame
  let qualifiers ← tree.normativeQualifications? frame positions
  return ⟨frame, positions, qualifiers⟩

/-- Every realized normative position retains its actual governing
predicate and content. A directly interpreted modality is not just a
bare NKind that loses the content's source identity. Ascribed nominal
modalities and directly marked predications share this frame. -/
def ClauseTree.normativeFrameFor? (tree : ClauseTree Component) (key : Lean.Name) :
    Option SourceNormativeFrame := do
  let frame ← tree.predicateFrameFor? key
  if frame.headBinding.any (fun head => head.meaning == some (.ascription .ascribes)) then
    let positions ← tree.ascribedPositions? frame
    let qualifiers ← tree.normativeQualifications? frame positions
    return ⟨frame, positions, qualifiers⟩
  let modality ← frame.modalityBinding?
  let contents ← (frame.arguments.filter (fun argument => [.xcomp, .ccomp].contains argument.role)).mapM
    (fun argument => tree.predicateExtentFrames? argument.source false)
  let contents := if contents.isEmpty then [frame] else contents.flatten
  let positions : List SourceNormativePosition := [⟨modality, contents⟩]
  let qualifiers ← tree.normativeQualifications? frame positions
  return ⟨frame, positions, qualifiers⟩

def ClauseTree.normativeFrame (tree : ClauseTree Component) (key : Lean.Name)
    (valid : (tree.normativeFrameFor? key).isSome = true) : SourceNormativeFrame :=
  (tree.normativeFrameFor? key).get valid

/-- A caller supplies factual qualification and occurrence observations;
actual modality, holder, and content paths come only from the source.
Applicability and actual exercise/fulfillment are reported separately. -/
structure NormativeAscriptionCase where
  scope : FactStatus
  subject : QualifiedNominalEvidence
  observe : SourceBinding CnLaw.NKind → SourcePredicateFrame → FactStatus

def SourceQuery.validatedNormativeFrame
    [ConditionEvidence.{u} Facts Input]
    (query : SourceQuery Component (RulePair.Rule (FactStatus × Input) SourceNormativeFrame FactStatus))
    (scope : FactStatus) (facts : Facts) :
    Except ConditionError (FactStatus × SourceNormativeFrame) := do
  let some frame := query.tree.normativeFrameFor? query.name | throw .invalidScope
  unless frame == query.value.effect do throw .incompatibleEffects
  let conclusion ← query.tree.queryRule query.model query.field scope facts (agreement := none)
  return (conclusion.status, frame)

instance [ConditionEvidence.{u} QualifiedNominalEvidence Input] : SourceQueryEvaluation.{u}
    (RulePair.Rule (FactStatus × Input) SourceNormativeFrame FactStatus)
    NormativeAscriptionCase (Except ConditionError (FactStatus × List (CnLaw.NKind × List FactStatus))) where
  evaluate query facts := do
    let (status, frame) ← query.validatedNormativeFrame facts.scope facts.subject
    return (status, frame.positions.map (fun position =>
      (position.modality.value, position.contents.map (facts.observe position.modality))))

/-- Select actual members either by their native dependency or the
independent thematic role interpreted on the real adpositional head.
The latter distinguishes e.g. a source provider from a circumstance
with the same grammatical adverbial dependency. -/
inductive NormativeMemberSelector where
  | dependency (role : UD.DepRel)
  | thematic (role : ArgumentStructure.ThetaRole)
  deriving BEq

def SourcePredicateFrame.membersFor? (frame : SourcePredicateFrame) (selector : NormativeMemberSelector) :
    Option (List (SourceBinding (Option ObjectId))) := do
  match selector with
  | .dependency role => frame.memberBindingsAt? role
  | .thematic role =>
    let [argument] := frame.arguments.filter (fun argument => argument.adposition.any (fun (_, head) =>
      head.any (fun binding => binding.meaning == some (.participantRole role)))) | none
    let .nominal members := argument.value | none
    return members

/-- A member case observes the actual nominal members in a requested
role of each normative content occurrence, not an author-owned operand
list. The common rule applicability remains distinct from performance. -/
structure NormativeMemberCase (Facts : Type) where
  scope : FactStatus
  facts : Facts
  selector : NormativeMemberSelector
  observe : SourceBinding CnLaw.NKind → SourcePredicateFrame → SourceBinding (Option ObjectId) → FactStatus

structure NormativeMemberReport where
  member : SourceBinding (Option ObjectId)
  status : FactStatus
  deriving BEq

/-- Every member observation uses the same validated selector and does
not synthesize an operand from its value or spelling. -/
def SourcePredicateFrame.observeMembers? (frame : SourcePredicateFrame)
    (selector : NormativeMemberSelector)
    (observe : SourceBinding (Option ObjectId) → Value) : Option (List Value) :=
  (frame.membersFor? selector).map (List.map observe)

def SourcePredicateFrame.memberReports? (frame : SourcePredicateFrame)
    (selector : NormativeMemberSelector)
    (observe : SourceBinding (Option ObjectId) → FactStatus) : Option (List NormativeMemberReport) :=
  frame.observeMembers? selector fun member => ⟨member, observe member⟩

instance [ConditionEvidence.{u} Facts Input] : SourceQueryEvaluation.{u}
    (RulePair.Rule (FactStatus × Input) SourceNormativeFrame FactStatus) (NormativeMemberCase Facts)
    (Except ConditionError (FactStatus × List (CnLaw.NKind × List (List NormativeMemberReport)))) where
  evaluate query facts := do
    let (status, frame) ← query.validatedNormativeFrame facts.scope facts.facts
    let reports ← frame.positions.mapM fun position => do
      let contents ← position.contents.mapM fun content => do
        let some reports := content.memberReports? facts.selector (facts.observe position.modality content) | throw .invalidScope
        return reports
      return (position.modality.value, contents)
    return (status, reports)

/-- A condition bound to a concrete nominal retains the exact local head
and its actual qualifications. A predicative qualifier is a genuine
predicate, never an absent modifier. The object-facet provider can read
an intransitive qualifying predicate and its bound local modifiers; if
there are core arguments or unresolved operands, that provider cannot
stand in for the richer source-predicate interpretation. -/
def ClauseTree.qualifiedNominalAt (tree : ClauseTree Component) (key : Lean.Name) :
    Option (ObjectId × List ObjectId) := do
  let (path, object) ← tree.conditionObjectAt? key
  let some head := tree.subtreeAt path | none
  guard (head.value.cat.isNominalConstituent)
  guard (head.value.cat.dependency.isNone)
  let index ← path.toList.getLast?
  let parentPath : GornAddress := ⟨path.toList.dropLast⟩
  let some parent := tree.subtreeAt parentPath | none
  let [localFrame] ← ClauseTree.nominalFrames parent | none
  guard (localFrame.headBinding.source == ⟨[index]⟩ && localFrame.head == object)
  let frame := localFrame.rebase parentPath
  let predicates ← frame.predications.mapM fun edge => do
    guard (edge.governed.source == frame.headBinding.source)
    let predicates ← tree.predicateExtentFrames? edge.attachment false
    let facets ← predicates.mapM fun predicate => do
      let action ← predicate.predicate
      guard (predicate.arguments.all (fun arg => [.advmod, .amod, .nmod].contains arg.role))
      let facets ← predicate.arguments.mapM fun argument => do
        guard (!argument.bindings.isEmpty)
        argument.bindings.mapM (·.value)
      return action :: facets.flatten
    return facets.flatten
  return (object, frame.qualifiers ++ predicates.flatten)

/-- Use the common actual condition compiler for the qualified head and
its independently checked object facets, including supported predicative
facets; an unresolved predication cannot masquerade as unqualified. -/
instance : ConditionEvidence QualifiedNominalEvidence (ObjectId → FactStatus) where
  reader source _ key := do
    let (object, modifiers) ← source.qualifiedNominalAt key
    return fun facts =>
      if modifiers.isEmpty then facts.unqualified facts.participant object
      else FactStatus.all (modifiers.map (facts.qualified facts.participant object))
  input source _ observations := source.objectObservationInput observations

/-- Adapt the identical source evidence to an existing generated rule's
positional input contract without rebuilding the syntax. -/
instance [ObservedConditionInput Input] : ConditionEvidence QualifiedNominalEvidence Input where
  reader := (inferInstance : ConditionEvidence QualifiedNominalEvidence (ObjectId → FactStatus)).reader
  input _ _ observations := ObservedConditionInput.fromObservations observations

/-- Resolve shared scope from the very same attachment graph, relative
to the selected realization. An enclosing modifier never becomes an
independent condition solely because the syntax permits attachment. -/
def ClauseTree.sharedPredicateScopesAt (tree : ClauseTree Component) (path : GornAddress) :
    List GornAddress := Id.run do
  let some view := tree.layout.tree? (tree.components.map (·.text)) | return []
  return view.sharedAdjunctAttachments.filterMap fun edge =>
    if edge.distribution == .distributive && edge.target == path.toList then
      some ⟨edge.source⟩ else none

def ClauseTree.predicateFramesFor? (tree : ClauseTree Component) (key : Lean.Name) :
    Option (List SourcePredicateFrame) := do
  let some (path, _) := tree.fieldOccurrence? key | none
  tree.predicateFramesAt? path

/-- Resolve the grammatical predicate occurrences of each actual numbered
item. Keep an unresolved item in its own position rather than borrowing a
predicate from the neighboring item or assuming an open grant. -/
def ClauseTree.numberedPredicateItemsAt? (tree : ClauseTree Component) (path : GornAddress) :
    Option (List (GornAddress × String × Option (List SourcePredicateFrame))) := do
  let some items := tree.numberedItemsAt? path | none
  return items.map fun (itemPath, label, _) =>
    (itemPath, label, tree.predicateExtentFrames? itemPath false)

def ClauseTree.predicateFrames (tree : ClauseTree Component) (key : Lean.Name)
    (valid : (tree.predicateFramesFor? key).isSome = true) : List SourcePredicateFrame :=
  (tree.predicateFramesFor? key).get valid

/-- A local root frame is the same source resolver at the empty path. -/
def ClauseTree.localPredicateFrame? (tree : ClauseTree Component) : Option SourcePredicateFrame :=
  tree.predicateFrameAt? ⟨[]⟩

/-- A semantic slot retains its actual source occurrence and typed identity;
neither spelling, declaration name nor the order of the roles is semantic. -/
structure SourceRelationBinding where
  binding : SourceBinding ObjectId
  slot : SourceRelationSlot
  deriving BEq

def SourceRelationBinding.source (role : SourceRelationBinding) : GornAddress :=
  role.binding.source

def SourceRelationBinding.declaration (role : SourceRelationBinding) : Lean.Name :=
  role.binding.declaration

def SourceRelationBinding.identity (role : SourceRelationBinding) : ObjectId :=
  role.binding.value

structure SourceRelationFrame where
  relation : SourceRelationBinding
  participants : List SourceRelationBinding
  attributes : List SourceRelationBinding
  deriving BEq

/-- Select one relation in the actual constituent. Multiple identity
markers are ambiguous, duplicate named roles or attributes are rejected,
and an untyped marked node cannot fabricate an object. -/
def ClauseTree.relationFrameAt? (tree : ClauseTree Component) (path : GornAddress) :
    Option SourceRelationFrame := do
  let some part := tree.subtreeAt path | none
  let mut bindings : List SourceRelationBinding := []
  for (relative, _, label) in sourceOccurrences part do
    if let some slot := label.cat.relationSlot then
      let some binding := (sourceBindingOf (path * relative) label).bind SourceBinding.object? | none
      guard (!(bindings.any (·.slot == slot)))
      bindings := bindings ++ [⟨binding, slot⟩]
  let [relation] := bindings.filter (·.slot == .identity) | none
  let participants := bindings.filter fun b => match b.slot with
    | .participant _ => true
    | _ => false
  guard !participants.isEmpty
  let attributes := bindings.filter fun b => match b.slot with
    | .attribute _ => true
    | _ => false
  return ⟨relation, participants, attributes⟩

/-- The source occurrence and interpretation produce the same temporal
relation representation as all other claims. No author repeats the
participants, attribute values or their source positions. -/
def SourceRelationFrame.interpretedDuring (frame : SourceRelationFrame)
    (reading : CnLaw.LegalModel.ConceptReading)
    (window : CnLaw.TemporalValidity.ProvisionWindow)
    (Instant : Type) (clock : CnLaw.TemporalValidity.EditionClock Instant) :
    CnLaw.Objects.TemporalObjectRelation Instant ObjectId (Option ObjectId)
      ObjectId ObjectId ObjectId CnLaw.LawSource.SourceText :=
  CnLaw.Objects.TemporalObjectRelation.interpretedDuring clock window reading
    frame.relation.identity
    (frame.participants.filterMap fun b => match b.slot with
      | .participant role => some (role, b.identity)
      | _ => none)
    (frame.attributes.filterMap fun b => match b.slot with
      | .attribute key => some (key, b.identity)
      | _ => none)

/-- A fixed source declaration can certify the whole relation frame once;
a dynamic or amended source must independently resolve its own frame. -/
def ClauseTree.temporalRelation (tree : ClauseTree Component)
    (reading : CnLaw.LegalModel.ConceptReading)
    (window : CnLaw.TemporalValidity.ProvisionWindow)
    (valid : tree.matchesReading reading = true ∧ (tree.relationFrameAt? ⟨[]⟩).isSome = true) :
    (Instant : Type) → CnLaw.TemporalValidity.EditionClock Instant →
      CnLaw.Objects.TemporalObjectRelation Instant ObjectId (Option ObjectId)
        ObjectId ObjectId ObjectId CnLaw.LawSource.SourceText :=
  (tree.relationFrameAt? ⟨[]⟩).get valid.2 |>.interpretedDuring reading window

/-- A condition-bound object, its actual governing predicate and the
local attributive predicates that qualify it. The caller receives the
named roles of each frame, not an author-assembled position tuple. -/
structure QualifiedPredicateFrame where
  governing : SourcePredicateFrame
  object : ObjectId
  qualifiers : List SourcePredicateFrame
  deriving BEq

def ClauseTree.qualifiedPredicateAt? (tree : ClauseTree Component) (path : GornAddress)
    (object : ObjectId) : Option QualifiedPredicateFrame := do
  guard (path.depth >= 2)
  let some target := tree.subtreeAt (path.take (path.depth - 1)) | none
  guard (target.value.cat.dependency == some .obj && ClauseTree.nominalObject? target == some object)
  let frame ← tree.predicateFrameAt? (path.take (path.depth - 2))
  guard (frame.predicate.isSome && frame.membersAt? .obj == some [object])
  let mut qualifiers := []
  for (child, index) in target.children.zipIdx do
    if child.value.cat.dependency == some .acl then
      let modifier ← tree.predicateFrameAt? ⟨(path.take (path.depth - 1)).toList ++ [index]⟩
      guard modifier.predicate.isSome
      qualifiers := qualifiers ++ [modifier]
    else if (!child.value.cat.objectBindings.isEmpty) then
      guard (child.value.cat.dependency.isNone && child.value.cat.objectBinding.any (·.2 == object))
    else
      guard (child.subtrees.all (·.value.cat.objectBindings.isEmpty))
  guard (!qualifiers.isEmpty)
  return ⟨frame, object, qualifiers⟩

/-- The legal interpretation selects the condition. The case provider
observes its qualified predicate or the actual subject classification.
A different argument cannot donate its modifier or satisfy the scope. -/
structure QualifiedPredicateEvidence where
  classify : ObjectId → FactStatus
  observe : QualifiedPredicateFrame → FactStatus

private def ClauseTree.qualifiedPredicateReader? (tree : ClauseTree Component) (key : Lean.Name) :
    Option (QualifiedPredicateEvidence → FactStatus) := do
  let (path, object) ← tree.conditionObjectAt? key
  let clause ← tree.enclosingClauseAt? path
  let roles ← tree.argumentsAt? clause
  let subjects := roles.filter (·.1 == .nsubj)
  if subjects.any (fun (_, source) => path.take source.depth == source) then
    guard (subjects.length == 1)
    return fun facts => facts.classify object
  let frame ← tree.qualifiedPredicateAt? path object
  return fun facts => facts.observe frame

instance : ConditionEvidence QualifiedPredicateEvidence (ObjectId → FactStatus) where
  reader source _ key := source.qualifiedPredicateReader? key
  input source _ observations := source.objectObservationInput observations

instance [ObservedConditionInput Input] : ConditionEvidence QualifiedPredicateEvidence Input where
  reader := (inferInstance : ConditionEvidence QualifiedPredicateEvidence (ObjectId → FactStatus)).reader
  input _ _ observations := ObservedConditionInput.fromObservations observations

/-- Read the actual nominal argument of a local oblique constituent. -/
private def ClauseTree.obliqueArgument? (node : ClauseTree Component) :
    Option (ClauseTree Component) := do
  let [oblique] := node.children.filter (fun child => child.value.cat.dependency == some .obl) | none
  if oblique.value.cat.linguistic == some (.lex .ADP) then
    let [argument] := oblique.children.filter (fun child =>
      child.value.cat.linguistic == some (.lex .NOUN) ||
      child.value.cat.linguistic == some (.lex .PROPN)) | none
    return argument
  else return oblique

/-- Ask about the fulfillment of the actual listed modifier goals under
a selected attachment reading. Non-covered members are not failures
and must remain absent. -/
structure ScopedModifierGoalsCase where
  choice : Option Lean.Name
  party : ObjectId
  observe : ObjectId → ObjectId → ObjectId → FactStatus

instance {defaultModel : Model} {observeModel : Model → Input → Output} :
    SourceQueryEvaluation.{u} (SyntaxModelAlternative defaultModel observeModel)
      ScopedModifierGoalsCase (Except SyntaxSelectionError (List (ObjectId × Option FactStatus))) where
  evaluate query facts := do
    let _ ← query.evaluate (⟨facts.choice⟩ : SyntaxChoiceCase)
    let some attachments := query.tree.resolvedSyntaxAttachments? | throw .invalidCandidateTree
    let [attachment] := attachments.filter (·.origin.key == query.value.key) | throw .invalidCandidateTree
    let [original] := (query.syntaxOrigins.getD []).filter (·.key == query.value.key) | throw .invalidCandidateTree
    unless original == attachment.origin do throw .invalidCandidateTree
    let [baseline] := attachment.fromTargets | throw .invalidCandidateTree
    let some origin := query.tree.subtreeAt baseline | throw .invalidCandidateTree
    let some allMembers := (ClauseTree.nominalMembers? origin) | throw .invalidCandidateTree
    let target := if facts.choice.isSome then attachment.target else baseline
    let some targeted := query.tree.subtreeAt target | throw .invalidCandidateTree
    let some covered := (ClauseTree.nominalMembers? targeted) | throw .invalidCandidateTree
    unless allMembers.eraseDups.length == allMembers.length && covered.all allMembers.contains do
      throw .invalidCandidateTree
    let [modifiers] := attachment.modifiers | throw .invalidCandidateTree
    let goals ← modifiers.mapM fun path => do
      let some frames := query.tree.predicateExtentFrames? path false | throw .invalidCandidateTree
      frames.mapM fun frame => do
        let some action := frame.predicate | throw .invalidCandidateTree
        let some recipient := (frame.singleBindingAt? .obl).bind (·.value) | throw .invalidCandidateTree
        return (action, recipient)
    let some clause := query.tree.enclosingClauseAt? attachment.host | throw .invalidCandidateTree
    let some party := query.tree.subjectObject? clause | throw .invalidCandidateTree
    if party != facts.party then return []
    return allMembers.map fun member =>
      (member, if covered.contains member then
        some (FactStatus.all (goals.flatten.map fun (action, recipient) =>
          facts.observe member action recipient)) else none)

/-- Nominal qualifications preserve the difference between a lexical
compound and a separately attached nominal modifier. They are source
roles, not a claim that the corresponding legal facts are established. -/
structure NominalArgument where
  object : ObjectId
  compounds : List ObjectId
  adjuncts : List ObjectId
  deriving Repr

private def ClauseTree.nominalArgument? (node : ClauseTree Component) : Option NominalArgument := do
  let object ← node.nominalObject?
  let compounds ← (node.children.filter (fun child =>
    child.value.cat.dependency == some .compound)).mapM fun child =>
      child.value.cat.objectBinding.map Prod.snd
  let adjuncts ← (node.children.filter (fun child => match child.value with
    | .phrase category .adjunction => category.linguistic == some (.lex .NOUN) ||
        category.linguistic == some (.lex .PROPN)
    | _ => false)).mapM fun child => do
      -- Membership inside a nominal adjunct is independent of its
      -- attachment to the external head. Inspect just its projection.
      let .phrase cat .adjunction := child.value | none
      let internal : ClauseTree Component := RoseTree.node (.phrase cat .projection) child.children
      ClauseTree.nominalMembers? internal
  return ⟨object, compounds, adjuncts.flatten⟩

/-- Actual source operands of a purpose-linked relational objective.
The implemented action, goal marker, and achieved relation are distinct. -/
structure RelationPurposeFrame where
  actor : ObjectId
  action : ObjectId
  argument : NominalArgument
  goal : ObjectId
  relation : ObjectId
  left : NominalArgument
  right : NominalArgument
  deriving Repr

private def ClauseTree.relationPurposeFrame? (tree : ClauseTree Component) :
    Option RelationPurposeFrame := do
  let links := tree.positionedSubtrees.filterMap fun (path, part) =>
    match part.value.cat.link with
    | some (.purpose, some support, some focus) => some (path, support, focus)
    | _ => none
  let [(path, support, focus)] := links | none
  let some parent := tree.subtreeAt path | none
  let some main := parent.children[focus]? | none
  let some goal := parent.children[support]? | none
  let some outer := tree.enclosingClauseAt? path | none
  let actor ← tree.subjectObject? outer
  let action ← ClauseTree.predicateHead? main
  let [object] := main.children.filter (fun child => child.value.cat.dependency == some .obj) | none
  let argument ← ClauseTree.nominalArgument? object
  let goalKey ← ClauseTree.predicateHead? goal
  let [embedded] := goal.children.filter (fun child =>
    child.value.cat.linguistic == some .S && child.value.cat.dependency == some .ccomp) | none
  let [subject] := embedded.children.filter (fun child =>
    child.value.cat.dependency == some .nsubj) | none
  let [predicate] := embedded.children.filter (fun child =>
    child.value.cat.linguistic == some (.lex .VERB) && child.value.cat.dependency.isNone) | none
  let left ← ClauseTree.nominalArgument? subject
  let relation ← ClauseTree.predicateHead? predicate
  let some counterpart := ClauseTree.obliqueArgument? predicate | none
  let right ← ClauseTree.nominalArgument? counterpart
  return ⟨actor, action, argument, goalKey, relation, left, right⟩

/-- Evidence may concern the already interpreted objects directly, or
their independently observed source qualifications. Neither form supplies
the source operands, and neither treats implementation as proof of the goal. -/
inductive RelationPurposeEvidence where
  | direct (present : ObjectId → FactStatus)
      (implements : ObjectId → ObjectId → FactStatus)
      (related : ObjectId → ObjectId → ObjectId → FactStatus)
  | qualified (observes : ObjectId → ObjectId → FactStatus)
      (includes : ObjectId → ObjectId → ObjectId → FactStatus)
      (implements : ObjectId → ObjectId → ObjectId → FactStatus)
      (related : ObjectId → ObjectId → ObjectId → FactStatus)

structure RelationPurposeCase where
  party : ObjectId
  evidence : RelationPurposeEvidence

def RelationPurposeFrame.evaluate (frame : RelationPurposeFrame) (facts : RelationPurposeCase) :
    Option (FactStatus × FactStatus) := do
  let scope := FactStatus.ofBool (facts.party == frame.actor)
  match facts.evidence with
  | .direct present implements related =>
    return (scope.and (implements frame.action frame.argument.object),
      scope.and (FactStatus.all [present frame.left.object, present frame.right.object,
        related frame.relation frame.left.object frame.right.object]))
  | .qualified observes includes implements related =>
    -- These are roles of the actual qualified arguments. If a requisite
    -- source qualification is absent the detailed question is not defined.
    guard (!frame.left.adjuncts.isEmpty && !frame.right.compounds.isEmpty &&
      !frame.right.adjuncts.isEmpty && !frame.argument.compounds.isEmpty)
    let implementation := FactStatus.all (frame.argument.compounds.map
      (implements frame.action frame.argument.object))
    let left := FactStatus.all (frame.left.adjuncts.map (fun key => observes key frame.left.object))
    let right := FactStatus.all (frame.right.compounds.flatMap fun head =>
      frame.right.adjuncts.map (includes frame.right.object head))
    return (scope.and implementation, scope.and (FactStatus.all [left, right,
      related frame.relation frame.left.object frame.right.object]))

instance : SourceQueryEvaluation.{u} (LegalModel Model) RelationPurposeCase
    (Except ConditionError (FactStatus × FactStatus)) where
  evaluate query facts := do
    unless query.tree.matchesReading query.reading &&
        query.value.reading.source == query.reading.source do throw .invalidScope
    let some frame := query.tree.relationPurposeFrame? | throw .invalidScope
    let some value := frame.evaluate facts | throw .invalidScope
    return value

/-- Case evidence for an activity whose actor is qualified by a relation
and whose range is prescribed externally. The caller supplies a requested
action/object pair, never the legal list of available pairs. -/
structure ActivityRangeEvidence where
  eligible : ObjectId → ObjectId → ObjectId → FactStatus
  sourced : Option (ObjectId → ObjectId → FactStatus)
  within : ObjectId → ObjectId → ObjectId → FactStatus
  action : ObjectId
  target : ObjectId

/-- Find the local subject qualification, not an unrelated verb in the
sentence or a term with a similar name. -/
private def ClauseTree.qualificationPair? (node : ClauseTree Component) :
    Option (ObjectId × ObjectId) := do
  let [modifier] := node.children.filter (fun child => match child.value with
    | .phrase category .adjunction => category.linguistic == some (.lex .VERB)
    | _ => false) | none
  let relation ← ClauseTree.predicateHead? modifier
  let [argument] := modifier.children.filter (fun child => child.value.cat.dependency == some .obj) | none
  let object ← ClauseTree.nominalObject? argument
  return (relation, object)

/-- The authority of a prescribed range is its own overt, bound subject.
The prescription and the range's object are separate roles. -/
private def ClauseTree.rangePrescription? (node : ClauseTree Component) :
    Option (ObjectId × ObjectId) := do
  let [modifier] := node.children.filter (fun child => match child.value with
    | .phrase category .adjunction => category.linguistic == some (.lex .VERB)
    | _ => false) | none
  let prescription ← ClauseTree.predicateHead? modifier
  let [actor] := modifier.children.filter (fun child => child.value.cat.dependency == some .nsubj) | none
  let law ← ClauseTree.nominalObject? actor
  return (law, prescription)

/-- The common range must actually attach distributively to each local
activity condition. A move to one conjunct cannot establish all of them. -/
private def ClauseTree.distributedActivityRange (tree : ClauseTree Component)
    (range : GornAddress) : Bool := Id.run do
  let some view := tree.layout.tree? (tree.components.map (·.text)) | return false
  let source := range.toList.dropLast
  let edges := view.sharedAdjunctAttachments.filter (fun edge => edge.source == source)
  let [groupPath] := (edges.map (·.target.dropLast)).eraseDups | return false
  let some group := view.subtreeAt ⟨groupPath⟩ | return false
  let some positions := Tree.coordinationMembers group | return false
  let paths := positions.map (fun position => groupPath ++ [position])
  return edges.length == paths.length && paths.all fun path =>
    edges.any (fun edge => edge.distribution == .distributive && edge.target == path) &&
      (tree.subtreeAt ⟨path⟩).any (fun constituent =>
        (constituent.children.filter (fun child => child.value.cat.linguistic == some (.lex .VERB) &&
          child.value.cat.conditionInput.isSome)).length == 1)

/-- Every selected activity has its own distributed legal-range attachment.
Check only that structural scope, not unrelated conditions of other clauses. -/
private def ClauseTree.activityRangeAttached (tree : ClauseTree Component)
    (activity : GornAddress) : Bool := Id.run do
  let some view := tree.layout.tree? (tree.components.map (·.text)) | return false
  let target := activity.toList.dropLast
  let [edge] := view.sharedAdjunctAttachments.filter fun edge =>
    edge.distribution == .distributive && edge.target == target | return false
  let some source := tree.subtreeAt ⟨edge.source⟩ | return false
  let [(range, index)] := source.children.zipIdx.filter
    (fun (child, _) => child.value.cat.linguistic == some (.lex .NOUN) &&
      child.children.any (fun head => head.value.cat.conditionInput.isSome &&
        head.value.cat.conditionObject == ClauseTree.nominalObject? child)) | return false
  return (ClauseTree.rangePrescription? range).isSome &&
    tree.distributedActivityRange ⟨edge.source ++ [index]⟩

/-- Adapt the common rule's own condition observations, not a second
hand-built applicability expression or an independently supplied action list. -/
instance [ObservedConditionInput Input] : ConditionEvidence.{u} ActivityRangeEvidence Input where
  reader source _ key := do
    let (path, object) ← source.conditionObjectAt? key
    let some node := source.subtreeAt path | none
    let category := node.value.cat
    let parentPath : GornAddress := ⟨path.toList.dropLast⟩
    let some parent := source.subtreeAt parentPath | none
    if category.linguistic == some (.lex .NOUN) then do
      guard (ClauseTree.nominalObject? parent == some object)
      if parent.value.cat.dependency == some .nsubj then do
        let (relation, target) ← ClauseTree.qualificationPair? parent
        return fun facts => facts.eligible object relation target
      else do
        let (law, prescription) ← ClauseTree.rangePrescription? parent
        guard (source.distributedActivityRange parentPath)
        return fun facts =>
          let within := facts.within object facts.action facts.target
          match facts.sourced with
          | none => within
          | some read => (read law prescription).and within
    else if category.linguistic == some (.lex .VERB) then do
      guard (ClauseTree.predicateHead? parent == some object &&
        source.activityRangeAttached path)
      let [target] := parent.children.filter (fun child => child.value.cat.dependency == some .obj) | none
      let members ← ClauseTree.nominalMembers? target
      return fun facts => FactStatus.ofBool (object == facts.action && members.contains facts.target)
    else none
  input _ _ observations := ObservedConditionInput.fromObservations observations

/-- When every source condition names an object, the generated rule is
identity-addressed. Preserve the same observed statuses through that input
rather than creating a new positional rule or rereading case facts. -/
instance : ConditionEvidence ActivityRangeEvidence (ObjectId → FactStatus) where
  reader := (inferInstance : ConditionEvidence ActivityRangeEvidence FactStatus).reader
  input source _ observations := source.objectObservationInput observations

/-- A question about the selected named word or phrase itself, distinct
from evaluation of a legal rule or any facts supplied by a caller. -/
inductive SourceNodeCase where
  | selected

structure SourceNodeConclusion (Value : Type) where
  model : LegalModel Value
  node : Lean.Name
  path : GornAddress
  quotation : String

instance : SourceQueryEvaluation.{u} Value SourceNodeCase
    (Except ConditionError (SourceNodeConclusion Value)) where
  localOccurrence := true
  evaluate query
    | .selected => do
      unless query.tree.matchesReading query.reading do throw .invalidScope
      let name := sourceNode query.name
      let some (path, part) := query.tree.fieldOccurrence? name | throw .missingRoot
      return ⟨query.model, name, path, String.join (part.components.map (·.text))⟩

/-- The sentence's structural query exposes actual grammatical frames;
the caller does not request a legal effect or choose source operands. -/
inductive SourceStructureCase where
  | predicateFrames

instance : SourceQueryEvaluation.{u} (LegalModel Model) SourceStructureCase
    (Except ConditionError (List (PredicateArguments ObjectId ObjectId ObjectId))) where
  localOccurrence := true
  evaluate query
    | .predicateFrames =>
      if query.tree.matchesReading query.reading then query.tree.sharedPredicateArguments else .error .invalidScope

/-- Direct coordination of predications uses the same member observation
as a normative position, while the separately interpreted modality and
rule applicability are not inferred from a grammatical role. -/
structure PredicateMemberCase where
  party : ObjectId
  selector : NormativeMemberSelector
  observe : SourcePredicateFrame → SourceBinding (Option ObjectId) → FactStatus
  /-- None selects the party's actual actions. Some assesses every source
  member under the supplied applicability scope, retaining negated rows. -/
  scope : Option FactStatus := none

private def PredicateMemberCase.assess (facts : PredicateMemberCase)
    (frames : List SourcePredicateFrame) :
    Except ConditionError (List (SourcePredicateFrame × List NormativeMemberReport)) := do
  let mut reports := []
  for frame in frames do
    let some holder := frame.subjectBinding?.bind (·.value) | throw .invalidScope
    if holder == facts.party || facts.scope.isSome then
      let status := Observation.partyScope (facts.scope.getD .established) holder facts.party
      let some members := frame.memberReports? facts.selector
        (fun member => status.and (facts.observe frame member)) | throw .invalidScope
      reports := reports ++ [(frame, members)]
  return reports

private def SourceQuery.validatedPredicateFrames (query : SourceQuery Component (List SourcePredicateFrame)) :
    Except ConditionError (List SourcePredicateFrame) := do
  unless query.tree.matchesReading query.reading do throw .invalidScope
  let some frames := query.tree.predicateFramesFor? (sourceNode query.name) | throw .invalidScope
  unless frames == query.value do throw .invalidScope
  return frames

private def SourceQuery.validatedPredicateFrame (query : SourceQuery Component SourcePredicateFrame) :
    Except ConditionError SourcePredicateFrame := do
  unless query.tree.matchesReading query.reading do throw .invalidScope
  let some frame := query.tree.predicateFrameFor? (sourceNode query.name) | throw .invalidScope
  unless frame == query.value do throw .invalidScope
  return frame

instance : SourceQueryEvaluation (List SourcePredicateFrame) PredicateMemberCase
    (Except ConditionError (List (SourcePredicateFrame × List NormativeMemberReport))) where
  localOccurrence := true
  evaluate query facts := do
    facts.assess (← query.validatedPredicateFrames)

instance : SourceQueryEvaluation SourcePredicateFrame PredicateMemberCase
    (Except ConditionError (List (SourcePredicateFrame × List NormativeMemberReport))) where
  localOccurrence := true
  evaluate query facts := do
    facts.assess [← query.validatedPredicateFrame]

/-- A case that asks about actual participants and observed performance,
rather than treating the presence of a subject as proof of an individual
legal duty. Applicability belongs to the selected target; performance
observations remain separate for every actual subject occurrence. -/
structure PredicateParticipationCase where
  selector : NormativeMemberSelector
  applicable : SourcePredicateFrame → SourceBinding (Option ObjectId) → FactStatus
  performed : SourcePredicateFrame → SourceBinding (Option ObjectId) →
    SourceBinding (Option ObjectId) → FactStatus

/-- Observe each actual subject occurrence without turning a grammatical
participant into a separate duty. Both nominal members and their predicative
qualifications use this participant reader. -/
private def participantReports (subjects : List (SourceBinding (Option ObjectId)))
    (observe : SourceBinding (Option ObjectId) → FactStatus) : List NormativeMemberReport :=
  subjects.map fun subject => ⟨subject, observe subject⟩

structure PredicateParticipationReport where
  member : SourceBinding (Option ObjectId)
  applicability : FactStatus
  participants : List NormativeMemberReport
  deriving BEq

private def PredicateParticipationCase.assess (facts : PredicateParticipationCase)
    (frames : List SourcePredicateFrame) :
    Except ConditionError (List (SourcePredicateFrame × List PredicateParticipationReport)) :=
  frames.mapM fun frame => do
    let some subjects := frame.subjectBindings? | throw .invalidScope
    let some members := frame.observeMembers? facts.selector (fun member =>
      ({ member, applicability := facts.applicable frame member,
         participants := participantReports subjects (fun subject => facts.performed frame subject member) } :
         PredicateParticipationReport)) | throw .invalidScope
    return (frame, members)

instance : SourceQueryEvaluation (List SourcePredicateFrame) PredicateParticipationCase
    (Except ConditionError (List (SourcePredicateFrame × List PredicateParticipationReport))) where
  localOccurrence := true
  evaluate query facts := do
    facts.assess (← query.validatedPredicateFrames)

instance : SourceQueryEvaluation SourcePredicateFrame PredicateParticipationCase
    (Except ConditionError (List (SourcePredicateFrame × List PredicateParticipationReport))) where
  localOccurrence := true
  evaluate query facts := do
    facts.assess [← query.validatedPredicateFrame]

/-- A predicative qualification supplies a separately observable source
occurrence. The caller supplies the factual interpretation of its link to the
governing action, not an author-programmed list of purposes or predicates. -/
structure PredicateQualificationCase where
  applicable : SourcePredicateFrame → SourceNominalPredication → FactStatus
  performed : SourcePredicateFrame → SourceBinding (Option ObjectId) →
    SourceNominalPredication → FactStatus

structure PredicateQualificationReport where
  qualification : SourceNominalPredication
  applicability : FactStatus
  participants : List NormativeMemberReport
  deriving BEq

private def PredicateQualificationCase.assess (facts : PredicateQualificationCase)
    (tree : ClauseTree Component) (frames : List SourcePredicateFrame) :
    Except ConditionError (List (SourcePredicateFrame × List PredicateQualificationReport)) := do
  frames.mapM fun frame => do
    let some subjects := frame.subjectBindings? | throw .invalidScope
    let some qualifications := tree.qualifyingPredications? frame [] | throw .invalidScope
    return (frame, qualifications.map fun qualification =>
      { qualification, applicability := facts.applicable frame qualification,
        participants := participantReports subjects (fun subject => facts.performed frame subject qualification) })

instance : SourceQueryEvaluation SourcePredicateFrame PredicateQualificationCase
    (Except ConditionError (List (SourcePredicateFrame × List PredicateQualificationReport))) where
  localOccurrence := true
  evaluate query facts := do
    facts.assess query.tree [← query.validatedPredicateFrame]

instance : SourceQueryEvaluation (List SourcePredicateFrame) PredicateQualificationCase
    (Except ConditionError (List (SourcePredicateFrame × List PredicateQualificationReport))) where
  localOccurrence := true
  evaluate query facts := do
    facts.assess query.tree (← query.validatedPredicateFrames)


/-- A case about authorization under a particular legal provision.
The evidence providers receive the source action and actual member as well
as the law and provision. The case does not supply any of those source IDs.
The selected syntactic role may denote a patient subject or another overt
core participant; a legal basis is not a substitute for a participant. -/
structure ProvisionActionCase where
  scope : FactStatus
  participant : UD.DepRel
  applicable : ObjectId → ObjectId → FactStatus
  authority : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus

instance : SourceQueryEvaluation SourcePredicateFrame ProvisionActionCase
    (Except ConditionError (CnLaw.NKind × List NormativeMemberReport)) where
  localOccurrence := true
  evaluate query facts := do
    unless query.tree.matchesReading query.reading do throw .invalidScope
    let some frame := query.tree.predicateFrameFor? (sourceNode query.name) | throw .invalidScope
    unless frame == query.value do throw .invalidScope
    let some kind := frame.modality? | throw .invalidScope
    unless [CnLaw.NKind.permission, .power].contains kind &&
        [.nsubj, .obj, .iobj].contains facts.participant do throw .invalidScope
    let some action := frame.predicate | throw .invalidScope
    let some (law, provision) := frame.legalProvision? | throw .invalidScope
    let some reports := frame.memberReports? (.dependency facts.participant) (fun member =>
      match member.value with
      | some target => facts.scope.and
          ((facts.authority law provision action target).and (facts.applicable action target))
      | none => .undetermined) | throw .invalidScope
    return (kind, reports)

/-- An independently interpreted apposition keeps both actual occurrences;
missing interpretation never manufactures an identity or legal condition. -/
structure InterpretedApposition where
  apposition : SourceNominalApposition
  reading : Option CnLaw.Interpretation.AppositionReading
  deriving BEq

inductive AppositionCase where
  | selected

private def ClauseTree.appositionReadingAt? (tree : ClauseTree Component)
    (source : GornAddress) : Option CnLaw.Interpretation.AppositionReading := do
  let some (node : ClauseTree Component) := tree.subtreeAt source | none
  guard (node.value.cat.dependency == some .appos)
  let [marker] := node.children.filterMap ClauseTree.nominalAppositionMarker? | none
  let some (.appositionReading reading) := marker.meaning | none
  return reading

instance : SourceQueryEvaluation SourceNominalFrame AppositionCase
    (Except ConditionError (List InterpretedApposition)) where
  localOccurrence := true
  evaluate query _ := do
    unless query.tree.matchesReading query.reading do throw .invalidScope
    let some [actual] := query.tree.nominalFramesFor? (sourceNode query.name) | throw .invalidScope
    unless actual == query.value do throw .invalidScope
    let some appositions := actual.appositions? | throw .invalidScope
    return appositions.map fun selected => ⟨selected, query.tree.appositionReadingAt? selected.attachment⟩

/-- Observe the lexical qualifications of the actual member occurrence,
or its bare head when there is no qualification. Relative predicates have
their own independent observation and are not evaluated as lexical facts. -/
def Observation.predicateMemberQualifications (frame : SourcePredicateFrame)
    (member : SourceBinding (Option ObjectId))
    (observe : ObjectId → ObjectId → ObjectId → FactStatus) : FactStatus := Id.run do
  let some action := frame.predicate | return .undetermined
  let some target := member.value | return .undetermined
  let [selected] := (frame.arguments.flatMap (·.nominalStructure)).filter
    (fun nominal => nominal.headBinding == some member) | return .undetermined
  let some nominal := selected.lexicalFrame? | return .undetermined
  let facets := nominal.qualifiers
  if facets.isEmpty then return observe action target target
  return FactStatus.all (facets.map (observe action target))

structure QualifiedMemberCase where
  scope : FactStatus
  observe : ObjectId → ObjectId → FactStatus

structure PartyQualifiedMemberCase where
  scope : FactStatus
  party : ObjectId
  paired : ObjectId → ObjectId → FactStatus
  observe : ObjectId → ObjectId → FactStatus

instance [ObservedConditionInput Input] :
    SourceQueryEvaluation.{u} (RulePair.Rule (FactStatus × Input) Effect FactStatus)
      QualifiedMemberCase (Except ConditionError (List (Effect × ObjectId × FactStatus))) where
  evaluate query facts := query.tree.queryQualifiedMembers query.model query.field facts.scope facts.observe

instance [ObservedConditionInput Input] :
    SourceQueryEvaluation.{u} (RulePair.Rule (FactStatus × Input) Effect FactStatus)
      PartyQualifiedMemberCase (Except ConditionError (List (Effect × ObjectId × FactStatus))) where
  evaluate query facts := query.tree.queryQualifiedMembersForParty query.model query.field
    facts.scope facts.party facts.paired facts.observe

end CnLaw.Syntax
