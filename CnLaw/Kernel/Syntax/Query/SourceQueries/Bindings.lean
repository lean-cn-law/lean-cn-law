import CnLaw.Kernel.Syntax.Query.Evidence

/-! Source queries: bindings. -/
namespace CnLaw.Syntax

open CnLaw.Organization
open Objects (ObjectId)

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

/-- Same source-bound argument geometry, with confirmed nonlocal
specification included when the actual selected anchor carries it. -/
def ClauseTree.locatedNominalArgumentBindings? (tree : ClauseTree Component)
    (source : GornAddress) : Option SourceNominalArgument := do
  let some (node : ClauseTree Component) := tree.subtreeAt source | none
  guard node.value.cat.isNominalConstituent
  let raw ← tree.locatedNominalMembers? source
  let members ← raw.mapM (·.headBinding)
  guard (!members.isEmpty)
  return ⟨members, raw⟩

private def ClauseTree.nominalMemberBindings? (node : ClauseTree Component) :
    Option (List (SourceBinding (Option ObjectId))) :=
  (ClauseTree.nominalArgumentBindings? node).map (·.members)

/-- A concrete nominal member list is the projection of the actual source geometry. -/
def ClauseTree.nominalMembers? (node : ClauseTree Component) : Option (List ObjectId) :=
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
  /-- An independently typed modality on an enclosing predicate projection.
  The actual shared source is kept separate from this member's lexical head;
  it does not turn coordination into separate legal obligations. -/
  scopedModalities : List (SourceBinding CnLaw.NKind) := []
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
def SourcePredicateFrame.modalityBindings (frame : SourcePredicateFrame) :
    List (SourceBinding CnLaw.NKind) :=
  let project := fun meaning => match meaning with
    | SourceAtomicMeaning.modality value => some value
    | _ => none
  (frame.headBinding.bind (·.projectMeaning? project)).toList ++
    frame.meaningBindingsAt .aux project ++ frame.meaningBindingsAt .cop project

def SourcePredicateFrame.modalityBinding? (frame : SourcePredicateFrame) :
    Option (SourceBinding CnLaw.NKind) := do
  let [binding] := frame.modalityBindings | none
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

/-- A grammatical particle may mark a lexical modifier but may not
supply its semantic identity. Only actual case/clause markers with no
model or named field are transparent; an ordinary lexical operand, an
unmarked particle or an independently interpreted adposition is not. -/
def ClauseTree.isGrammarOnlyModifierParticle (part : ClauseTree Component) : Bool :=
  part.children.isEmpty && part.value.cat.linguistic == some (.lex .PART) &&
    part.value.cat.fields.isEmpty && part.value.cat.payloads.isEmpty &&
    [some UD.DepRel.case, some .mark].contains part.value.cat.dependency

/-- A one-word lexical modifier may have a phrase-level attachment review.
Its actual lexical payload still belongs to the child occurrence. Do not
resolve a compound, a distinct grammatical role, or an explicitly named
but unbound phrase by guessing from its contents. -/
def ClauseTree.directModifierBinding? (node : ClauseTree Component)
    (source : GornAddress) : Option (SourceBinding (Option ObjectId)) :=
  match sourceBindingOf source node.value with
  | some binding => some binding
  | none =>
    match node.children.zipIdx.filter (fun (part, _) => !ClauseTree.isGrammarOnlyModifierParticle part) with
    | [(child,index)] =>
      if node.value.cat.fields.isEmpty && child.children.isEmpty &&
          child.value.cat.linguistic == node.value.cat.linguistic &&
          child.value.cat.dependency.isNone then
        sourceBindingOf (source * ⟨[index]⟩) child.value
      else none
    | _ => none

/-- Explicit bindings never lose their own source to a lexical child. -/
theorem ClauseTree.directModifierBinding_explicit (node : ClauseTree Component)
    (source : GornAddress) (binding : SourceBinding (Option ObjectId))
    (actual : sourceBindingOf source node.value = some binding) :
    node.directModifierBinding? source = some binding := by
  simp [ClauseTree.directModifierBinding?, actual]

/-- Two or more actual content children (as opposed to grammatical
particles) cannot manufacture a unique source by selecting whichever
embedded word happens to carry a payload. -/
theorem ClauseTree.directModifierBinding_compound (node : ClauseTree Component)
    (source : GornAddress) (first second : ClauseTree Component × Nat)
    (rest : List (ClauseTree Component × Nat))
    (actual : sourceBindingOf source node.value = none)
    (children : node.children.zipIdx.filter (fun (part, _) => !ClauseTree.isGrammarOnlyModifierParticle part) =
      first :: second :: rest) :
    node.directModifierBinding? source = none := by
  simp [ClauseTree.directModifierBinding?, actual, children]

end CnLaw.Syntax
