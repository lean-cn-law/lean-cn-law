import CnLaw.Kernel.Syntax.Query.ConditionCompiler
import Std.Data.HashMap.Lemmas

/-! Typed evidence providers, argument and member selection from source. -/
namespace CnLaw.Syntax

open CnLaw.Organization
open Objects (ObjectId)

/-- A bound object or ordered tuple supplies the arguments of an
observation. The case provider supplies its status, never the syntax. -/
class Observation (Args : Type) (Reader : outParam Type) where
  read : Args → Reader → FactStatus

instance : Observation ObjectId (ObjectId → FactStatus) where
  read key query := query key

instance : Observation (Objects.PropertyAttribution Subject Qualification)
    (Objects.PropertyAttribution Subject Qualification → FactStatus) where
  read key query := query key

instance : Observation (Option Value) (Option Value → FactStatus) where
  read key query := query key

instance [Observation Args Reader] : Observation (Key × Args) (Key → Reader) where
  read args query := Observation.read args.2 (query args.1)

/-- A rule's fact slots may still contain source-specific readers. Bind the
same case key to every slot before the selected rule uses its operands. -/
class Observation.CaseInputs (Key Facts : Type) (Readers : outParam Type) where
  bind : Key → Readers → Facts

instance : Observation.CaseInputs Key FactStatus (Key → FactStatus) where
  bind key read := read key

instance {Key Arg Result : Type} :
    Observation.CaseInputs Key (Arg → Result) (Key → Arg → Result) where
  bind key read := read key

instance [Observation.CaseInputs Key First FirstReader] [Observation.CaseInputs Key Rest RestReader] :
    Observation.CaseInputs Key (First × Rest) (FirstReader × RestReader) where
  bind key readers := (Observation.CaseInputs.bind key readers.1, Observation.CaseInputs.bind key readers.2)

/-- Apply the actual rule to one case. A reader's unknown status remains
unknown and the fact slot retains the rule's own choice of operands. -/
abbrev Observation.ruleAtCase [Observation.CaseInputs Key Facts Readers]
    (rule : RulePair.Rule Facts Effect FactStatus) (key : Key) (readers : Readers) : FactStatus :=
  rule.activeStatus (Observation.CaseInputs.bind key readers)

/-- Read a single retained alternative, rejecting absence and conflict. -/
def RetainedModelContext.exclusive (earlier later : Option Value) : Option Value :=
  match earlier, later with
  | some value, none | none, some value => some value
  | _, _ => none

/-- Evaluate a common legal basis against its bound source operands, then
qualify each case-specific observation without changing the source scope. -/
def Observation.withRequiredBasis
    (query : Scope → (ObjectId → FactStatus) → Result)
    (combine : FactStatus → FactStatus → FactStatus)
    (law provision : ObjectId) (scope : Scope)
    (prove : ObjectId → ObjectId → FactStatus) (observe : ObjectId → FactStatus) : Result :=
  query scope fun target => combine (Observation.read (law, provision) prove) (observe target)

/-- A query that asks about a provision may obtain its evidence from the
specified instrument. The provision still comes from the underlying query. -/
def Observation.withInstrument
    (query : Context → Input → (ObjectId → FactStatus) → Result)
    (instrument : ObjectId) (context : Context) (input : Input)
    (prove : ObjectId → ObjectId → FactStatus) : Result :=
  query context input fun provision => Observation.read (instrument, provision) prove

/-- One actual dependency edge. It retains the head that owns the
modifier, including when that head itself modifies an outer constituent. -/
structure SourceNominalQualification where
  attachment : GornAddress
  role : UD.DepRel
  governed : SourceBinding ObjectId
  modifier : SourceBinding ObjectId
  deriving BEq

def SourceNominalQualification.rebase (edge : SourceNominalQualification) (origin : GornAddress) :
    SourceNominalQualification :=
  ⟨origin * edge.attachment, edge.role, edge.governed.rebase origin, edge.modifier.rebase origin⟩

/-- A nominal attachment carries either a real bound modifier or the
actual occurrence of a predicative qualifier. The latter does not
invent an object ID, nor collapse a predicate's arguments into one. -/
inductive SourceNominalFacet where
  | bound (modifier : SourceBinding (Option ObjectId))
  | predication (interpretation : Option (SourceBinding (Option ObjectId)))
  deriving BEq

structure SourceNominalAttachment where
  attachment : GornAddress
  role : UD.DepRel
  governed : SourceBinding ObjectId
  facet : SourceNominalFacet
  /-- Outermost independently resolved supplement member for this edge.
  A supplement is not an ordinary qualification of the governing head. -/
  appositionScope : Option GornAddress := none
  deriving BEq

def SourceNominalAttachment.rebase (edge : SourceNominalAttachment) (origin : GornAddress) : SourceNominalAttachment :=
  ⟨origin * edge.attachment, edge.role, edge.governed.rebase origin,
    (match edge.facet with
    | .bound modifier => .bound (modifier.rebase origin)
    | .predication interpretation => .predication (interpretation.map (·.rebase origin))),
    edge.appositionScope.map (origin * ·)⟩

/-- The bound semantic view of one actual attachment. -/
structure SourceNominalMeaning where
  attachment : GornAddress
  role : UD.DepRel
  governed : SourceBinding ObjectId
  modifier : SourceBinding (Option ObjectId)
  deriving BEq

/-- The actual head and its scoped, arbitrarily many qualifications.
The paths identify independently bound occurrences, not authored operand lists. -/
structure SourceNominalFrame where
  source : GornAddress
  headBinding : SourceBinding ObjectId
  attachments : List SourceNominalAttachment
  deriving BEq

/-- Ordinary qualification excludes the entire independently scoped
apposition branch, including its own internal modifiers. -/
def SourceNominalFrame.ordinaryAttachments (frame : SourceNominalFrame) : List SourceNominalAttachment :=
  frame.attachments.filter (·.appositionScope.isNone)

/-- Object-qualified and independently typed views are projections of
one actual attachment list, not independent representations of the tree. -/
def SourceNominalFrame.qualifications (frame : SourceNominalFrame) : List SourceNominalQualification :=
  frame.ordinaryAttachments.filterMap fun edge => do
    guard (edge.role != .det)
    let .bound binding := edge.facet | none
    let modifier ← binding.object?
    return ⟨edge.attachment, edge.role, edge.governed, modifier⟩

def SourceNominalFrame.meanings (frame : SourceNominalFrame) : List SourceNominalMeaning :=
  frame.ordinaryAttachments.filterMap fun edge => do
    let modifier ← match edge.facet with
      | .bound binding => some binding
      | .predication interpretation => interpretation
    guard modifier.meaning.isSome
    return ⟨edge.attachment, edge.role, edge.governed, modifier⟩

def SourceNominalFrame.predications (frame : SourceNominalFrame) : List SourceNominalAttachment :=
  frame.ordinaryAttachments.filter (fun edge => match edge.facet with | .predication _ => true | _ => false)

/-- The actual apposition supplies distinct source occurrences and its own
qualifications. Distinct or equal object identities alone do not decide the
legal interpretation of an apposition. -/
structure SourceNominalApposition where
  attachment : GornAddress
  governor : SourceBinding ObjectId
  supplement : SourceNominalFrame
  deriving BEq

def SourceNominalFrame.appositions? (frame : SourceNominalFrame) :
    Option (List SourceNominalApposition) := do
  (frame.attachments.filter (·.role == .appos)).mapM fun edge => do
    let scope ← edge.appositionScope
    let .bound binding := edge.facet | none
    let head ← binding.object?
    let own := (frame.attachments.filter (fun other => other.role != .appos &&
      other.appositionScope == some scope)).map (fun other => {other with appositionScope := none})
    return ⟨edge.attachment, edge.governed, ⟨scope, head, own⟩⟩

def SourceBinding.optionalObject (binding : SourceBinding ObjectId) : SourceBinding (Option ObjectId) :=
  ⟨binding.source, binding.declaration, binding.dependency, binding.semanticSlot,
    binding.referent, some binding.value, binding.meaning⟩

def SourceNominalFrame.head (frame : SourceNominalFrame) : ObjectId :=
  frame.headBinding.value

def SourceNominalFrame.modifierBindings (frame : SourceNominalFrame) : List (SourceBinding ObjectId) :=
  frame.qualifications.map (·.modifier)

def SourceNominalFrame.qualifiers (frame : SourceNominalFrame) : List ObjectId :=
  frame.modifierBindings.map (·.value)

def SourceNominalFrame.directQualifications (frame : SourceNominalFrame) :
    List SourceNominalQualification :=
  frame.qualifications.filter (fun edge => edge.governed.source == frame.headBinding.source)

/-- A consumer selecting one particular modifier must ask for its actual
native attachment role. Multiple matches remain ambiguous, regardless of
word order or repeated object identities. -/
def SourceNominalFrame.modifierAt? (frame : SourceNominalFrame) (role : UD.DepRel) :
    Option (SourceBinding ObjectId) := do
  let [edge] := frame.directQualifications.filter (·.role == role) | none
  return edge.modifier

/-- A qualified nominal condition observes the actual governed head
and each directly attached qualification. Unresolved bindings never
supply a successful empty conjunction. -/
@[irreducible] def Observation.nominalStatus (frame : SourceNominalFrame)
    (observe : ObjectId → ObjectId → FactStatus) : FactStatus :=
  let edges := frame.directQualifications
  if edges.isEmpty then .undetermined
  else FactStatus.all (edges.map fun edge => observe edge.governed.value edge.modifier.value)

instance : Observation SourceNominalFrame (ObjectId → ObjectId → FactStatus) where
  read := Observation.nominalStatus

def SourceNominalFrame.rebase (frame : SourceNominalFrame) (origin : GornAddress) : SourceNominalFrame :=
  ⟨origin * frame.source, frame.headBinding.rebase origin,
    frame.attachments.map (·.rebase origin)⟩

/-- A typed provision reference exposes the same two legal operands
whether the source already has a pair or a qualified provision model. -/
class Observation.ProvisionReference (Value : Type) where
  operands : Value → Option (ObjectId × ObjectId)

instance : Observation.ProvisionReference (ObjectId × ObjectId) where
  operands := some

instance : Observation.ProvisionReference (Objects.PropertyAttribution ObjectId ObjectId) where
  operands ref := some (ref.property, ref.subject)

instance : Observation.ProvisionReference SourceNominalFrame where
  operands frame := do
    let [edge] := frame.qualifications | none
    guard (edge.role == .nmod && edge.governed.source == frame.headBinding.source)
    return (edge.modifier.value, frame.head)

/-- A scope is supported by one provision of one instrument. The scope
head and its provision modifier supply the ordered evidence arguments. -/
def Observation.inProvision (scope : ObjectId) (provision : Value)
    [Observation.ProvisionReference Value]
    (covers : ObjectId → ObjectId → ObjectId → FactStatus) : FactStatus :=
  match Observation.ProvisionReference.operands provision with
  | some (law, rule) => Observation.read (law, rule, scope) covers
  | none => .undetermined

/-- One case of a scoped predicate. These are independent observations,
not a manually ordered list of condition names. The selected source must
identify which kind of operand can use each provider. -/
structure ScopedPredicateEvidence where
  subject : ObjectId → FactStatus
  provision : ObjectId → ObjectId → ObjectId → FactStatus
  action : ObjectId → FactStatus

/-- Case observations for an actual qualified nominal: the caller provides
the participant, the head and each independently observed modifier.
The caller does not supply the list of modifiers or its source addresses.
An unqualified nominal is a separate observation, not vacuous truth. -/
structure QualifiedNominalEvidence where
  participant : ObjectId
  unqualified : ObjectId → ObjectId → FactStatus
  qualified : ObjectId → ObjectId → ObjectId → FactStatus

/-- An explicitly typed numerical expression may itself be the head of a
nominal measure or proportion. Untyped numerals and marked modifiers are
not promoted to an independent legal participant. -/
private def ClauseCategory.isTypedNumericHead (category : ClauseCategory Component) : Bool :=
  category.linguistic == some (.lex .NUM) && category.dependency.isNone &&
    category.payloads.any (fun payload => match payload.meaning with
      | some (.quantityMagnitude _) | some (.ratioFraction _) | some (.ratioThreshold _) => true
      | _ => false)

private def nominalModifierRole (role : Option UD.DepRel) : Bool :=
  [some .amod, some .compound, some .nmod, some .acl, some .advmod, some .nummod].contains role

/-- An actual typed determiner contributes scope to the containing nominal,
not a second head or another member of its coordination. The lexical POS
and unique typed binding suffice where no competing dependency is marked.
Do not confuse an independent object, a different role or an untyped
payload with a scope marker. -/
def ClauseTree.nominalScopeMarker? (part : ClauseTree Component) :
    Option (SourceBinding (Option ObjectId)) := do
  let category := part.value.cat
  guard (part.children.isEmpty && category.linguistic == some (.lex .DET) &&
    [none, some UD.DepRel.det].contains category.dependency &&
    category.conditionInput.isNone)
  let binding ← sourceBindingOf ⟨[]⟩ part.value
  guard (binding.value.isNone && binding.referent.isNone)
  let some (.quantifier _) := binding.meaning | none
  return binding

/-- An independently marked grammatical adverb at the apposition is not
an ordinary nominal qualification, even without a legal interpretation. -/
private def ClauseTree.isNominalAppositionMarker (part : ClauseTree Component) : Bool :=
  part.children.isEmpty && part.value.cat.dependency == some .advmod &&
    part.value.cat.linguistic == some (.lex .ADV) && part.value.cat.conditionInput.isNone &&
    part.value.cat.objectBindings.isEmpty && part.value.cat.objectReferent.isNone &&
    part.value.cat.payloads.all (fun payload => match payload.meaning with
      | none | some (.appositionReading _) => true
      | _ => false)

/-- A typed marker at an appositive constituent belongs to the relation,
not to the local nominal head or any of its ordinary modifiers. -/
def ClauseTree.nominalAppositionMarker? (part : ClauseTree Component) :
    Option (SourceBinding (Option ObjectId)) := do
  guard part.isNominalAppositionMarker
  let binding ← sourceBindingOf ⟨[]⟩ part.value
  guard (binding.value.isNone && binding.referent.isNone)
  let some (.appositionReading _) := binding.meaning | none
  return binding

/-- The operation of the actual native nominal group, with its
selected branch occurrence. A repeated legal identity cannot merge the
branches of different scopes. The paths rebase with existing geometry. -/
structure SourceNominalChoiceScope where
  groupSource : GornAddress
  operation : ConditionGrouping
  branchSource : GornAddress
  deriving BEq

def SourceNominalChoiceScope.rebase (scope : SourceNominalChoiceScope)
    (origin : GornAddress) : SourceNominalChoiceScope :=
  { scope with
    groupSource := origin * scope.groupSource
    branchSource := origin * scope.branchSource }

/-- The grammar retains an actual modifier edge even when no independent
semantic value or concrete governed object has been established. -/
structure SourceNominalEdge where
  attachment : GornAddress
  role : UD.DepRel
  governedSource : GornAddress
  governed : Option (SourceBinding (Option ObjectId))
  facet : Option SourceNominalFacet
  appositionScope : Option GornAddress := none
  choiceScopes : List SourceNominalChoiceScope := []
  deriving BEq

def SourceNominalEdge.rebase (edge : SourceNominalEdge) (origin : GornAddress) : SourceNominalEdge :=
  ⟨origin * edge.attachment, edge.role, origin * edge.governedSource,
    edge.governed.map (·.rebase origin),
    (edge.facet.map fun facet => match facet with
      | .bound binding => .bound (binding.rebase origin)
      | .predication meaning => .predication (meaning.map (·.rebase origin))),
    edge.appositionScope.map (origin * ·), edge.choiceScopes.map (·.rebase origin)⟩

/-- Keep the reason for an incomplete whole nominal: an independently
read relative predicate is not a malformed lexical qualification. -/
inductive NominalResolution where
  | complete
  | relative
  | unresolved
  deriving BEq

def NominalResolution.merge : NominalResolution → NominalResolution → NominalResolution
  | .unresolved, _ | _, .unresolved => .unresolved
  | .relative, _ | _, .relative => .relative
  | .complete, .complete => .complete

private def NominalResolution.when (test : Bool) (resolution : NominalResolution := .unresolved) :
    NominalResolution := if test then resolution else .complete

/-- One structural nominal occurrence; object-qualified frames are a
projection, not a second traversal. -/
structure SourceNominalMember where
  source : GornAddress
  headSource : GornAddress
  headBinding : Option (SourceBinding (Option ObjectId))
  attachments : List SourceNominalEdge
  resolution : NominalResolution := .complete
  choiceScopes : List SourceNominalChoiceScope := []
  deriving BEq

def SourceNominalMember.rebase (member : SourceNominalMember) (origin : GornAddress) : SourceNominalMember :=
  ⟨origin * member.source, origin * member.headSource, member.headBinding.map (·.rebase origin),
    member.attachments.map (·.rebase origin), member.resolution,
    member.choiceScopes.map (·.rebase origin)⟩

/-- Each marker retains its exact lexical source and binds only the
resolved actual nominal head; it does not acquire an independent identity. -/
def SourceNominalMember.scopeMarkerEdges (member : SourceNominalMember)
    (markers : List (SourceBinding (Option ObjectId))) : List SourceNominalEdge :=
  markers.map fun binding =>
    ⟨binding.source, .det, member.headSource, member.headBinding, some (.bound binding), none, []⟩

theorem SourceNominalMember.scopeMarkerEdges_exact
    (member : SourceNominalMember) (markers : List (SourceBinding (Option ObjectId))) :
    ∀ edge ∈ member.scopeMarkerEdges markers, ∃ marker ∈ markers,
      edge.attachment = marker.source ∧ edge.role = .det ∧
        edge.governedSource = member.headSource ∧ edge.governed = member.headBinding ∧
        edge.facet = some (.bound marker) := by
  intro edge h
  obtain ⟨marker, hm, rfl⟩ := List.mem_map.mp h
  exact ⟨marker, hm, rfl, rfl, rfl, rfl, rfl⟩

theorem SourceNominalMember.scopeMarkerEdges_complete
    (member : SourceNominalMember) (markers : List (SourceBinding (Option ObjectId)))
    (marker : SourceBinding (Option ObjectId)) (h : marker ∈ markers) :
    (⟨marker.source, .det, member.headSource, member.headBinding,
      some (.bound marker), none, []⟩ : SourceNominalEdge) ∈ member.scopeMarkerEdges markers := by
  exact List.mem_map.mpr ⟨marker, h, rfl⟩

/-- Read dependents from the already resolved occurrence geometry. Local
and distributed modifiers use the same edges; an identically bound object
elsewhere is not a substitute for this head. -/
def SourceNominalMember.dependentAddresses (member : SourceNominalMember) (role : UD.DepRel) :
    List GornAddress :=
  (member.attachments.filterMap fun edge =>
    if edge.role == role && edge.governedSource == member.headSource &&
        edge.governed == member.headBinding then some edge.attachment else none).eraseDups

def SourceNominalMember.frame? (member : SourceNominalMember) : Option SourceNominalFrame := do
  guard (member.resolution == .complete)
  let head ← member.headBinding.bind SourceBinding.object?
  let edges ← member.attachments.mapM fun edge => do
    return (⟨edge.attachment, edge.role, ← edge.governed.bind SourceBinding.object?,
      ← edge.facet, edge.appositionScope⟩ : SourceNominalAttachment)
  return ⟨member.source, head, edges⟩

/-- An explicitly lexical-only view omits independently read relative
predicates, never a malformed or missing lexical attachment. -/
def SourceNominalMember.lexicalFrame? (member : SourceNominalMember) : Option SourceNominalFrame := do
  guard (member.resolution != .unresolved)
  let lexical := member.attachments.filter fun edge => match edge.facet with
    | some (.predication _) => false
    | _ => true
  ({ member with attachments := lexical, resolution := .complete }).frame?

private def SourceNominalMember.uniqueIdentities (member : SourceNominalMember) : Bool :=
  let head := (member.headBinding.bind (·.value)).map (fun value => (member.headSource, value))
  let ids := head.toList ++ member.attachments.filterMap (fun edge => do
    guard (edge.role != .det && edge.role != .appos)
    let some (.bound binding) := edge.facet | none
    let value ← binding.value
    return (edge.governedSource, value))
  ids.eraseDups.length == ids.length

/-- A clause can have implicit participants. A sentential constituent, an
actual argument or a grammatical clause marker identifies predication;
a purely lexical qualification with bound modifiers is still read through
the same nominal structure. No word spelling determines this distinction. -/
private def ClauseTree.nominalPredication (child : ClauseTree Component) : Bool :=
  if child.children.isEmpty then false else
    let category := child.value.cat
    let arguments := fun _ : Unit => child.subtrees.any (fun part => part.value.cat.dependency.any
      (fun role => [UD.DepRel.nsubj, .csubj, .obj, .iobj, .obl, .ccomp, .xcomp, .advcl].contains role))
    match category.dependency, category.linguistic with
    | some .acl, some .S => true
    | some .acl, some (.lex .VERB) | some .acl, some (.lex .ADJ) =>
      child.children.any (fun part => part.value.cat.dependency == some .mark ||
        [some (.lex .PART), some (.lex .SCONJ)].contains part.value.cat.linguistic) || arguments ()
    | some .amod, some (.lex .ADJ) => arguments ()
    | _, _ => false

/-- A nominal modifier may itself contain a genuine relative predicate.
Its arguments belong to that predicate, not to the enclosing nominal.
Reject stray core arguments outside this exact predicative boundary. -/
private def ClauseTree.nominalModifierArgumentsValid (part : ClauseTree Component) : Bool :=
  (part.fold fun label (children : List (ClauseTree Component × Bool × Bool)) =>
    let current : ClauseTree Component := RoseTree.node label (children.map Prod.fst)
    let stray := label.cat.dependency.any fun role =>
      [UD.DepRel.nsubj, .csubj, .obj, .iobj, .obl, .ccomp, .xcomp, .advcl].contains role
    let descendantsValid := if let some projection := current.adpositionalProjection? .obl then
      children.zipIdx.all fun ((_, childrenValid, valid), index) =>
        if index == projection.complementIndex then childrenValid else valid
      else children.all (·.2.2)
    (current, descendantsValid, current.nominalPredication || (!stray && descendantsValid))).2.2

private def attachNominalMembersAt (head : SourceNominalMember)
    (origin : GornAddress) (role : UD.DepRel) (members : List SourceNominalMember) :
    List SourceNominalEdge :=
  -- Distinct distributed members can share one nested modifier occurrence.
  -- When composing their graphs, keep that exact edge only once. Equality
  -- includes its actual attachment, governor, binding and scope; a distinct
  -- source occurrence with the same object identity is still checked below.
  (members.flatMap fun member =>
    let frame := member.rebase origin
    let scope := if role == .appos then some frame.source else none
    let attachments := if scope.isSome then frame.attachments.map fun edge =>
      { edge with appositionScope := edge.appositionScope.or scope }
      else frame.attachments
    ⟨origin, role, head.headSource, head.headBinding,
      frame.headBinding.map SourceNominalFacet.bound, scope, frame.choiceScopes⟩ :: attachments).eraseDups

/-- The shared native attachment graph is the sole authority for
distributing independently bound nominal modifiers. Both direct and nested
coordination supply their real head occurrences and actual modifier indices. -/
private def ClauseTree.distributeNominalModifiers?
    (current : ClauseTree Component)
    (children : List (ClauseTree Component × (Unit → Option (List SourceNominalMember))))
    (heads : List SourceNominalMember) (indices : List Nat) :
    Option (List SourceNominalMember) := do
  if indices.isEmpty then return heads
  let view ← current.layout.tree? (current.components.map (·.text))
  -- The consumer owns an immediate modifier of this root. Descendant
  -- sources cannot match a singleton source path.
  let graph := view.localSharedAdjunctAttachments
  let mut result := heads
  for index in indices do
    let some (child, facets) := children[index]? | none
    let some role := child.value.cat.dependency | none
    let predicative := child.nominalPredication
    guard (predicative || ([UD.DepRel.nmod, .compound, .amod, .nummod].contains role &&
      (child.value.cat.isNominalConstituent ||
        [some (.lex .ADJ), some (.lex .NUM)].contains child.value.cat.linguistic ||
        (child.adpositionalProjection? .obl).isSome)))
    guard (SharedAdjunctAttachment.distributesTo graph [index]
      (result.map (fun frame => frame.headSource.toList)))
    if predicative then
      let meaning := (sourceBindingOf ⟨[index]⟩ child.value).filter (·.meaning.isSome)
      result := result.map fun head =>
        let edge : SourceNominalEdge := ⟨⟨[index]⟩, role, head.headSource, head.headBinding, some (.predication meaning), none, []⟩
        { head with
          attachments := head.attachments ++ [edge]
          resolution := head.resolution.merge (NominalResolution.when meaning.isNone .relative) }
    else
      guard child.nominalModifierArgumentsValid
      let modifiers ← facets ()
      guard (!modifiers.isEmpty)
      result ← result.mapM fun head => do
        let extended : SourceNominalMember := { head with
          attachments := head.attachments ++ attachNominalMembersAt head ⟨[index]⟩ role modifiers
          resolution := modifiers.foldl (fun (acc : NominalResolution) value => acc.merge value.resolution) head.resolution }
        guard extended.uniqueIdentities
        return extended
  return result

/-- Resolve the same native conjuncts, local named bindings and explicit
attachment geometry for a nominal or its modifier. A coordinated modifier
contributes one edge per actual member, all owned by its governing head. -/
def ClauseTree.nominalMembersWithAttachments (part : ClauseTree Component) :
    Option (List SourceNominalMember) :=
  (part.fold fun label (children : List (ClauseTree Component × (Unit → Option (List SourceNominalMember)))) =>
    let current : ClauseTree Component := RoseTree.node label (children.map Prod.fst)
    let members : Unit → Option (List SourceNominalMember) := fun _ => do
      let direct := (sourceBindingOf ⟨[]⟩ label).filter (fun binding =>
        binding.value.isSome || binding.referent.isSome || binding.meaning.isSome)
      if let some binding := direct then
        guard (label.cat.conditionInput.isNone || binding.value.isSome && label.cat.conditionObject == binding.value)
        return [⟨⟨[]⟩, ⟨[]⟩, some binding, [], NominalResolution.when (!children.isEmpty), []⟩]
      guard (label.cat.conditionInput.isNone && label.cat.objectBindings.isEmpty &&
        label.cat.objectReferent.isNone)
      if children.isEmpty then
        guard (label.cat.payloads.isEmpty &&
          (label.cat.isNominalConstituent || [some (.lex .VERB), some (.lex .ADJ), some (.lex .ADV)].contains label.cat.linguistic))
        return [⟨⟨[]⟩, ⟨[]⟩, none, [], .complete, []⟩]
      -- An adpositional nominal modifier retains the actual complement
      -- head and its facets; grammar-only adpositions/particles do not
      -- acquire identities. A separately interpreted marker cannot be
      -- discarded by this nominal projection.
      if label.cat.linguistic == some (.lex .ADP) then
        let projection ← current.adpositionalProjection? .obl
        guard (children.zipIdx.all fun ((child,_),index) =>
          index == projection.complementIndex ||
          (child.children.isEmpty && child.value.cat.payloads.isEmpty &&
            child.value.cat.fields.isEmpty && child.value.cat.objectReferent.isNone))
        let some (_, values) := children[projection.complementIndex]? | none
        let members ← values ()
        return members.map (·.rebase ⟨[projection.complementIndex]⟩)
      if current.children.any (·.value.cat.dependency == some .conj) then
        let view ← current.layout.tree? (current.components.map (·.text))
        let layout ← Tree.coordinationLayout? view
        let groups ← layout.members.mapM fun index => do
          let some (_, values) := children[index]? | none
          let frames ← values ()
          let origin : GornAddress := ⟨[index]⟩
          return frames.map fun frame =>
            let rebased := frame.rebase origin
            match label.cat.conditionGrouping with
            | none => rebased
            | some operation =>
              { rebased with choiceScopes :=
                ⟨⟨[]⟩, operation, origin⟩ :: rebased.choiceScopes }
        return ← current.distributeNominalModifiers? children groups.flatten (layout.shared.map Prod.fst)
      -- An explicit coordinator without a valid coordinated member is
      -- not an independently selected single head. Reject the broken group
      -- before considering the local-head projection.
      guard (!current.children.any (fun child =>
        child.value.cat.linguistic == some (.lex .CCONJ)))
      let some (headIndex, _) := current.uniqueSourceChild? (fun child =>
        child.value.cat.dependency.isNone &&
          (child.value.cat.isNominalConstituent ||
            (current.value.cat.isNominalConstituent && child.value.cat.isTypedNumericHead) ||
            [some (.lex .VERB), some (.lex .ADJ), some (.lex .ADV)].contains child.value.cat.linguistic ||
            (child.value.cat.linguistic == some (.lex .AUX) && !child.value.cat.objectBindings.isEmpty)) &&
          (match child.value with | .phrase _ .adjunction => false | _ => true)) | none
      let some (headNode, headValues) := children[headIndex]? | none
      let heads : List SourceNominalMember ← match (sourceBindingOf ⟨[headIndex]⟩ headNode.value).filter
          (fun binding => binding.value.isSome || binding.referent.isSome || binding.meaning.isSome) with
        | some binding => some [⟨⟨[headIndex]⟩, ⟨[headIndex]⟩, some binding, [], NominalResolution.when (!headNode.children.isEmpty), []⟩]
        | none => do
          let values ← headValues ()
          pure (values.map (·.rebase ⟨[headIndex]⟩))
      if heads.length > 1 then
        let modifiers := children.zipIdx.filterMap fun ((child, _), index) =>
          if index == headIndex || (ClauseTree.nominalScopeMarker? child).isSome ||
            (current.value.cat.dependency == some .appos && child.isNominalAppositionMarker) ||
            (child.children.isEmpty && child.value.cat.payloads.isEmpty &&
              child.value.cat.fields.isEmpty &&
              [some (.lex .PART), some (.lex .PUNCT)].contains child.value.cat.linguistic) then
            none else some index
        -- The unique unmarked head projection selected above owns every
        -- nested member. Its typed scope marker applies at this outer
        -- nominal, not at an independently selected descendant.
        let markers := children.zipIdx.filterMap fun ((child, _), index) => do
          let binding ← child.nominalScopeMarker?
          let source : GornAddress := ⟨[index]⟩
          return binding.rebase source
        let heads := heads.map fun head =>
          { head with attachments := (head.attachments ++ head.scopeMarkerEdges markers).eraseDups }
        return ← current.distributeNominalModifiers? children heads modifiers
      let [head] := heads | none
      let mut attachments := head.attachments
      let mut resolution := head.resolution
      for ((child, facets), index) in children.zipIdx do
        if index == headIndex || (current.value.cat.dependency == some .appos &&
            child.isNominalAppositionMarker) then continue
        let meaning := (sourceBindingOf ⟨[index]⟩ child.value).filter (·.meaning.isSome)
        let appositive := child.value.cat.dependency == some .appos
        -- A genuine interpreted case marker retains its attachment to
        -- the nominal governor. Do not invent an object for an unbound
        -- particle, and do not repeat the adpositional traversal.
        let typedCase := child.value.cat.dependency == some .case &&
          meaning.isSome && child.children.isEmpty &&
          child.value.cat.objectBindings.isEmpty && child.value.cat.objectReferent.isNone
        let modifier := nominalModifierRole child.value.cat.dependency || typedCase
        let scopeMarker := ClauseTree.nominalScopeMarker? child
        let determiner := child.value.cat.dependency == some .det || scopeMarker.isSome
        let onlyMeaning := child.children.isEmpty && meaning.isSome &&
          child.value.cat.objectBindings.isEmpty && child.value.cat.objectReferent.isNone
        let predicative := child.nominalPredication
        if predicative then
          let some role := child.value.cat.dependency | none
          resolution := resolution.merge (NominalResolution.when child.value.cat.conditionInput.isSome .relative)
          attachments := attachments ++ [⟨⟨[index]⟩, role, head.headSource,
            head.headBinding, some (.predication meaning), none, []⟩]
        else if (modifier || appositive) && !onlyMeaning then
          let some role := child.value.cat.dependency | none
          match facets () with
          | some values =>
            attachments := attachments ++ attachNominalMembersAt head ⟨[index]⟩ role values
            resolution := values.foldl (fun (acc : NominalResolution) value => acc.merge value.resolution) resolution
          | none =>
            attachments := attachments ++ [⟨⟨[index]⟩, role, head.headSource,
              head.headBinding, none, (if appositive then some ⟨[index]⟩ else none), []⟩]
            resolution := .unresolved
        else if !determiner && !modifier then
          -- A malformed dependent cannot qualify the head, but an
          -- independently selected unique head is not erased by it.
          let competing := child.value.cat.dependency.any (fun role =>
            [UD.DepRel.nsubj, .csubj, .obj, .iobj, .obl, .ccomp, .xcomp, .advcl, .conj].contains role) ||
              child.subtrees.any (fun item => !item.value.cat.objectBindings.isEmpty ||
                item.value.cat.objectReferent.isSome)
          resolution := resolution.merge (NominalResolution.when competing)
        if (modifier || determiner) && !predicative then
          if let some binding := meaning then
            let role ← match child.value.cat.dependency with
              | some role => some role
              | none => if scopeMarker.isSome then some .det else none
            let edge : SourceNominalEdge := ⟨⟨[index]⟩, role, head.headSource,
              head.headBinding, some (.bound binding), none, []⟩
            unless attachments.contains edge do attachments := attachments ++ [edge]
      let member : SourceNominalMember := ⟨⟨[]⟩, head.headSource, head.headBinding, attachments, resolution, head.choiceScopes⟩
      guard member.uniqueIdentities
      return [member]
    (current, members)).2 ()

/-- A checked nonlocal apposition keeps the actual selected source
coordinates and independent reading. It is not a legal object alias. -/
structure ResolvedConfirmedApposition where
  anchor : GornAddress
  supplement : GornAddress
  reading : CnLaw.Interpretation.AppositionReading

/-- Restrict nonlocal specification to a real argument of the same
immediate predicate projection. A direct argument or its checked
adpositional complement can be specified; another clause, a nested
modifier or a competing predicate cannot donate an apposition. -/
private def ClauseTree.confirmedAppositionArgument? (tree : ClauseTree Component)
    (anchor supplement : GornAddress) : Bool := Id.run do
  unless supplement.depth > 0 do return false
  let scope := supplement.take (supplement.depth - 1)
  let some predicate := tree.subtreeAt scope | return false
  unless [some .S, some (.lex .VERB), some (.lex .ADJ)].contains predicate.value.cat.linguistic do
    return false
  -- This pilot owns one immediate lexical predicate projection. A group
  -- with several unmarked lexical heads cannot silently supply ownership.
  let heads := predicate.children.filter fun child =>
    child.children.isEmpty && child.value.cat.dependency.isNone &&
      [some (.lex .VERB), some (.lex .ADJ)].contains child.value.cat.linguistic
  unless heads.length == 1 do return false
  unless anchor.depth > scope.depth && anchor.take scope.depth == scope do return false
  let branch := anchor.take (scope.depth + 1)
  unless branch != supplement do return false
  let some actual := tree.subtreeAt anchor | return false
  unless actual.value.cat.isNominalConstituent do return false
  if anchor == branch then
    return [some .nsubj, some .obj, some .iobj, some .obl].contains actual.value.cat.dependency
  unless anchor.depth == scope.depth + 2 do return false
  let some adposition := tree.subtreeAt branch | return false
  unless adposition.value.cat.dependency == some .obl &&
    adposition.value.cat.linguistic == some (.lex .ADP) do return false
  let some projected := ClauseTree.adpositionalProjection? adposition .obl | return false
  return anchor == branch * ⟨[projected.complementIndex]⟩ &&
    actual.value.cat.dependency == some .obl

/-- Resolve the marked anchor only. Ordinary nominative queries take the
fast path without walking the sentence. A marked source cannot select an
ambiguous endpoint, claim a supplement twice, or create a cycle. -/
def ClauseTree.confirmedAppositionAt? (tree : ClauseTree Component) (anchor : GornAddress) :
    Option (Option ResolvedConfirmedApposition) := do
  let some (actual : ClauseTree Component) := tree.subtreeAt anchor | none
  let some link := actual.value.cat.note.bind (·.confirmedApposition) | return none
  let occurrences := sourceOccurrences tree
  let (target, _) ← resolveSourceEndpoint? occurrences link.supplement
  let some (supplement : ClauseTree Component) := tree.subtreeAt target | none
  guard (target != anchor && supplement.value.cat.dependency == some .appos &&
    supplement.value.cat.isNominalConstituent)
  guard (tree.confirmedAppositionArgument? anchor target)
  guard ((tree.enclosingClauseAt? anchor).isSome &&
    tree.enclosingClauseAt? anchor == tree.enclosingClauseAt? target)
  guard (supplement.subtrees.all (fun node =>
    (node.value.cat.note.bind (·.confirmedApposition)).isNone))
  let claims := occurrences.filter fun (_, _, label) =>
    (label.cat.note.bind (·.confirmedApposition)).any fun other =>
      (resolveSourceEndpoint? occurrences other.supplement).any (fun endpoint => endpoint.1 == target)
  guard ((claims.map (·.1)) == [anchor])
  let readings := supplement.children.filterMap ClauseTree.nominalAppositionMarker?
  guard (readings.isEmpty || (readings.length == 1 &&
    readings.all (fun marker => marker.meaning == some (.appositionReading link.reading))))
  return some ⟨anchor, target, link.reading⟩

/-- The shared located nominal reader gives both argument generation and
named queries the same edges. A confirmed apposition uses the same
attachment/rebase implementation as an adjacent nominal apposition. -/
def ClauseTree.locatedNominalMembers? (tree : ClauseTree Component) (source : GornAddress)
    (condition : Option Lean.Name := none) : Option (List SourceNominalMember) := do
  let some (actual : ClauseTree Component) := tree.subtreeAt source | none
  -- A link on a lexical child is not a link on this nominal argument.
  -- Do not silently drop a malformed direct child marker.
  guard (!(actual.children.any (fun child => child.children.isEmpty &&
    (child.value.cat.note.bind (·.confirmedApposition)).isSome)))
  let selected := if condition.isSome && actual.value.cat.conditionInput == condition then
      ClauseTree.annotate (fun category => { category with conditionInput := none }) actual
    else actual
  let members ← ClauseTree.nominalMembersWithAttachments selected
  guard (!members.isEmpty)
  let members := members.map (·.rebase source)
  let link ← tree.confirmedAppositionAt? source
  let some link := link | return members
  let [head] := members | none
  guard (head.resolution == .complete && head.headBinding.isSome)
  let some (supplement : ClauseTree Component) := tree.subtreeAt link.supplement | none
  let supplements ← ClauseTree.nominalMembersWithAttachments supplement
  guard (!supplements.isEmpty && supplements.all (fun member =>
    member.resolution == .complete && member.headBinding.isSome))
  let attached := head.attachments ++ attachNominalMembersAt head link.supplement .appos supplements
  let result := { head with attachments := attached }
  guard result.uniqueIdentities
  return [result]

/-- The stricter concrete-object view is a projection of the same structure. -/
def ClauseTree.nominalFrames (part : ClauseTree Component) : Option (List SourceNominalFrame) := do
  let members ← part.nominalMembersWithAttachments
  members.mapM SourceNominalMember.frame?

private def ClauseTree.localNominalFrame? (part : ClauseTree Component) : Option SourceNominalFrame := do
  let [frame] ← part.nominalFrames | none
  return frame

private def ClauseTree.nominalModifierBindings (part : ClauseTree Component) :
    Option (List (SourceBinding ObjectId)) := do
  let frame ← part.localNominalFrame?
  return frame.headBinding :: frame.modifierBindings

/-- A qualified nominal used as a grammatical object rather than a
condition input. Its head and modifiers are resolved by the same
typed local traversal. -/
def ClauseTree.nominalWithQualifiers? (node : ClauseTree Component) :
    Option (ObjectId × List ObjectId) := do
  guard (node.value.cat.isNominalConstituent)
  let head :: modifiers ← ClauseTree.nominalModifierBindings node | none
  return (head.value, modifiers.map (·.value))

/-- Resolve the actual named constituent, never its copied result
or an independently supplied matching identifier. -/
def ClauseTree.nominalMembersFor? (tree : ClauseTree Component) (key : Lean.Name) :
    Option (List SourceNominalMember) := do
  let some (source, part) := tree.fieldOccurrence? key | none
  guard (part.value.cat.isNominalConstituent)
  tree.locatedNominalMembers? source (some key)

/-- Read a uniquely named structural endpoint using the same located nominal
member projection as typed fields. A structural anchor need not manufacture
an aggregate model merely to make its actual members queryable. -/
def ClauseTree.nominalMembersAtSyntaxRef? (tree : ClauseTree Component) (ref : Lean.Name) :
    Option (List SourceNominalMember) := do
  let (source, _) ← resolveSourceEndpoint? (sourceOccurrences tree) ref
  let some (part : ClauseTree Component) := tree.subtreeAt source | none
  guard part.value.cat.isNominalConstituent
  tree.locatedNominalMembers? source

/-- The concrete object view projects the same actual nominal occurrence. -/
def ClauseTree.nominalFramesFor? (tree : ClauseTree Component) (key : Lean.Name) :
    Option (List SourceNominalFrame) := do
  let members ← tree.nominalMembersFor? key
  members.mapM (·.frame?)

/-- Singular projection of the same constituent and occurrence resolver. -/
def ClauseTree.nominalFrameFor? (tree : ClauseTree Component) (key : Lean.Name) :
    Option SourceNominalFrame := do
  let [frame] ← tree.nominalFramesFor? key | none
  return frame

def ClauseTree.nominalFrame (tree : ClauseTree Component) (key : Lean.Name)
    (valid : (tree.nominalFrameFor? key).isSome = true) : SourceNominalFrame :=
  (tree.nominalFrameFor? key).get valid

/-- A typed semantic projection of the same actual nominal frame. The
caller chooses an independent legal interpretation by the result type;
no positional author tuple or second grammatical resolver is needed. -/
class NominalProjection (Value : Type) where
  project : List SourceNominalMember → Option Value

instance : NominalProjection SourceNominalFrame where
  project frames := do
    let [member] := frames | none
    member.frame?

instance : NominalProjection SourceNominalMember where
  project members := do
    let [member] := members | none
    guard (member.resolution != .unresolved && member.headBinding.isSome)
    return member

/-- Project each actual nominal member, not the spelling or position of its
fields. Reuse the same scalar interpretation and reject partial projections. -/
instance [NominalProjection Value] : NominalProjection (List Value) where
  project frames := do
    guard (!frames.isEmpty)
    frames.mapM fun frame => NominalProjection.project (Value := Value) [frame]

/-- An explicitly requested property attribution can be projected from
one unambiguous actual qualification. A named possessor and a requested
adjectival or compound property have opposite operand roles. Other structures
do not become properties by default; a bare compound asserts no legal property. -/
instance : NominalProjection (Objects.PropertyAttribution ObjectId ObjectId) where
  project frames := do
    let [member] := frames | none
    let frame ← member.frame?
    guard (frame.ordinaryAttachments.length == 1 && frame.meanings.isEmpty)
    let [edge] := frame.directQualifications | none
    match edge.role with
    | .nmod => some ⟨edge.modifier.value, edge.governed.value⟩
    | .amod | .compound => some ⟨edge.governed.value, edge.modifier.value⟩
    | _ => none

def ClauseTree.nominalProjectFor? (tree : ClauseTree Component) (key : Lean.Name)
    [NominalProjection Value] : Option Value :=
  (tree.nominalMembersFor? key).bind NominalProjection.project

def ClauseTree.nominalProject (tree : ClauseTree Component) (key : Lean.Name)
    [NominalProjection Value] (valid : (tree.nominalProjectFor? (Value := Value) key).isSome = true) : Value :=
  (tree.nominalProjectFor? key).get valid

/-- A provision-qualified head has one direct nominal modifier. Its actual
typed compound and head are the instrument and provision respectively.
An unsupported or ambiguous modifier is not evidence of legal scope. -/
private def ClauseTree.provisionContext? (tree : ClauseTree Component)
    (path : GornAddress) : Option (ObjectId × ObjectId) := do
  guard (!path.toList.isEmpty)
  let some parent := tree.subtreeAt ⟨path.toList.dropLast⟩ | none
  let [(modifier, index)] := parent.children.zipIdx.filter (fun (node, _) =>
    node.value.cat.dependency == some .nmod) | none
  let frame ← ClauseTree.localNominalFrame? modifier
  let origin : GornAddress := ⟨path.toList.dropLast ++ [index]⟩
  Observation.ProvisionReference.operands (frame.rebase origin)

/-- The case provider's contract uses the actual enclosing grammatical
role and its bound objects. No source name is chosen by the author or the
caller. An ordinary adjective or unmatched adverb does not implement this
particular provision-scope contract. -/
private def ClauseTree.scopedPredicateReader (source : ClauseTree Component) (key : Lean.Name) :
    Option (ScopedPredicateEvidence → FactStatus) := do
  let (path, object) ← source.conditionObjectAt? key
  let _ ← source.enclosingClauseAt? path
  match source.conditionAttachment? key [.nsubj, .csubj, .advmod] with
  | some (role, address) =>
    if role == .nsubj || role == .csubj then
      source.checkConditionArgument? key role address
      return fun facts => facts.subject object
    else
      let (law, provision) ← source.provisionContext? path
      return fun facts => facts.provision law provision object
  | none =>
    let some node := source.subtreeAt path | none
    guard (node.value.cat.linguistic == some (.lex .VERB))
    return fun facts => facts.action object

instance : ConditionEvidence ScopedPredicateEvidence (ObjectId → FactStatus) where
  reader source _ key := source.scopedPredicateReader key
  input source _ observations _ := source.objectObservationInput observations

/-- Read evidence for a member of the selected source binding. The caller
supplies the meaning of absence, since some source lists leave cases open. -/
def Observation.onMember [BEq Member] (members : List Member) (requested : Member)
    (read : Member → FactStatus) (outside : FactStatus := .negated) : FactStatus :=
  if members.contains requested then read requested else outside

/-- Evidence belongs to its recorded witness. The case may supply a
domain-specific identity relation; a different or missing witness cannot
decide the requested fact. -/
def Observation.forWitness (same : Key → Key → Bool) (requested : Key)
    (evidence : Option (Key × FactStatus)) : FactStatus :=
  (evidence.filter (fun report => same requested report.1)).elim .undetermined Prod.snd

/-- Emit the selected effect only for established applicability. -/
def Observation.whenEstablished (status : FactStatus) (effect : Effect) : Option Effect :=
  if status == .established then some effect else none

/-- The query exposes applicability and the effect, when established. -/
abbrev Observation.OutcomeQuery (Context Evidence Effect : Type) :=
  Context → Evidence → FactStatus × Option Effect

/-- Keep applicability visible even when no effect has been established. -/
def Observation.conclusion (status : FactStatus) (effect : Effect) : FactStatus × Option Effect :=
  (status, Observation.whenEstablished status effect)

/-- The selected rule supplies both its scope members and applicability.
A request outside a closed scope cannot be established by case evidence.
Keep the rule application transparent to the authoring dependency check. -/
abbrev Observation.ruleOnMember [BEq Member] (rule : RulePair.Rule Facts Effect FactStatus)
    (members : Effect → List Member) (requested : Member)
    (facts : Member → Facts) : FactStatus :=
  Observation.onMember (members rule.effect) requested (fun member => rule.activeStatus (facts member))

/-- A closed right or duty may cover a source-derived member and ask for
one separately observed qualification. -/
abbrev Observation.MemberQualification := ObjectId → FactStatus → (ObjectId → FactStatus) → FactStatus

abbrev Observation.qualifiedMember (rule : RulePair.Rule (FactStatus × FactStatus) Effect FactStatus)
    (members : Effect → List ObjectId) (qualification : ObjectId) : Observation.MemberQualification :=
  fun requested scope evidence =>
    Observation.ruleOnMember rule members requested
      (fun _ => (scope, Observation.read qualification evidence))

/-- Check case evidence supplied for one source-bound scope. -/
abbrev Observation.ScopeEvidence (Scope : Type) := Scope → (ObjectId → FactStatus) → FactStatus

/-- Identify a complete source-ordered pair. A caller may distinguish
absence of the bound pair from unresolved evidence of a valid pair. -/
def Observation.orderedPair? (members : List Member) : Option (Member × Member) :=
  match members with
  | [first, second] => some (first, second)
  | _ => none

/-- A malformed source pair leaves the assessment unknown. -/
abbrev Observation.withOrderedPair (members : List Member) (evaluate : Member → Member → FactStatus) : FactStatus :=
  ((Observation.orderedPair? members).map (Function.uncurry evaluate)).getD .undetermined

/-- Resolve an operand by one source binding. A second occurrence of the
same key is ambiguous even if both occurrences name the same operand. -/
def Observation.readBinding [BEq Key] (bindings : List (Key × Operand)) (requested : Key)
    (observe : Operand → FactStatus) : FactStatus :=
  match bindings.filter (fun entry => entry.1 == requested) with
  | [(_, operand)] => observe operand
  | _ => .undetermined

/-- Resolve each compiled action at its actual occurrence, then read the
overt subject of the clause owning that occurrence. Missing or ambiguous
structure is a compilation error, not a missing fact about the individual.
The returned keys and participants come from the same realized tree. -/
def ClauseTree.conditionActors (tree : ClauseTree Component) :
    Except ConditionError (List (Lean.Name × (ObjectId × Objects.ObjectRef))) := do
  let plan ← tree.compileBoundConditions (Facts := ObjectId → FactStatus)
  plan.inputs.mapM fun key => do
    return (key, ← tree.conditionActorAt key)

/-- Read a complete pair by the keys that bind its two facts to the rule.
Source order can vary; missing, unrelated or duplicate keys leave the
assessment unknown. -/
def Observation.withNamedPair [BEq Key] (members : List Member) (key : Member → Key)
    (first second : Key) (evaluate : Member → Member → FactStatus) : FactStatus :=
  Observation.withOrderedPair members fun left right =>
    if first == second then .undetermined
    else if key left == first && key right == second then evaluate left right
    else if key right == first && key left == second then evaluate right left
    else .undetermined


/-- Intersect the caller's scope with the party stipulated by the source. -/
def Observation.partyScope (scope : FactStatus) (stipulated actual : ObjectId) : FactStatus :=
  scope.and (FactStatus.ofBool (actual == stipulated))

/-- Query one generated object-addressed predicate with the same validated
condition plan. The first scope is the authority/party check, independent
of the three case providers. No rule slots or node keys are authored. -/
def ClauseTree.scopedPredicateQuery (tree : ClauseTree Component) (model : LegalModel Model)
    (field : LegalModel.ClauseField Model
      (RulePair.Rule (FactStatus × (ObjectId → FactStatus)) Effect FactStatus))
    (authority : ObjectId)
    (_valid : (tree.matchesReading model.reading &&
      (tree.prepareConditions
        (inferInstance : ConditionEvidence ScopedPredicateEvidence (ObjectId → FactStatus))
        (sourceNode field.name)).toOption.isSome) = true := by decide +kernel) :
    ObjectId → FactStatus → (ObjectId → FactStatus) →
      (ObjectId → ObjectId → ObjectId → FactStatus) → (ObjectId → FactStatus) → FactStatus :=
  fun actual force belongs covers conduct =>
    (tree.queryRule model field (Observation.partyScope force authority actual)
      (⟨belongs, covers, conduct⟩ : ScopedPredicateEvidence)
      (agreement := none)).toOption.map (·.status) |>.getD .undetermined


/-- Assess a rule for one classified subject and qualify its effect using
the same applicability. Qualification evidence is independent of the rule. -/
def Observation.assessQualification (rule : RulePair.Rule (FactStatus × FactStatus) Effect FactStatus)
    (subject : ObjectId × ObjectId) (plan : CompiledCondition Facts)
    (observe : FactStatus → Evidence → Context → Facts) (scope : FactStatus)
    (classify : ObjectId → ObjectId → FactStatus) (evidence : Evidence)
    (context : Context) : FactStatus × FactStatus :=
  let applies := rule.activeStatus (scope, Observation.read subject classify)
  (applies, applies.and (plan.evaluate (observe applies evidence context)))

/-- Check the source-ordered alternatives for a linked classification.
The queried object and the authority of the link stay fixed across alternatives. -/
def Observation.linkedClass (members : List ObjectId) (authority : ObjectId)
    (refines : ObjectId → ObjectId → ObjectId → FactStatus) (object : ObjectId) : FactStatus :=
  FactStatus.any (members.map fun member => Observation.read (object, member, authority) refines)

/-- The case may supply assessed qualifications for particular bound classes.
Keep the original reader for every other class. -/
def Observation.refineClasses (classify : ObjectId → ObjectId → FactStatus)
    (refinements : List (ObjectId × (ObjectId → FactStatus)))
    (object category : ObjectId) : FactStatus :=
  match refinements.lookup category with
  | some assess => assess object
  | none => classify object category

/-- An eligible class can require several source facets of the same object. -/
def Observation.allClasses (classes : List ObjectId)
    (classify : ObjectId → ObjectId → FactStatus) (object : ObjectId) : FactStatus :=
  FactStatus.all (classes.map (classify object))

/-- Read each member against its own evidence path and one shared scope.
The binding supplies the reported key and the ordered operands of the evidence. -/
def Observation.forMembers [Observation Args Reader]
    (scope : FactStatus) (members : List Member) (bind : Member → Key × Args)
    (evidence : Reader) : List (Key × FactStatus) :=
  members.map fun member =>
    let (key, args) := bind member
    (key, scope.and (Observation.read args evidence))

/-- A case observation is still one actual source occurrence. A collection
slot records the source path of its owning grouped input; read the actual
members from the selected source rather than recovering a typed argument
from an arbitrary prefix of a flat list. -/
structure ObservedConditionMember where
  key : Lean.Name
  status : FactStatus
  object : Option ObjectId
  deriving BEq

inductive ObservedConditionSlot where
  | fact (member : ObservedConditionMember)
  | collection (source : GornAddress) (members : List ObservedConditionMember)
  deriving BEq

private def ObservedConditionSlot.members : ObservedConditionSlot → List ObservedConditionMember
  | .fact member => [member]
  | .collection _ members => members

/-- The actual ordered source operand geometry, independent of case status. -/
abbrev ConditionOperandGeometry := Lean.Name × Option ObjectId × List GornAddress

/-- Resolve the source's collections and operands once per case. -/
def ClauseTree.observedConditionGeometry? (source : ClauseTree Component)
    (subject : Option (GornAddress × SharedConditionSubject)) :
    Option (List GornAddress × List ConditionOperandGeometry) := do
  -- Once per case, actual source geometry and condition bindings. Subsequent
  -- typed projections consume this one plan without another tree traversal.
  let nodes := source.positionedSubtrees
  let collections : List GornAddress ← (nodes.filter (·.2.value.cat.conditionCollection)).mapM fun (path, node) => do
    guard node.value.cat.conditionGrouping.isSome
    return path
  -- The selected rule already certified its actual shared subject.
  -- Its complete observations form one object-addressed input, even
  -- when the author did not name a nominal collection. Local slots
  -- continue to use the existing collection geometry independently.
  let shared := subject.map Prod.fst
  let selected : Option (List GornAddress) := match shared with
    | none => pure collections
    | some owner => do
      let some part := source.subtreeAt owner | none
      guard (part.value.cat.dependency == some .nsubj ||
        part.value.cat.dependency == some .csubj)
      return owner :: collections.filter (fun path =>
        !(path.depth ≥ owner.depth && path.take owner.depth == owner))
  let collections ← selected
  let operands := nodes.filterMap fun (path, node) => do
    let key ← node.value.cat.conditionInput
    guard (node.value.terminal?.isSome || node.value.cat.fields.contains key)
    let parents := collections.filter (fun group =>
      (path.depth > group.depth || shared == some group && path == group) &&
        path.take group.depth == group)
    return (key, node.value.cat.conditionObject, parents)
  return (collections, operands)

/-- The actual distinct-key index used by the case decoder. -/
private def insertConditionOperand
    (index : Std.HashMap Lean.Name (List (Option ObjectId × List GornAddress)))
    (operand : ConditionOperandGeometry) :=
  index.insert operand.1 ((operand.2.1, operand.2.2) :: (index[operand.1]?.getD []))

def conditionOperandIndex (operands : List ConditionOperandGeometry) :
    Std.HashMap Lean.Name (List (Option ObjectId × List GornAddress)) :=
  operands.foldl insertConditionOperand {}

/-- Proof specification of the same hash index. Lookup correctness does not
require reducing its opaque hash implementation. -/
private theorem conditionOperandIndex_fold_lookup (operands : List ConditionOperandGeometry)
    (index : Std.HashMap Lean.Name (List (Option ObjectId × List GornAddress)))
    (key : Lean.Name) :
    ((operands.foldl insertConditionOperand index)[key]?).getD [] =
      (operands.filterMap fun operand =>
        if operand.1 == key then some (operand.2.1, operand.2.2) else none).reverse ++
      (index[key]?.getD []) := by
  induction operands generalizing index with
  | nil => rfl
  | cons first rest ih =>
    rw [List.foldl_cons, ih]
    simp only [insertConditionOperand, Std.HashMap.getElem?_insert, List.filterMap_cons]
    by_cases h : first.1 == key <;> simp_all [List.reverse_cons, List.append_assoc]

theorem conditionOperandIndex_lookup (operands : List ConditionOperandGeometry) (key : Lean.Name) :
    ((conditionOperandIndex operands)[key]?).getD [] =
      (operands.filterMap fun operand =>
        if operand.1 == key then some (operand.2.1, operand.2.2) else none).reverse := by
  rw [conditionOperandIndex, conditionOperandIndex_fold_lookup]
  simp

/-- A resolved source slot before attaching the caller's case observation. -/
structure ObservedConditionBinding where
  key : Lean.Name
  object : Option ObjectId
  group : Option GornAddress
  deriving Repr, DecidableEq

/-- Validate actual ordered source geometry, not the caller's statuses.
Duplicate, missing, partial and reordered source bindings remain errors. -/
def resolveConditionGeometry (geometry : List GornAddress × List ConditionOperandGeometry)
    (observations : List (Lean.Name × Payload)) : Option (List (ObservedConditionBinding × Payload)) := do
  guard ((observations.map Prod.fst).eraseDups.length == observations.length)
  let (collections, operands) := geometry
  let indexed := conditionOperandIndex operands
  let entries ← observations.mapM fun (key, payload) => do
    let [(object, parents)] := indexed[key]?.getD [] | none
    guard (parents.length ≤ 1)
    return ((⟨key, object, parents.head?⟩ : ObservedConditionBinding), payload)
  -- A partial group, or a reordered group whose identities happen to agree,
  -- cannot be used as an object-addressed input to a different rule.
  for path in collections do
    let actual := entries.filterMap fun (binding, _) => if binding.group == some path then some binding.key else none
    unless actual.isEmpty do
      let expected := operands.filterMap fun (key, _, parents) => if parents.contains path then some key else none
      guard (expected == actual && actual.eraseDups.length == actual.length)
  return entries

/-- No caller payload can repair repeated observation identities. -/
theorem resolveConditionGeometry_duplicate (geometry : List GornAddress × List ConditionOperandGeometry)
    (observations : List (Lean.Name × Payload))
    (duplicate : ((observations.map Prod.fst).eraseDups.length == observations.length) = false) :
    resolveConditionGeometry geometry observations = none := by
  simp [resolveConditionGeometry, duplicate]

/-- A missing actual source key cannot become an unknown observation. -/
theorem resolveConditionGeometry_missing (geometry : List GornAddress × List ConditionOperandGeometry)
    (key : Lean.Name) (payload : Payload)
    (missing : (geometry.2.filterMap fun operand =>
      if operand.1 == key then some (operand.2.1, operand.2.2) else none).reverse = []) :
    resolveConditionGeometry geometry [(key, payload)] = none := by
  rcases geometry with ⟨collections, operands⟩
  have lookup : ((conditionOperandIndex operands)[key]?).getD [] = [] :=
    (conditionOperandIndex_lookup operands key).trans missing
  simp [resolveConditionGeometry, lookup]

/-- Bind actual caller observations after source geometry is authenticated.
The status does not select a source node or repair an invalid source. -/
def observedConditionSlotsOfBindings (bindings : List (ObservedConditionBinding × FactStatus))
    : Option (List ObservedConditionSlot) := do
  let mut result : List ObservedConditionSlot := []
  for (binding, status) in bindings do
    let member : ObservedConditionMember := ⟨binding.key,status,binding.object⟩
    let owner := binding.group
    match owner with
    | none => result := .fact member :: result
    | some path =>
      match result with
      | .collection prior members :: tail =>
        if prior == path then result := .collection path (member :: members) :: tail
        else result := .collection path [member] :: result
      | _ => result := .collection path [member] :: result
  let groups := result.filterMap fun slot => match slot with
    | .collection path _ => some path
    | _ => none
  guard (groups.eraseDups.length == groups.length)
  return result.reverse.map fun slot => match slot with
    | .collection path members => .collection path members.reverse
    | .fact member => .fact member

private def ClauseTree.observedConditionSlots? (source : ClauseTree Component)
    (observations : List (Lean.Name × FactStatus))
    (subject : Option (GornAddress × SharedConditionSubject)) : Option (List ObservedConditionSlot) := do
  let geometry ← source.observedConditionGeometry? subject
  let bindings ← resolveConditionGeometry geometry observations
  observedConditionSlotsOfBindings bindings

private def ObservedConditionMember.objectEvidence? (members : List ObservedConditionMember) :
    Option (ObjectId → FactStatus) := do
  let bindings ← members.mapM fun member => do
    let object ← member.object
    return (object,member.status)
  guard ((bindings.map Prod.fst).eraseDups.length == bindings.length)
  return fun object => (bindings.lookup object).getD .undetermined

class ObservedConditionInput (Input : Type) where
  /-- Internal traversal mode, never a case observation. At the top level
  one object-addressed function can observe the complete plan; inside a
  typed product it denotes one actual native collection slot. -/
  fromSlots : (productSlot : Bool) → List ObservedConditionSlot → Option Input

def ObservedConditionInput.fromObservations [ObservedConditionInput Input]
    (source : ClauseTree Component) (observations : List (Lean.Name × FactStatus))
    (subject : Option (GornAddress × SharedConditionSubject) := none) : Option Input := do
  let slots ← source.observedConditionSlots? observations subject
  ObservedConditionInput.fromSlots false slots

/-- An evidence proof may certify source geometry independently of statuses.
The ordinary decoder still uses the same source validation and slot assembler. -/
theorem ObservedConditionInput.fromObservations_checked [ObservedConditionInput Input]
    (source : ClauseTree Component) (observations : List (Lean.Name × FactStatus))
    (subject : Option (GornAddress × SharedConditionSubject))
    (geometry : List GornAddress × List ConditionOperandGeometry)
    (bindings : List (ObservedConditionBinding × FactStatus))
    (resolved : source.observedConditionGeometry? subject = some geometry)
    (checked : resolveConditionGeometry geometry observations = some bindings) :
    ObservedConditionInput.fromObservations (Input := Input) source observations subject =
      (observedConditionSlotsOfBindings bindings).bind (ObservedConditionInput.fromSlots false) := by
  simp [ObservedConditionInput.fromObservations, ClauseTree.observedConditionSlots?, resolved, checked]


instance : ObservedConditionInput FactStatus where
  fromSlots _
    | [.fact member] => some member.status
    | _ => none

instance [ObservedConditionInput Rest] : ObservedConditionInput (FactStatus × Rest) where
  fromSlots _
    | .fact member :: rest => (member.status, ·) <$> ObservedConditionInput.fromSlots true rest
    | _ => none

instance : ObservedConditionInput (Lean.Name → FactStatus) where
  fromSlots _ slots := do
    let observations := (slots.flatMap ObservedConditionSlot.members).map fun member => (member.key,member.status)
    guard ((observations.map Prod.fst).eraseDups.length == observations.length)
    return fun name => (observations.lookup name).getD .undetermined

instance : ObservedConditionInput (ObjectId → FactStatus) where
  fromSlots productSlot slots :=
    if productSlot then
      match slots with
      | [.collection _ members] => ObservedConditionMember.objectEvidence? members
      | _ => none
    else ObservedConditionMember.objectEvidence? (slots.flatMap ObservedConditionSlot.members)

instance [ObservedConditionInput Rest] : ObservedConditionInput ((ObjectId → FactStatus) × Rest) where
  fromSlots _
    | .collection _ members :: rest => do
      let first ← ObservedConditionMember.objectEvidence? members
      let other ← ObservedConditionInput.fromSlots true rest
      return (first,other)
    | _ => none

/-- Identity-addressed observations adapt to the generated typed input
through exactly the source binding used by all other evidence providers. -/
instance [ObservedConditionInput Rest] :
    ConditionEvidence (ObjectId → FactStatus) (FactStatus × Rest) where
  reader := (inferInstance : ConditionEvidence (ObjectId → FactStatus)).reader
  input source _ observations subject := ObservedConditionInput.fromObservations source observations subject

instance : ConditionEvidence (ObjectId → FactStatus) (Lean.Name → FactStatus) where
  reader := (inferInstance : ConditionEvidence (ObjectId → FactStatus)).reader
  input source _ observations subject := ObservedConditionInput.fromObservations source observations subject

/-- Independent case observations. A paired source qualification uses
the related source operand, whereas a shared member qualification uses the
current conjunct. The readers do not select or name any source nodes. -/
private structure QualifiedMemberEvidence where
  perMember : ObjectId → ObjectId → FactStatus
  paired : Option (ObjectId → ObjectId → FactStatus) := none

@[instance_reducible]
private def ConditionEvidence.forQualifiedMember [ObservedConditionInput Input]
    (member : ObjectId) (paired : Bool) : ConditionEvidence.{u} QualifiedMemberEvidence Input where
  reader source category key := do
    let object ← category.conditionObject
    if paired then
      let bound ← (source.boundCondition key).toOption
      match bound.pairedObjects with
      | [] => return fun facts => facts.perMember object member
      | [related] => return fun facts => (facts.paired.map (fun read => read object related)).getD .undetermined
      | _ => none
    else return fun facts => facts.perMember object member
  input source _ observations subject := ObservedConditionInput.fromObservations source observations subject

/-- The positions come from the shared native coordination resolver, and
each member supplies its own object binding. The calling rule determines
whether repeated values are distinct legal occurrences. -/
private def ClauseTree.coordinationObjects (group : ClauseTree Component)
    (positions : List Nat) : Except ConditionError (List ObjectId) :=
  positions.mapM fun position => do
    let some member := group.children[position]? | throw .invalidScope
    let some (_, object) := member.value.cat.objectBinding | throw .invalidScope
    return object

/-- Read the semantic head of a realized nominal argument, not any
object mentioned inside a modifier. A directly bound nominal owns its value;
an otherwise unbound phrase must have exactly one actual nominal head. -/
def ClauseTree.nominalHeadSourceBinding? (node : ClauseTree Component) :
    Option (SourceBinding (Option ObjectId)) := do
  guard node.value.cat.isNominalConstituent
  let [member] ← node.nominalMembersWithAttachments | none
  member.headBinding

/-- The one actual source-head reader used by both indexed discovery and its
source certificate. Explicit local models, selected spans and alternate
interpretations are not default nominal exports. -/
private def ClauseTree.reusableNominalHead? (phrase : ClauseTree Component) :
    Option Lean.Name := do
  let category := phrase.value.cat
  guard (category.payloads.isEmpty && category.interpretationSources.isEmpty &&
    (category.note.bind (·.termStartsAt)).isNone)
  let head ← phrase.nominalHeadSourceBinding?
  guard (head.value.isSome || head.referent.isSome)
  return head.declaration

/-- Collect only actual declaring occurrences with their real source paths.
The existing rose-tree fold is the single traversal. Actual nodes are shared;
reverse paths allocate only one list cell per traversed edge and are converted
to source order only for marked phrases. -/
private def ClauseTree.nominalExportOccurrences (tree : ClauseTree Component) :
    List (List Nat × ClauseTree Component × List (Lean.Name × Bool)) :=
  let Entry := List Nat × ClauseTree Component × List (Lean.Name × Bool)
  let Reader := ClauseTree Component → List Nat → List Entry → List Entry
  let visit := tree.fold (β := Reader) fun label children phrase reversePath seen =>
    let declared := label.cat.terms.filterMap fun (id, owns, offers) =>
      if owns then some (id.declaration, offers.isEmpty) else none
    let seen := if declared.isEmpty then seen else (reversePath.reverse, phrase, declared) :: seen
    ((children.zip phrase.children).zipIdx).foldl
      (fun seen ((child, actual), index) => child actual (index :: reversePath) seen) seen
  visit tree [] []

private def insertUniqueNominalExport (index : Std.HashMap Lean.Name (Option Value))
    (entry : Lean.Name × Option Value) : Std.HashMap Lean.Name (Option Value) :=
  index.insert entry.1 (if index.contains entry.1 then none else entry.2)

private def nominalExportLookupStep (key : Lean.Name) (previous : Option (Option Value))
    (entry : Lean.Name × Option Value) : Option (Option Value) :=
  if entry.1 == key then some (if previous.isSome then none else entry.2) else previous

/-- A single generic lookup equation, independent of any article, source tree
or edition. A repeated declaration never revives a rejected entry. -/
private theorem insertUniqueNominalExport_lookup
    (index : Std.HashMap Lean.Name (Option Value)) (entry : Lean.Name × Option Value)
    (key : Lean.Name) :
    (insertUniqueNominalExport index entry)[key]? =
      nominalExportLookupStep key index[key]? entry := by
  simp only [insertUniqueNominalExport, nominalExportLookupStep,
    Std.HashMap.getElem?_insert, Std.HashMap.contains_eq_isSome_getElem?]
  by_cases h : entry.1 == key
  · have names := eq_of_beq h
    simp [h, names]
  · simp [h]

/-- The actual indexed fold agrees with the one-key accumulator. This is
proved once in the kernel, not re-proved by unfolding a large legal tree. -/
private theorem nominalExportIndex_lookup (entries : List (Lean.Name × Option Value))
    (index : Std.HashMap Lean.Name (Option Value)) (key : Lean.Name) :
    (entries.foldl insertUniqueNominalExport index)[key]? =
      entries.foldl (nominalExportLookupStep key) index[key]? := by
  induction entries generalizing index with
  | nil => rfl
  | cons entry remaining ih =>
    simp only [List.foldl_cons]
    rw [ih, insertUniqueNominalExport_lookup]

/-- Runtime discovery uses only actual declaring occurrences. The shared
head reader is called once per marked phrase; the generic lookup equation
above certifies the duplicate-sensitive index operation. -/
def ClauseTree.exportedNominalWitnesses (tree : ClauseTree Component)
    (terms : List Lean.Name) : List (Lean.Name × Option (List Nat × Lean.Name)) :=
  if terms.isEmpty then [] else
  let wanted := terms.foldl (fun (keys : Std.HashSet Lean.Name) key => keys.insert key) {}
  let entries := tree.nominalExportOccurrences.flatMap fun (path, phrase, declared) =>
    let selected := declared.filter (fun (key, _) => wanted.contains key)
    if selected.isEmpty then [] else
      let head := phrase.reusableNominalHead?
      selected.map fun (key, defaultReading) =>
        (key, if defaultReading then head.map (fun name => (path, name)) else none)
  let indexed := entries.foldl insertUniqueNominalExport {}
  terms.map fun term => (term, (indexed[term]?).join)

def ClauseTree.exportedNominalHeads (tree : ClauseTree Component) (terms : List Lean.Name) :
    List (Lean.Name × Option Lean.Name) :=
  (tree.exportedNominalWitnesses terms).map fun (term, head) =>
    (term, head.map Prod.snd)

/-- Recheck the exact source node addressed by the index witness. This
requires one local complete term declaration, its default reading and
the same semantic head geometry, not equal object identifiers. -/
def ClauseTree.exportedNominalHeadAt? (tree : ClauseTree Component)
    (path : List Nat) (term : Lean.Name) : Option Lean.Name := do
  let some (phrase : ClauseTree Component) := tree.subtreeAt ⟨path⟩ | none
  let [(_, _, offers)] := phrase.value.cat.terms.filter
    (fun (id, declares, _) => declares && id.declaration == term) | none
  let true := offers.isEmpty | none
  phrase.reusableNominalHead?

private abbrev NominalExportOccurrence (Component : Type _) :=
  Lean.Name × ClauseTree Component × Bool

/-- A certificate proves each proposed typed alias has exactly one actual
declaring occurrence and that occurrence's semantic head has the proposed
declaration. The sorted merge is a check of occurrence cardinality and local
head evidence, not a second model search or parser. -/
private def checkSortedNominalExports :
    List (NominalExportOccurrence Component) → List (Lean.Name × Lean.Name) → Bool
  | _, [] => true
  | [], _ :: _ => false
  | (actual, phrase, defaultReading) :: remaining, (requested, head) :: rest =>
    match requested.cmp actual with
    | .lt => false
    | .gt => checkSortedNominalExports remaining ((requested, head) :: rest)
    | .eq =>
      defaultReading &&
        !(remaining.head?.any (·.1 == actual)) &&
        !(rest.head?.any (·.1 == requested)) &&
        phrase.reusableNominalHead? == some head &&
        checkSortedNominalExports remaining rest

/-- Check all generated aliases together, using a single traversal of actual
declaring occurrences followed by a sort/merge. This proof-oriented checker
never unfolds hash-table buckets or recomputes whole source trees per term. -/
def ClauseTree.certifiesNominalExports (tree : ClauseTree Component)
    (exports : List (Lean.Name × Lean.Name)) : Bool :=
  let declared := tree.nominalExportOccurrences.flatMap fun (_, phrase, terms) =>
    terms.map fun (key, defaultReading) => (key, phrase, defaultReading)
  let ordered := declared.mergeSort (fun a b => a.1.cmp b.1 != .gt)
  let expected := exports.mergeSort (fun a b => a.1.cmp b.1 != .gt)
  checkSortedNominalExports ordered expected

/-- Query the same uniquely located declared term with the ordinary head reader. -/
def ClauseTree.exportedNominalHead? (tree : ClauseTree Component) (term : Lean.Name) :
    Option Lean.Name :=
  match tree.exportedNominalHeads [term] with
  | [(_, head)] => head
  | _ => none

def ClauseTree.nominalHeadBinding? (node : ClauseTree Component) :
    Option (SourceBinding ObjectId) :=
  (node.nominalHeadSourceBinding?).bind SourceBinding.object?

def ClauseTree.nominalObject? (node : ClauseTree Component) : Option ObjectId :=
  (ClauseTree.nominalHeadBinding? node).map (·.value)

/-- A source clause's unique overt nominal subject. An absent or
ambiguous subject cannot silently become the caller's party. -/
def ClauseTree.subjectObject? (tree : ClauseTree Component) (clause : GornAddress) : Option ObjectId := do
  let some roles := tree.argumentsAt? clause | none
  let [(_, path)] := roles.filter (fun (role, _) => role == .nsubj || role == .csubj) | none
  let some node := tree.subtreeAt path | none
  ClauseTree.nominalObject? node

/-- Gather actual shared subject/action/object frames from verbal
coordination with a direct object. A conjunction of complete clauses
or predicates that carry their own object is not this structure.
This operation supplies grammatical roles only, not a legal effect. -/
def ClauseTree.sharedPredicateArguments (tree : ClauseTree Component) :
    Except ConditionError (List (PredicateArguments ObjectId ObjectId ObjectId)) := do
  let some view := tree.layout.tree? (tree.components.map (·.text)) | throw .invalidScope
  let groups := view.positionedSubtrees.filterMap fun (path, group) => do
    guard (!path.toList.isEmpty && group.value.cat.linguistic == some (.lex .VERB) &&
      group.value.cat.dependency.isNone)
    let positions ← Tree.coordinationMembers group
    let some parent := tree.subtreeAt ⟨path.toList.dropLast⟩ | none
    guard (parent.value.cat.linguistic == some (.lex .VERB))
    guard (parent.children.any (fun child => child.value.cat.dependency == some .obj))
    return (path, positions)
  if groups.isEmpty then throw .missingRoot
  let rows ← groups.mapM fun (path, positions) => do
    let some group := tree.subtreeAt path | throw .invalidScope
    let some parent := tree.subtreeAt ⟨path.toList.dropLast⟩ | throw .invalidScope
    let [target] := parent.children.filter (fun child => child.value.cat.dependency == some .obj)
      | throw .invalidScope
    let some object := ClauseTree.nominalObject? target | throw .invalidScope
    let some clause := ClauseTree.enclosingClauseAt? tree path | throw .invalidScope
    -- Do not borrow the actor of an outer clause through an unmodeled
    -- non-finite complement or modifier. Only the local predicate
    -- projection and its explicit conjunct can share this overt subject.
    unless ((List.range path.depth).filter (· > clause.depth)).all (fun depth =>
      (tree.subtreeAt (path.take depth)).any (fun (node : ClauseTree Component) =>
        node.value.cat.linguistic == some (.lex .VERB) &&
          (node.value.cat.dependency.isNone || node.value.cat.dependency == some .conj))) do
      throw .invalidScope
    let some subject := ClauseTree.subjectObject? tree clause | throw .invalidScope
    let actions ← ClauseTree.coordinationObjects group positions
    return actions.map fun action => PredicateArguments.mk subject action object
  return rows.flatten

/-- Validate one actual coordination under the selected rule.
Every local condition must be an explicitly distributive shared adjunct
of that coordination. A move into one member's subtree is not a shared
condition; a collective or unresolved reading must not be distributed. -/
private def ClauseTree.qualifiedMemberObjects (tree : ClauseTree Component)
    (field : Lean.Name) : Except ConditionError (List ObjectId) :=
  match tree.ruleOccurrence (sourceNode field) with
  | .error problem => .error problem
  | .ok (_, part, _) => do
    let some view := part.layout.tree? (part.components.map (·.text)) | throw .invalidScope
    let [(index, positions)] := view.children.zipIdx.filterMap (fun (node, i) =>
      (Tree.coordinationMembers node).map (i, ·)) | throw .invalidScope
    let some group := part.children[index]? | throw .invalidScope
    let members ← ClauseTree.coordinationObjects group positions
    unless members.eraseDups.length == members.length do throw .invalidScope
    let conditions := part.positionedSubtrees.filterMap fun (path, node) =>
      if node.value.cat.conditionInput.isSome then some path.toList else none
    if conditions.isEmpty then throw .missingOperand
    let edges := view.localSharedAdjunctAttachments
    unless conditions.all (fun path => positions.all (fun target =>
      edges.any (fun edge => edge.distribution == .distributive && edge.target == [index, target] &&
        edge.source.length == 1 && edge.source == path.take 1))) do throw .invalidScope
    return members

/-- Apply the existing generated rule to the actual typed coordination.
The evidence provider sees the selected qualification and member. It
cannot choose source paths, overwrite the member collection, or move an
adjunct into another rule's scope. -/
private def ClauseTree.queryQualifiedMembersWith [ObservedConditionInput Input]
    (tree : ClauseTree Component) (model : LegalModel Model)
    (field : LegalModel.ClauseField Model (RulePair.Rule (FactStatus × Input) Effect FactStatus))
    (scope : FactStatus) (facts : QualifiedMemberEvidence) :
    Except ConditionError (List (Effect × ObjectId × FactStatus)) := do
  let members ← tree.qualifiedMemberObjects field.name
  members.mapM fun member => do
    let paired := facts.paired.isSome
    let answer ← tree.queryRule model field scope facts
      (evidence := ConditionEvidence.forQualifiedMember member paired) (agreement := none)
    -- A caller supplying paired facts needs an actual paired source
    -- condition. A lost modifier must not degrade into a member lookup.
    if paired then
      unless answer.observations.any (fun (key, _) =>
        (tree.boundCondition key).toOption.any (fun bound => bound.pairedObject?.isSome)) do
        throw .invalidScope
    return (answer.candidate.expected, member, answer.status)

def ClauseTree.queryQualifiedMembers [ObservedConditionInput Input]
    (tree : ClauseTree Component) (model : LegalModel Model)
    (field : LegalModel.ClauseField Model (RulePair.Rule (FactStatus × Input) Effect FactStatus))
    (scope : FactStatus) (observe : ObjectId → ObjectId → FactStatus) :
    Except ConditionError (List (Effect × ObjectId × FactStatus)) :=
  tree.queryQualifiedMembersWith model field scope ⟨observe, none⟩

/-- The same query with an overt stipulated party and independently
observed local source pairs. The party, paired modifier, and members come
from the selected rule's realized clause, not enumerated author operands. -/
def ClauseTree.queryQualifiedMembersForParty [ObservedConditionInput Input]
    (tree : ClauseTree Component) (model : LegalModel Model)
    (field : LegalModel.ClauseField Model (RulePair.Rule (FactStatus × Input) Effect FactStatus))
    (scope : FactStatus) (party : ObjectId) (paired observe : ObjectId → ObjectId → FactStatus) :
    Except ConditionError (List (Effect × ObjectId × FactStatus)) :=
  match tree.ruleOccurrence (sourceNode field.name) with
  | .error problem => .error problem
  | .ok (path, _, _) => do
    let some clause := tree.enclosingClauseAt? path | throw .invalidScope
    let some subject := ClauseTree.subjectObject? tree clause | throw .invalidScope
    tree.queryQualifiedMembersWith model field
      (Observation.partyScope scope subject party) ⟨observe, some paired⟩

end CnLaw.Syntax
