import CnLaw.Kernel.Syntax.Query.SourceQueries.Contracts
import CnLaw.Kernel.Syntax.Query.SourceQueries.Predicates

/-! Runtime assessment of the actual native predicate members and their
independent factual observations. Authoring imports the geometry, not
these case adapters. -/
namespace CnLaw.Syntax
open CnLaw.Organization
open Objects (ObjectId)

/-- A selected actual sentence supplies its native root frames on demand. A stale
reading cannot validate a different sentence; no other edition is constructed. -/
def SourceQuery.predicateFrames? (source : NativeSentenceSource) :
    Option (List SourcePredicateFrame) := do
  guard (source.hasSelectedProvision && source.tree.matchesReading source.reading)
  source.tree.predicateExtentFrames? ⟨[]⟩ false

/-- Select an actual named predicate from the fully resolved sentence,
including its shared subjects and objects. Local phrase and lexical
queries do not independently reconstruct this coordination. -/
def SourceQuery.nativeFrameFor? (source : NativeSentenceSource)
    (key : Lean.Name) : Option SourcePredicateFrame := do
  let some (path, owning) := source.tree.fieldOccurrence? key | none
  let frames ← source.predicateFrames?
  -- A named owning predicate phrase can differ from the full sentence
  -- extent. The already resolved actual head, not object identity or a
  -- second local frame parse, settles membership in that source phrase.
  let phrase := !owning.children.isEmpty &&
    [some .S, some (.lex .VERB), some (.lex .ADJ),
      some (.lex .NOUN), some (.lex .PROPN)].contains owning.value.cat.linguistic
  let [frame] := frames.filter (fun (frame : SourcePredicateFrame) =>
    frame.headSource == path || frame.source == path ||
      (phrase && frame.headSource.depth > path.depth &&
        frame.headSource.take path.depth == path)) | none
  return frame

/-- Apply a checked contextual-attachment reading to the actual source frames
without rebuilding another sentence tree. The recorded modifier occurrence
is moved, not reintroduced by its legal object name. Unsupported non-local
or structural argument transfers remain unavailable. -/
def SourceQuery.predicateFramesForChoice? (source : NativeSentenceSource)
    (choice : Option Lean.Name) : Option (List SourcePredicateFrame) := do
  let frames ← source.predicateFrames?
  let some key := choice | return frames
  let selection ← source.checkedSyntaxAttachment? key
  let covered := fun (path : GornAddress) (frame : SourcePredicateFrame) =>
    frame.headSource.take path.depth == path && frame.headSource.depth ≥ path.depth
  let targeted := frames.filter (covered selection.targetPath)
  guard (!targeted.isEmpty)
  let mut adjusted := frames
  for (baseline, modifiers) in selection.fromTargetPaths.zip selection.modifierPaths do
    let original := frames.filter (covered baseline)
    let some first := original.head? | none
    for modifier in modifiers do
      let [argument] := first.arguments.filter (·.source == modifier) | none
      guard ([UD.DepRel.obl,.advmod,.advcl].contains argument.role)
      guard (frames.all fun frame =>
        (frame.arguments.filter (·.source == modifier)) ==
          (if covered baseline frame then [argument] else []))
      adjusted := adjusted.map fun frame =>
        { frame with arguments :=
          (frame.arguments.filter (·.source != modifier)) ++
            (if covered selection.targetPath frame then [argument] else []) }
  return adjusted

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
  governed : List (SourceBinding ObjectId) := []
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
      return (⟨binding, edge.role, content, [edge.governed]⟩ : SourceConditionBinding)
    | .predication _ =>
      guard (binding.source.take edge.attachment.depth == edge.attachment)
      let frames ← tree.predicateExtentFrames? edge.attachment false
      -- Resolve the actual condition against exactly one member of the
      -- existing source predicate extent, never the first conjunct.
      let [actual] := frames.filterMap (fun frame => do
        if frame.headSource == binding.source && frame.headBinding == some binding.optionalObject then
          return (⟨binding, edge.role, .predicate frame, [edge.governed]⟩ : SourceConditionBinding)
        let [argument] := frame.arguments.filter (fun arg =>
          arg.bindings.contains binding.optionalObject) | none
        return (⟨binding, argument.role, .predicate frame, [edge.governed]⟩ : SourceConditionBinding)) | none
      return actual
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
    | [] => pure ()
    | first :: rest =>
      -- The established shared attachment graph can bind one actual
      -- modifier to several distinct governed occurrences. Aggregate only
      -- the identical source binding, role and content; differing
      -- interpretations remain unresolved.
      guard (rest.all fun qualified =>
        qualified.binding == first.binding && qualified.role == first.role &&
          qualified.content == first.content)
      return {first with governed := (first.governed ++ rest.flatMap (·.governed)).eraseDups}
  -- An independently marked condition may be the actual head of its own
  -- statement, not an argument or modifier of another predicate. Only the
  -- selected clause's verified native head occurrence may use this root role.
  -- Unmarked words never reach this branch: conditionObjectAt? already
  -- requires the unique actual condition binding.
  let some (role, address) := tree.conditionAttachment? key conditionArgumentRoles | do
    guard (node.value.cat.dependency.isNone)
    let clause ← tree.enclosingClauseAt? path
    let some enclosing := tree.subtreeAt clause | none
    guard (enclosing.value.cat.dependency.isNone)
    let frames ← tree.predicateExtentFrames? clause false
    let [actual] := frames.filter (fun frame =>
      frame.headSource == path && frame.headBinding == some binding.optionalObject) | none
    return ⟨binding, .root, .predicate actual, []⟩
  tree.checkConditionArgument? key role address
  let ancestors := (List.range (path.depth + 1)).map path.take |>.filter
    (fun parent => parent.depth ≥ address.depth)
  if let some frame := tree.conditionNominalProjection? binding address then
    return ⟨binding, role, .nominal frame, []⟩
  let predicate := ancestors.findSome? fun parent => do
    let frame ← tree.predicateFrameAt? parent
    guard (frame.headSource == path && frame.headBinding == some binding.optionalObject)
    return frame
  if let some frame := predicate then return ⟨binding, role, .predicate frame, []⟩
  return ⟨binding, role, .atomic, []⟩

/-- Case providers receive actual condition bindings and frames; the
same condition evaluator retains its observations and pending facts. -/
structure SourceConditionEvidence where
  observe : SourceConditionBinding → FactStatus

instance [ObservedConditionInput Input] : ConditionEvidence.{u} SourceConditionEvidence Input where
  reader source _ key := do
    let bound ← source.conditionSource? key
    return fun facts => facts.observe bound
  input source _ observations subject := ObservedConditionInput.fromObservations source observations subject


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
  unless frame.temporalPremises.isEmpty do throw .invalidScope
  let conclusion ← query.tree.queryRule query.model query.field scope facts (agreement := none)
  return (conclusion.status, frame)

/-- A prohibition can safeguard a right or constrain a power. The link needs
its own dated evidence. Its procedural facts are routed by the subjects of
the actual source clauses, not by an author-provided argument list. -/
def RelationClaims.linkedProhibition {Instant : Type} {Component : Type u}
    (expected : NKind)
    (base : SourceQuery Component (RulePair.Rule (FactStatus × FactStatus) SourceNormativeFrame FactStatus))
    (banQuery : SourceQuery Component
      (RulePair.Rule (FactStatus × (BoundCondition → FactStatus)) (NKind × ObjectId) FactStatus))
    (evidence : RelationClaims.EvidenceAt Instant) (holder : ObjectId) :
    Except ConditionError (Except FactStatus (ObjectId × (NKind × ObjectId) ×
      (NKind × ObjectId) × (ObjectId → FactStatus))) := do
  let ban := banQuery.value
  let source := banQuery.tree
  let model := banQuery.model
  let field := banQuery.field
  unless banQuery.hasSelectedProvision && base.hasSelectedProvision &&
      source.matchesReading model.reading && base.tree.matchesReading base.reading do throw .invalidScope
  let some native := base.tree.normativeFrameFor? base.name | throw .invalidScope
  unless native == base.value.effect && native.temporalPremises.isEmpty do throw .incompatibleEffects
  let [position] := native.positions | throw .invalidScope
  let some interest := native.governing.subjectBinding?.bind (·.value) | throw .invalidScope
  let plan ← base.tree.compileBoundConditions (Facts := ObjectId → FactStatus)
  let [key] := plan.inputs | throw .invalidScope
  let some (categorySource, category) := base.tree.conditionObjectAt? key | throw .invalidScope
  -- A singular protected nominal must have the marked holder as its actual
  -- direct possessive/qualifying member. An unrelated subject or adjacent
  -- condition cannot be silently substituted as the protected interest.
  let some argument := native.governing.argumentAt? .nsubj | throw .invalidScope
  let [geometry] := argument.nominalStructure | throw .invalidScope
  let some head := geometry.headBinding | throw .invalidScope
  let [owner] := geometry.attachments.filter (fun edge =>
    edge.appositionScope.isNone && edge.role == .nmod &&
    edge.governed == some head && edge.governedSource == head.source) | throw .invalidScope
  let some (.bound holderBinding) := owner.facet | throw .invalidScope
  unless holderBinding.source == categorySource && holderBinding.value == some category &&
      head.value == some interest && position.contents == [native.governing] do
    throw .invalidScope
  let actorEvidence : ConditionEvidence (ObjectId → Objects.ObjectRef → FactStatus)
      (BoundCondition → FactStatus) := inferInstance
  let _ ← source.prepareConditions actorEvidence (sourceNode field.name)
  let key : ObjectId ← match expected with
    | .right => pure ⟨"relation.safeguards"⟩
    | .power => pure ⟨"relation.restricts"⟩
    | _ => throw ConditionError.incompatibleEffects
  unless position.modality.value == expected && ban.effect.1 == .prohibition do
    throw ConditionError.incompatibleEffects
  let scope := if evidence.hasUniqueMeaning interest && evidence.hasUniqueMeaning ban.effect.2 then
      ((evidence.answer key [(⟨"role.interest"⟩, interest),
        (⟨"role.prohibited-action"⟩, ban.effect.2),
        (⟨"role.holder-category"⟩, category)]).map FactStatus.ofBool).getD .undetermined
    else FactStatus.undetermined
  let identity :=
    ((evidence.classificationAt holder (.category Objects.RelationClaims.identitySystem category)).map
      FactStatus.ofBool).getD .undetermined
  let observed := fun event roles action =>
    ((evidence.answer action ((⟨"role.holder"⟩, holder) :: (⟨"role.event"⟩, event) :: roles)).map
      FactStatus.ofBool).getD .undetermined
  let (status, _) ← base.validatedNormativeFrame scope
    (fun kind : ObjectId => if kind == category then identity else .undetermined)
  return if status != .established then .error status else .ok
    (holder, (position.modality.value, interest), ban.effect, fun event =>
      let read := fun action org => match org with
        | .category system kind => observed event
            [(⟨"role.authoritySystem"⟩, system), (⟨"role.authority"⟩, kind)] action
        | .object id => observed event [(⟨"role.authorityObject"⟩, id)] action
        | .unidentified => .undetermined
      let result := source.queryRule model field
        (scope.and (identity.and (observed event [] ban.effect.2))) read
        (evidence := actorEvidence) (agreement := none)
      (result.toOption.map (·.status)).getD .undetermined)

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

/-- Resolve the selected actual argument once. Case reports and nominal
qualifications share this geometry, including typed oblique roles. -/
def SourcePredicateFrame.argumentFor? (frame : SourcePredicateFrame)
    (selector : NormativeMemberSelector) : Option SourceArgumentBinding := do
  match selector with
  | .dependency role => frame.argumentAt? role
  | .thematic role =>
    let [argument] := frame.arguments.filter (fun argument => argument.adposition.any (fun (_, head) =>
      head.any (fun binding => binding.meaning == some (.participantRole role)))) | none
    return argument

def SourcePredicateFrame.membersFor? (frame : SourcePredicateFrame) (selector : NormativeMemberSelector) :
    Option (List (SourceBinding (Option ObjectId))) := do
  let argument ← frame.argumentFor? selector
  let role := argument.role
  if [.csubj, .ccomp, .xcomp].contains role then
    let [binding] := argument.bindings | none
    guard (binding.source == argument.source && binding.dependency == some role &&
      binding.value.isSome)
    match argument.value with
    | .clause _ => some [binding]
    | .dependent _ => if role == .xcomp then some [binding] else none
    | .nominal _ => none
  else
    let .nominal members := argument.value | none
    return members

/-- A member case observes the actual nominal members or an explicitly
identified whole clausal argument in a requested role of each normative
content occurrence, not an author-owned operand list. The common rule
applicability remains distinct from performance. -/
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

/-- The same report projection is used by a generated rule and by an
actual native normative predicate. Applicability is established separately
from observations of performance. -/
def NormativeMemberCase.reports (facts : NormativeMemberCase Facts) (frame : SourceNormativeFrame) :
    Except ConditionError (List (CnLaw.NKind × List (List NormativeMemberReport))) :=
  frame.positions.mapM fun position => do
    let contents ← position.contents.mapM fun content => do
      let some reports := content.memberReports? facts.selector (facts.observe position.modality content) | throw .invalidScope
      return reports
    return (position.modality.value, contents)

instance [ConditionEvidence.{u} Facts Input] : SourceQueryEvaluation.{u}
    (RulePair.Rule (FactStatus × Input) SourceNormativeFrame FactStatus) (NormativeMemberCase Facts)
    (Except ConditionError (FactStatus × List (CnLaw.NKind × List (List NormativeMemberReport)))) where
  evaluate query facts := do
    let (status, frame) ← query.validatedNormativeFrame facts.scope facts.facts
    return (status, ← facts.reports frame)

def SourceQuery.validatedPredicateFrames (query : SourceQuery Component (List SourcePredicateFrame)) :
    Except ConditionError (List SourcePredicateFrame) := do
  unless query.hasSelectedProvision && query.tree.matchesReading query.reading do throw .invalidScope
  let some frames := query.tree.predicateFramesFor? (sourceNode query.name) | throw .invalidScope
  unless frames == query.value do throw .invalidScope
  return frames

def SourceQuery.validatedPredicateFrame (query : SourceQuery Component SourcePredicateFrame) :
    Except ConditionError SourcePredicateFrame := do
  unless query.hasSelectedProvision && query.tree.matchesReading query.reading do throw .invalidScope
  let some frame := query.tree.predicateFrameFor? (sourceNode query.name) | throw .invalidScope
  unless frame == query.value do throw .invalidScope
  return frame

instance : SourceQueryEvaluation SourcePredicateFrame (NormativeMemberCase QualifiedNominalEvidence)
    (Except ConditionError (FactStatus × List (CnLaw.NKind × List (List NormativeMemberReport)))) where
  localOccurrence := true
  evaluate query facts := do
    let actual ← query.validatedPredicateFrame
    let some (holder, modifiers) := query.tree.unconditionedNativeHolder? actual | throw .invalidScope
    let some frame := query.tree.normativeFrameFrom? actual | throw .invalidScope
    unless frame.temporalPremises.isEmpty do throw .invalidScope
    return (facts.scope.and (facts.facts.observeQualified holder modifiers), ← facts.reports frame)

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

/-- A conditional rule's applicability is selected by its actual condition
plan. Participation evidence remains independent of that result; the case
provider cannot substitute its own rule applicability. -/
structure RuleParticipationCase (Facts : Type) where
  scope : FactStatus
  evidence : Facts
  selector : NormativeMemberSelector
  performed : SourcePredicateFrame → SourceBinding (Option ObjectId) →
    SourceBinding (Option ObjectId) → FactStatus

/-- Single-target conditional participation uses the same actual source
predicate and participant assessment as the ordinary frame query. The
whole rule's applicability may not be attributed to several independent
targets; that requires a separately scoped member rule. -/
instance [ConditionEvidence.{u} Facts Input] : SourceQueryEvaluation.{u}
    (RulePair.Rule (FactStatus × Input) Effect FactStatus) (RuleParticipationCase Facts)
    (Except ConditionError (ConditionalConclusion Effect ×
      List (SourcePredicateFrame × List PredicateParticipationReport))) where
  localOccurrence := true
  evaluate query facts := do
    let key := sourceNode query.name
    unless query.hasSelectedProvision && query.tree.matchesReading query.reading do throw .invalidScope
    let some (path, part) := query.tree.fieldOccurrence? key | throw .missingRoot
    let some binding := sourceBindingOfNamed path key part.value | throw .invalidScope
    unless binding.value.isNone && binding.referent.isNone && binding.meaning.isNone do throw .invalidScope
    let answer ← query.tree.queryRule query.model query.field facts.scope facts.evidence (agreement := none)
    let some frame := query.tree.predicateFrameFor? key | throw .invalidScope
    let some [_] := frame.membersFor? facts.selector | throw .invalidScope
    let assessment : PredicateParticipationCase :=
      ⟨facts.selector, fun _ _ => answer.status, facts.performed⟩
    return (answer, ← assessment.assess [frame])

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


/-- Factual evidence for a governed clausal content. The actual subject,
content and explicitly marked dependent predicates come from the selected
source. `qualify` interprets the participants of that actual content; their
coordination alone does not impose a universal or existential legal test. -/
structure ConditionalClausalCase where
  scope : FactStatus
  governing : SourcePredicateFrame → FactStatus
  qualify : SourcePredicateFrame → FactStatus
  condition : SourcePredicateFrame → List SourcePredicateFrame → FactStatus
  observed : SourcePredicateFrame → FactStatus

structure ConditionalClausalReport where
  content : SourcePredicateFrame
  applicability : FactStatus
  observation : FactStatus
  deriving BEq

/-- Resolve an explicitly marked condition only at a genuine dependent
of this grammatical content. A group marker retains all its actual members;
a lexical condition selects one matching head, never a neighboring clause. -/
private def ClauseTree.clausalConditionFrames? (tree : ClauseTree Component)
    (content : SourcePredicateFrame) (part : ClauseTree Component) (key : Lean.Name) :
    Option (List SourcePredicateFrame) := do
  let some (localPath, _) := part.fieldOccurrence? key | none
  let path := content.source * localPath
  let [argument] := content.arguments.filter (fun arg =>
    arg.source.depth ≤ path.depth && path.take arg.source.depth == arg.source &&
    ![.nsubj, .csubj, .obj, .iobj].contains arg.role) | none
  let frames ← tree.predicateExtentFrames? argument.source false
  if path == argument.source then return frames
  let [frame] := frames.filter (fun (frame : SourcePredicateFrame) => frame.source == path || frame.headSource == path) | none
  return [frame]

private def ConditionalClausalCase.assess (facts : ConditionalClausalCase)
    (tree : ClauseTree Component) (governor : SourcePredicateFrame) :
    Except ConditionError (List ConditionalClausalReport) := do
  let clauses := governor.arguments.filter (fun arg => [.ccomp, .xcomp].contains arg.role)
  if clauses.isEmpty then throw .invalidScope
  let general := facts.scope.and (facts.governing governor)
  let reports ← clauses.mapM fun clause => do
    let some contents := tree.predicateExtentFrames? clause.source false | throw .invalidScope
    contents.mapM fun content => do
      let some (part : ClauseTree Component) := tree.subtreeAt content.source | throw .invalidScope
      let plan ← ClauseTree.compileCondition (Facts := Unit) part fun key => do
        let conditions ← tree.clausalConditionFrames? content part key
        return fun _ => facts.condition content conditions
      return ({ content, applicability := (general.and (facts.qualify content)).and (plan.evaluate ()), observation := facts.observed content } : ConditionalClausalReport)
  return reports.flatten

instance : SourceQueryEvaluation SourcePredicateFrame ConditionalClausalCase
    (Except ConditionError (List ConditionalClausalReport)) where
  localOccurrence := true
  evaluate query facts := do
    facts.assess query.tree (← query.validatedPredicateFrame)

end CnLaw.Syntax
