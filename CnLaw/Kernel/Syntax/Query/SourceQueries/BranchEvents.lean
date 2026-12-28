import CnLaw.Kernel.Syntax.Query.SourceQueries.GroupedNominalCases
import CnLaw.Kernel.Syntax.Tree.Projection

/-! Typed evidence queries for a selected qualified predicate branch.
A case schema describes the existing named evidence roles, not a source
model. Every source-valued role resolves from the selected occurrence. -/
namespace CnLaw.Syntax
open CnLaw.Organization CnLaw.Objects

inductive BranchSourceSelector where
  | subject
  | predicate
  /-- An explicitly scoped role of the existing governing or relative /
  complementary predicate. Ordinary event queries do not resolve these. -/
  | governing (role : BranchSourceSelector)
  | branch (role : BranchSourceSelector)
  | owner
  | qualifiedMember
  /-- Follow one actual bound relation of the uniquely selected qualifier;
  duplicate or unresolved same-kind members cannot supply an owner. -/
  | qualifiedMemberOwner (ownerRoles : List UD.DepRel)
  | argument (role : UD.DepRel) (ownerRoles : List UD.DepRel := [])
  /-- Select a case's named member of a coordinated grammatical argument;
  the actual member and any owner chain must be unique in the source. -/
  | argumentMember (role : UD.DepRel) (candidate : ObjectRef)
      (ownerRoles : List UD.DepRel := [])
  deriving BEq

inductive BranchReferencePart where
  | identity
  | kind
  | system
  /-- A concrete participant has no classification system. Unknown and
  unresolved category identities are not optional. -/
  | systemWhenCategory
  deriving BEq

structure BranchEvidenceRole where
  key : ObjectId
  /-- Multiple grammatical realizations are permitted only if exactly
  one actually exists in the selected branch. -/
  alternatives : List BranchSourceSelector
  part : BranchReferencePart := .identity

/-- One actual member source. Distinguish absent argument (optional across
different grammatical realizations) from a present but ambiguous or
unresolved argument. All selectors share this source geometry. -/
private def SourcePredicateFrame.argumentBindingFor (frame : SourcePredicateFrame)
    (role : UD.DepRel) (candidate : Option ObjectRef) (roles : List UD.DepRel) :
    Except ConditionError (Option (SourceBinding (Option ObjectId))) := do
  match frame.arguments.filter (·.role == role) with
  | [] => return none
  | [arg] =>
    let bindings := match candidate with
      | none => arg.bindings
      | some wanted => arg.bindings.filter fun b =>
        b.referent.orElse (fun _ => b.value.map ObjectRef.object) == some wanted
    let [binding] := bindings | throw .invalidScope
    if roles.isEmpty then return some binding
    let [geometry] := arg.nominalStructure.filter (·.headBinding == some binding) | throw .invalidScope
    geometry.ownerAlongChecked roles
  | _ => throw .invalidScope

private def SourcePredicateFrame.bindingFor (frame : SourcePredicateFrame)
    (selector : BranchSourceSelector) :
    Except ConditionError (Option (SourceBinding (Option ObjectId))) := do
  match selector with
  | .subject =>
    frame.argumentBindingFor .nsubj none []
  | .predicate => return frame.headBinding
  | .argument role roles => frame.argumentBindingFor role none roles
  | .argumentMember role candidate roles => frame.argumentBindingFor role (some candidate) roles
  | _ => throw .invalidScope

private def QualifiedPredicateBranchReport.selectedQualifier
    (report : QualifiedPredicateBranchReport) :
    Except ConditionError (SourceBinding (Option ObjectId)) := do
  unless report.alternatives.all (·.status != .undetermined) do throw .invalidScope
  let [member] := report.alternatives.filter (·.status == .established) | throw .invalidScope
  return member.member

private def QualifiedPredicateBranchReport.bindingFor (report : QualifiedPredicateBranchReport)
    (selector : BranchSourceSelector) :
    Except ConditionError (Option (SourceBinding (Option ObjectId))) := do
  match selector with
  | .subject => return some report.subject
  | .owner => return some report.owner
  | .qualifiedMember => return some (← report.selectedQualifier)
  | .qualifiedMemberOwner roles =>
    let actual ← report.selectedQualifier
    let [geometry] := (report.frame.arguments.flatMap (·.nominalStructure)).filter
      (fun member => member.headBinding == some actual || member.attachments.any (fun edge =>
        edge.appositionScope.isNone && edge.facet == some (.bound actual))) | throw .invalidScope
    geometry.ownerAlongFromChecked actual roles
  | _ => report.frame.bindingFor selector

private def BranchEvidenceRole.resolveWith? (role : BranchEvidenceRole)
    (bindingFor : BranchSourceSelector →
      Except ConditionError (Option (SourceBinding (Option ObjectId)))) : Option (Option (ObjectId × ObjectId)) := do
  guard (!role.alternatives.isEmpty && role.alternatives.eraseDups.length == role.alternatives.length)
  let resolved ← (role.alternatives.mapM bindingFor).toOption
  let [binding] := resolved.filterMap id | none
  let reference ← binding.reference?
  match role.part, reference with
  | .identity, .object id => return some (role.key, id)
  | .kind, .object id => return some (role.key, id)
  | .kind, .category _ kind => return some (role.key, kind)
  | .system, .category system _ => return some (role.key, system)
  | .systemWhenCategory, .category system _ => return some (role.key, system)
  | .systemWhenCategory, .object _ => return none
  | _, _ => none

def BranchEvidenceRole.resolve? (role : BranchEvidenceRole)
    (report : QualifiedPredicateBranchReport) : Option (Option (ObjectId × ObjectId)) :=
  role.resolveWith? report.bindingFor

/-- One dated evidence query, grounded in one actual predicate and its
selected source members. A member selector can name a concrete legal
object or a classification category supplied by the case, never a
positional tuple from an author. The source itself supplies all source
roles; missing or ambiguous roles do not become fabricated evidence. -/
structure PredicateEventCase (Instant : Type) where
  evidence : RelationClaims.EvidenceAt Instant
  sourceRoles : List BranchEvidenceRole
  observedRoles : List (ObjectId × ObjectId)
  /-- A case selecting one actual predicate among a coordinated source group.
  Identical action identities at distinct locations remain ambiguous. -/
  predicate : Option ObjectId := none
  /-- The event may be a stated premise instead of the governing act; its
  identity is still a resolved source binding, never an authored key. -/
  premise : Option BranchSourceSelector := none

private structure ResolvedEvent where
  action : ObjectId
  roles : List (ObjectId × ObjectId)
  deriving BEq, Hashable

private def resolveEvent (sourceRoles : List BranchEvidenceRole)
    (observedRoles : List (ObjectId × ObjectId)) (frame : SourcePredicateFrame)
    (bindingFor : BranchSourceSelector →
      Except ConditionError (Option (SourceBinding (Option ObjectId))))
    (premise : Option BranchSourceSelector := none) : Option ResolvedEvent := do
  let action ← match premise with
    | none => frame.predicate
    | some selector => (bindingFor selector).toOption.join.bind (·.value)
  let roles ← sourceRoles.mapM (·.resolveWith? bindingFor)
  let keys := sourceRoles.map (·.key) ++ observedRoles.map Prod.fst
  guard (keys.eraseDups.length == keys.length)
  return ⟨action, observedRoles ++ roles.filterMap id⟩

private def ResolvedEvent.answer (event : ResolvedEvent)
    (evidence : RelationClaims.EvidenceAt Instant) : Option Bool :=
  evidence.answer event.action event.roles

private def evaluateEvent (evidence : RelationClaims.EvidenceAt Instant)
    (sourceRoles : List BranchEvidenceRole) (observedRoles : List (ObjectId × ObjectId))
    (frame : SourcePredicateFrame)
    (bindingFor : BranchSourceSelector →
      Except ConditionError (Option (SourceBinding (Option ObjectId))))
    (premise : Option BranchSourceSelector := none) : Option Bool := do
  let event ← resolveEvent sourceRoles observedRoles frame bindingFor premise
  event.answer evidence

private def SourceRelatedPredicateBranch.bindingFor (branch : SourceRelatedPredicateBranch)
    (governing : SourcePredicateFrame) (selector : BranchSourceSelector) :
    Except ConditionError (Option (SourceBinding (Option ObjectId))) := do
  match selector with
  | .governing role => governing.bindingFor role
  | .branch role => branch.predicate.bindingFor role
  | .qualifiedMember =>
    return branch.target.map (fun member => member.headBinding.optionalObject)
  | _ => throw .invalidScope

private def participantRole : BranchSourceSelector → Bool
  | .subject => true
  | .argument role _ | .argumentMember role _ _ => [.nsubj,.csubj,.obj,.iobj,.obl].contains role
  | _ => false

/-- Factual adapter for the actual related branches supplied together by
`SourceQuery.predicateObservations`. This is not a source-query entry point:
its input frames have already been selected by that reader. Resolve all
roles of one dated event at once, retaining the same observed role set
across branches. Identical fully resolved role sets on distinct source
occurrences are ambiguous rather than a licence to reuse one observation. -/
def PredicateEventCase.observeRelated (facts : PredicateEventCase Instant)
    (eventRole : ObjectId) (governing : SourcePredicateFrame)
    (branches : List SourceRelatedPredicateBranch) : List FactStatus := Id.run do
  let hasRole (test : BranchSourceSelector → Bool) := facts.sourceRoles.any fun role =>
    match role.alternatives with
    | [actual] => test actual
    | _ => false
  let guarded := (facts.observedRoles.filter (·.1 == eventRole)).length == 1 &&
    facts.predicate.all (fun action => governing.predicate == some action) &&
    hasRole (· == .branch .predicate) &&
    hasRole (fun role => match role with | .governing actual => participantRole actual | _ => false)
  let resolved := branches.map fun branch => do
    guard guarded
    guard (if branch.target.isSome then hasRole (· == .qualifiedMember)
      else hasRole (fun role => match role with | .branch actual => participantRole actual | _ => false))
    resolveEvent facts.sourceRoles facts.observedRoles governing (branch.bindingFor governing) facts.premise
  -- Repeated projections of the very same source branch are not competing
  -- occurrences. Distinct branch or target paths with the same resolved
  -- evidence roles, however, cannot identify the event uniquely.
  let mut origins : Std.HashMap ResolvedEvent (Option SourceRelatedPredicateBranch) := {}
  for (branch, selected) in branches.zip resolved do
    if let some event := selected then
      match origins[event]? with
      | none => origins := origins.insert event (some branch)
      | some (some previous) =>
        if previous != branch then origins := origins.insert event none
      | some none => pure ()
  let mut answers : Std.HashMap ResolvedEvent FactStatus := {}
  for selected in resolved do
    if let some event := selected then
      if !answers.contains event then
        let answer := if (origins[event]?).join.isNone then .undetermined else
          (event.answer facts.evidence).map FactStatus.ofBool |>.getD .undetermined
        answers := answers.insert event answer
  return resolved.map fun selected => selected.bind (fun event => answers[event]?) |>.getD .undetermined

def PredicateEventCase.evaluate (facts : PredicateEventCase Instant)
    (query : SourceQuery Component SourcePredicateFrame) : Option Bool := do
  let frame ← query.validatedPredicateFrame.toOption
  guard (facts.predicate.all (fun action => frame.predicate == some action))
  evaluateEvent facts.evidence facts.sourceRoles facts.observedRoles frame frame.bindingFor facts.premise

instance : SourceQueryEvaluation SourcePredicateFrame (PredicateEventCase Instant) (Option Bool) where
  localOccurrence := true
  evaluate query facts := facts.evaluate query

def PredicateEventCase.evaluateGroup (facts : PredicateEventCase Instant)
    (query : SourceQuery Component (List SourcePredicateFrame)) : Option Bool := do
  let frames ← query.validatedPredicateFrames.toOption
  let [frame] := frames.filter (fun frame =>
    facts.predicate.all (fun action => frame.predicate == some action)) | none
  evaluateEvent facts.evidence facts.sourceRoles facts.observedRoles frame frame.bindingFor facts.premise

instance : SourceQueryEvaluation (List SourcePredicateFrame) (PredicateEventCase Instant) (Option Bool) where
  localOccurrence := true
  evaluate query facts := facts.evaluateGroup query

structure QualifiedBranchEventCase (Instant : Type) where
  selection : QualifiedPredicateBranchCase
  evidence : RelationClaims.EvidenceAt Instant
  sourceRoles : List BranchEvidenceRole
  observedRoles : List (ObjectId × ObjectId)
  predicate : Option ObjectId := none
  premise : Option BranchSourceSelector := none

def QualifiedBranchEventCase.evaluate (facts : QualifiedBranchEventCase Instant)
    (query : SourceQuery Component (List SourcePredicateFrame)) : Option Bool := do
  let actual ← facts.selection.select query facts.predicate
  evaluateEvent facts.evidence facts.sourceRoles facts.observedRoles actual.frame actual.bindingFor facts.premise

/-- Dated evidence of a branch selected from an actual native sentence.
Use the same role resolver and event evaluator as the named query. -/
def QualifiedBranchEventCase.evaluateNative (facts : QualifiedBranchEventCase Instant)
    (source : NativeSentenceSource) : Option Bool := do
  let actual ← facts.selection.selectNative source facts.predicate
  evaluateEvent facts.evidence facts.sourceRoles facts.observedRoles actual.frame actual.bindingFor facts.premise

instance : SourceQueryEvaluation (List SourcePredicateFrame) (QualifiedBranchEventCase Instant) (Option Bool) where
  localOccurrence := true
  evaluate query facts := facts.evaluate query

end CnLaw.Syntax
