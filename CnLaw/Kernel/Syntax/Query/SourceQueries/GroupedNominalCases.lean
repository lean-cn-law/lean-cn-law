import CnLaw.Kernel.Syntax.Query.SourceQueries.PredicateCases

/-! Case evidence of actual qualified nominal alternatives. -/
namespace CnLaw.Syntax

open CnLaw.Organization
open CnLaw.Objects


/-- Corresponding members of two real predicate roles. The binding paths
are retained so same-spelling members remain distinct. -/
structure SourceNominalAssociation where
  left : SourceBinding (Option ObjectId)
  right : SourceBinding (Option ObjectId)
  deriving BEq

private def containsSource (host member : GornAddress) : Bool :=
  member.depth ≥ host.depth && member.take host.depth == host

/-- Select corresponding members from the already resolved predicate frame.
A single left/right member is unambiguous; larger groups require one genuine
source reference per right member. No positional pairing or Cartesian product
is a fallback. Extra, duplicate, foreign and ambiguous links fail closed. -/
private def SourceQuery.associatedNominalMembersFor? (source : NativeSentenceSource)
    (predicate : Lean.Name) (leftRole rightRole : UD.DepRel)
    (qualifier : Option UD.DepRel) (bijective : Bool) :
    Option (List SourceNominalAssociation) := do
  guard (leftRole != rightRole)
  let frame ← source.nativeFrameFor? predicate
  let leftArgument ← frame.argumentAt? leftRole
  let rightArgument ← frame.argumentAt? rightRole
  let left ← leftArgument.nominalStructure.mapM (·.headBinding)
  let rightGroups ← rightArgument.nominalStructure.mapM (fun member => do
    let head ← member.headBinding
    match qualifier with
    | none => some [head]
    | some role =>
      (member.attachments.filter (fun edge => edge.governedSource == head.source &&
        edge.role == role)).mapM fun edge => do
        let some (.bound binding) := edge.facet | none
        return binding)
  let right := rightGroups.flatten
  guard (!left.isEmpty && !right.isEmpty && (!bijective || left.length == right.length) &&
    (left.map (·.source)).eraseDups.length == left.length &&
    (right.map (·.source)).eraseDups.length == right.length &&
    (left ++ right).all (fun binding => binding.reference?.isSome))
  let some rightTree := source.tree.subtreeAt rightArgument.source | none
  let marked := (sourceOccurrences rightTree).filterMap fun (path, _, label) => do
    let ref ← label.cat.note.bind (·.pairedWith)
    return (rightArgument.source * path, ref)
  if marked.isEmpty then
    let [a] := left | none
    let [b] := right | none
    return [⟨a,b⟩]
  guard (marked.length == right.length)
  let occurrences := sourceOccurrences source.tree
  let related ← right.mapM fun b => do
    let [(host, ref)] := marked.filter (fun (host, _) => containsSource host b.source) | none
    guard ((right.filter (fun other => containsSource host other.source)).length == 1)
    let (target, _) ← resolveSourceEndpoint? occurrences ref
    let [a] := left.filter (fun binding => containsSource target binding.source) | none
    return (⟨a,b⟩ : SourceNominalAssociation)
  guard ((related.map (·.left.source)).eraseDups.length == left.length)
  return related

/-- For a genuine one-to-one correspondence of argument members and a
qualifier of the other argument, require the original complete bijection. -/
def SourceQuery.pairedNominalMembers? (source : NativeSentenceSource)
    (predicate : Lean.Name) (leftRole rightRole qualifier : UD.DepRel) :
    Option (List SourceNominalAssociation) :=
  source.associatedNominalMembersFor? predicate leftRole rightRole (some qualifier) true

/-- For explicitly related direct members, several actual right members
may refer to the same left member. Every right member must have one
source endpoint, and every actual left member must be represented.
The same reader enforces all endpoint and source-scope constraints. -/
def SourceQuery.associatedNominalMembers? (source : NativeSentenceSource)
    (predicate : Lean.Name) (leftRole rightRole : UD.DepRel) :
    Option (List SourceNominalAssociation) :=
  source.associatedNominalMembersFor? predicate leftRole rightRole none false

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

/-- Observations identify an actual candidate and a real source occurrence.
Neither a grammatical relative clause nor a category name supplies the
unobserved fact; the shared three-valued condition algebra decides polarity. -/
structure QualifiedNominalSelectionCase where
  candidate : ObjectId
  member : SourceBinding (Option ObjectId) → ObjectId → FactStatus
  modifier : SourceBinding (Option ObjectId) → SourceBinding (Option ObjectId) → ObjectId → FactStatus
  predicate : SourceNominalPredicateGroup → SourcePredicateFrame → ObjectId → FactStatus

/-- Case evidence for a single observed relative predicate and its actual
argument role, independent of the particular law or noun group. -/
def QualifiedNominalSelectionCase.forObservedPredicate
    (kind action operand : ObjectId) (argumentRole : UD.DepRel)
    (observation : FactStatus) : QualifiedNominalSelectionCase where
  candidate := kind
  member binding candidate := FactStatus.ofBool (binding.value == some candidate)
  modifier _ _ _ := .undetermined
  predicate _ frame _ :=
    if frame.predicate == some action &&
      frame.membersAt? argumentRole == some [operand] &&
      frame.arguments.all (fun argument => argument.role == argumentRole)
    then observation else .undetermined

/-- Only the actual already resolved member scopes contribute to this
logical condition. This folds scope metadata, not another syntax traversal. -/
private structure ObservedNominalChoice where
  scopes : List SourceNominalChoiceScope
  status : FactStatus

private def observedNominalChoices (fuel : Nat) (rows : List ObservedNominalChoice) :
    Option FactStatus :=
  match fuel with
  | 0 => do
    guard (!rows.isEmpty && rows.all (fun row => row.scopes.isEmpty))
    return FactStatus.all (rows.map (·.status))
  | fuel + 1 => do
    guard (!rows.isEmpty)
    let mut remaining := rows
    let mut results : Array FactStatus := #[]
    for _ in rows do
      let row :: rest := remaining | break
      match row.scopes.head? with
      | none =>
        results := results.push row.status
        remaining := rest
      | some outer =>
        let (group, tail) := remaining.span (fun row =>
          row.scopes.head?.any (fun scope => scope.groupSource == outer.groupSource))
        guard (group.all fun row => row.scopes.head?.any (fun scope =>
          scope.operation == outer.operation))
        let mut pending := group
        let mut branches : Array FactStatus := #[]
        let mut previous : Option Nat := none
        for _ in group do
          let branch :: _ := pending | break
          let actual ← branch.scopes.head?
          let position ← actual.branchSource.toList.getLast?
          guard (actual.branchSource.toList.dropLast == actual.groupSource.toList &&
            previous.all (· < position))
          let (members, next) := pending.span (fun row =>
            row.scopes.head?.any (fun scope => scope.branchSource == actual.branchSource))
          let value ← observedNominalChoices fuel
            (members.map fun member => { member with scopes := member.scopes.drop 1 })
          branches := branches.push value
          previous := some position
          pending := next
        guard pending.isEmpty
        let first :: rest := branches.toList | none
        results := results.push (outer.operation.evaluate first rest)
        remaining := tail
    guard (remaining.isEmpty && !results.isEmpty)
    return FactStatus.all results.toList

/-- A typed case may evaluate an explicitly selected nominal group.
An ordinary list is not an implicit condition. Nested marked groups
keep their own operation; multiple ordinary members within an already
selected branch use the shared default conjunction. -/
private def SourceNominalMember.evaluateChoiceObservations?
    (observations : List (SourceNominalMember × FactStatus)) : Option FactStatus := do
  let members := observations.map Prod.fst
  let first ← members.head?
  let outer ← first.choiceScopes.head?
  guard (members.all fun member =>
    member.resolution != .unresolved && member.headBinding.isSome &&
    member.choiceScopes.head?.any (fun scope => scope.groupSource == outer.groupSource &&
      scope.operation == outer.operation) &&
    member.choiceScopes.all (fun scope =>
      member.headSource.toList.take scope.branchSource.depth == scope.branchSource.toList))
  let fuel := members.foldl (fun count member => max count member.choiceScopes.length) 0
  observedNominalChoices fuel (observations.map fun (member, status) => ⟨member.choiceScopes, status⟩)

/-- Missing factual evidence is an explicit unknown; a malformed selected
source is none and cannot accidentally become a legal alternative. -/
def SourceNominalMember.evaluateChoice? (members : List SourceNominalMember)
    (observe : SourceNominalMember → Option FactStatus) : Option FactStatus := do
  let observations ← members.mapM (fun member => do
    return (member, ← observe member))
  SourceNominalMember.evaluateChoiceObservations? observations

/-- An observed alternative is bound to the same concrete case and actual
legal source member. It is not a new author condition parameter. -/
structure SourceCaseFactSample where
  caseKey : String
  source : GornAddress
  status : FactStatus

structure QualifiedNominalSelectionReport where
  member : SourceBinding (Option ObjectId)
  status : FactStatus
  deriving BEq

/-- Actual resolved observations for one nominal member. A nested bound
modifier retains its own governor, while a relative predicate keeps the
ordinary checked nominal predicate group. -/
inductive QualifiedNominalObservation where
  | bound (owner modifier : SourceBinding (Option ObjectId))
  | predication (group : SourceNominalPredicateGroup)

/-- Source-checked plan, independent of caller facts. This is the same
member attachment geometry used by the ordinary qualified nominal query. -/
structure QualifiedNominalSelectionPlan where
  head : SourceBinding (Option ObjectId)
  observations : List QualifiedNominalObservation

def SourceNominalMember.prepareQualification (nominal : SourceNominalMember)
    (tree : ClauseTree Component) : Except ConditionError QualifiedNominalSelectionPlan := do
  unless nominal.resolution != .unresolved do throw .invalidScope
  let some head := nominal.headBinding | throw .invalidScope
  unless head.source == nominal.headSource &&
      nominal.attachments.eraseDups.length == nominal.attachments.length do throw .invalidScope
  let mut observations := []
  let mut owners := [(head, [head])]
  for edge in nominal.attachments do
    -- The independently apposed member has no restrictive effect here.
    if edge.appositionScope.isSome then continue
    -- Actual geometry introduces each nested modifier before its own edges.
    -- Exact reached bindings, not matching identities, establish reachability.
    let some owner := edge.governed | throw .invalidScope
    let ancestry := (owners.filter (fun entry => entry.1 == owner)).flatMap (·.2)
    unless edge.governedSource == owner.source && !ancestry.isEmpty do throw .invalidScope
    match edge.facet with
    | some (.predication _) =>
      let some group := tree.nominalPredicateGroup? owner edge.role edge.attachment | throw .invalidScope
      observations := .predication group :: observations
    | some (.bound modifier) =>
      unless modifier.meaning.isNone && (modifier.value.isSome || modifier.referent.isSome) do
        throw .invalidScope
      unless !ancestry.contains modifier do throw .invalidScope
      observations := .bound owner modifier :: observations
      owners := (modifier, (modifier :: ancestry).eraseDups) :: owners
    | none => throw .invalidScope
  return ⟨head, observations.reverse⟩

/-- Evaluation of the actual checked plan needs only the caller's evidence.
No source selection or tree traversal is repeated per case. -/
def QualifiedNominalSelectionCase.assessPrepared (facts : QualifiedNominalSelectionCase)
    (plan : QualifiedNominalSelectionPlan) : QualifiedNominalSelectionReport :=
  let status := plan.observations.foldl (fun current observation =>
    current.and (match observation with
      | .bound owner modifier => facts.modifier owner modifier facts.candidate
      | .predication group => group.evaluate fun frame => facts.predicate group frame facts.candidate))
    (facts.member plan.head facts.candidate)
  ⟨plan.head, status⟩

def QualifiedNominalSelectionCase.assess (facts : QualifiedNominalSelectionCase)
    (tree : ClauseTree Component) (nominal : SourceNominalMember) :
    Except ConditionError QualifiedNominalSelectionReport := do
  let plan ← nominal.prepareQualification tree
  return facts.assessPrepared plan

instance : SourceQueryEvaluation (List SourceNominalMember) QualifiedNominalSelectionCase
    (Except ConditionError (List QualifiedNominalSelectionReport)) where
  localOccurrence := true
  evaluate query facts := do
    let some members := query.tree.nominalProjectFor? (Value := List SourceNominalMember) (sourceNode query.name) |
      throw .invalidScope
    unless members == query.value do throw .incompatibleEffects
    members.mapM (facts.assess query.tree)

/-- A case about provision-bound protection or other explicitly interpreted
normative action, with a stipulated party and independent facts about each
actual nominal member. The selected source supplies the law, action and
both local and shared qualification geometry. -/
structure ProvisionQualifiedMemberCase where
  scope : FactStatus
  party : ObjectId
  participant : UD.DepRel
  legalBasis : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus
  qualification : QualifiedNominalSelectionCase

/-- A selected predicate and its actual qualified member plans, independent
of case evidence. The original modality, source bindings and legal basis
remain attached; no caller may manufacture a source selection from them. -/
structure ProvisionQualifiedMemberPlan where
  mode : SourceBinding NKind
  role : UD.DepRel
  party : ObjectId
  action : ObjectId
  law : ObjectId
  provision : ObjectId
  members : List QualifiedNominalSelectionPlan

def SourceQuery.prepareProvisionQualifiedMembers (query : SourceQuery Component SourcePredicateFrame)
    (role : UD.DepRel) : Except ConditionError ProvisionQualifiedMemberPlan := do
  let some query := query.validatedOrigins? | throw .invalidScope
  let frame ← query.validatedPredicateFrame
  let some mode := query.tree.singlePredicateExtentModality? (sourceNode query.name) frame | throw .invalidScope
  unless [CnLaw.NKind.duty, .right, .permission, .power, .prohibition].contains mode.value do throw .invalidScope
  unless [.obj, .iobj].contains role do throw .invalidScope
  let some party := frame.subjectBinding?.bind (·.value) | throw .invalidScope
  let some action := frame.predicate | throw .invalidScope
  let some (law, provision) := frame.legalProvision? | throw .invalidScope
  let some argument := frame.argumentAt? role | throw .invalidScope
  let .nominal selected := argument.value | throw .invalidScope
  let members := argument.nominalStructure
  unless !members.isEmpty && members.map (·.headBinding) == selected.map some &&
      (selected.map (·.source)).eraseDups.length == selected.length &&
      members.all (fun member => member.choiceScopes.isEmpty) do throw .invalidScope
  let plans ← members.mapM fun member => member.prepareQualification query.tree
  unless plans.all (fun plan => plan.head.value.isSome) do throw .invalidScope
  return ⟨mode,role,party,action,law,provision,plans⟩

/-- Evaluate the independently authenticated source plan with arbitrary
case facts. A member retains its exact local and shared qualifiers. -/
def ProvisionQualifiedMemberPlan.evaluate (plan : ProvisionQualifiedMemberPlan)
    (facts : ProvisionQualifiedMemberCase) :
    Except ConditionError (NKind × List NormativeMemberReport) := do
  unless plan.role == facts.participant do throw .invalidScope
  let scope := Observation.partyScope facts.scope plan.party facts.party
  let rows ← plan.members.mapM fun member => do
    let report := facts.qualification.assessPrepared member
    let some target := report.member.value | throw .invalidScope
    return (⟨report.member,
      scope.and ((facts.legalBasis plan.law plan.provision plan.action target).and report.status)⟩ : NormativeMemberReport)
  return (plan.mode.value, rows)

instance instProvisionQualifiedMemberQuery : SourceQueryEvaluation SourcePredicateFrame ProvisionQualifiedMemberCase
    (Except ConditionError (CnLaw.NKind × List NormativeMemberReport)) where
  localOccurrence := true
  evaluate query facts := do
    let plan ← query.prepareProvisionQualifiedMembers facts.participant
    plan.evaluate facts

/-- Prove the actual source query equals its prepared case evaluator once.
The hypothesis is an equality about real source preparation, not an assumed
case result or legal status. -/
theorem SourceQuery.evaluate_preparedProvisionQualifiedMembers
    (query : SourceQuery Component SourcePredicateFrame)
    (facts : ProvisionQualifiedMemberCase) (plan : ProvisionQualifiedMemberPlan)
    (prepared : query.prepareProvisionQualifiedMembers facts.participant = .ok plan) :
    query.evaluate facts = plan.evaluate facts := by
  cases selected : query.hasSelectedProvision with
  | false =>
    simp [SourceQuery.prepareProvisionQualifiedMembers, SourceQuery.validatedOrigins?, selected] at prepared
  | true =>
    change (if query.hasSelectedProvision && query.hasSelectedProvision then
      (do let actual ← query.prepareProvisionQualifiedMembers facts.participant
          actual.evaluate facts)
      else .error .invalidScope) = plan.evaluate facts
    simp [selected, prepared]; rfl

/-- Resolve only the actual nominal alternatives governed by the selected
argument member and role. The underlying geometry is shared with the
ordinary nominal and qualified case projections. -/
def ClauseTree.qualifiedAlternatives? (tree : ClauseTree Component)
    (argument : SourceArgumentBinding) (owner : SourceBinding (Option ObjectId))
    (role : UD.DepRel) : Option (List SourceNominalMember) := do
  let [geometry] := argument.nominalStructure.filter (fun member =>
    member.headBinding == some owner || member.attachments.any (fun edge =>
      edge.appositionScope.isNone && edge.facet == some (.bound owner))) | none
  let root ← geometry.headBinding
  -- Revalidate the whole actual argument once, even for a nested owner.
  let _ ← tree.nominalMemberDependents? argument root role
  let actual := geometry.attachments.filter (fun edge => edge.role == role &&
    edge.governed == some owner && edge.governedSource == owner.source && edge.appositionScope.isNone)
  let paths := (actual.map (·.attachment)).eraseDups
  guard (!paths.isEmpty)
  let groups ← paths.mapM fun path => do
    let some node := tree.subtreeAt path | none
    let group ← ClauseTree.nominalArgumentBindings? node
    let members := group.geometry.map (·.rebase path)
    let heads ← members.mapM (·.headBinding)
    let expected ← (actual.filter (·.attachment == path)).mapM fun edge => do
      let some (.bound binding) := edge.facet | none
      return binding
    guard (heads == expected)
    return members
  return groups.flatten

/-- A structural branch selection follows a named grammatical argument,
then zero or more uniquely attached nominal roles to its qualified owner.
This is a case query over the actual source, not an author-maintained routing table. -/
structure QualifiedPredicateBranchCase where
  argumentRole : UD.DepRel
  ownerRoles : List UD.DepRel := []
  qualificationRole : UD.DepRel
  qualification : QualifiedNominalSelectionCase

structure QualifiedPredicateBranchReport where
  frame : SourcePredicateFrame
  subject : SourceBinding (Option ObjectId)
  owner : SourceBinding (Option ObjectId)
  alternatives : List QualifiedNominalSelectionReport
  applicability : FactStatus
  deriving BEq

/-- Read the complete actual owner group at a selected nominal role. An
unbound edge is not silently omitted; source occurrence, not legal identity,
distinguishes repeated members. -/
def SourceNominalMember.ownersAtChecked (geometry : SourceNominalMember)
    (root : SourceBinding (Option ObjectId)) (role : UD.DepRel) :
    Except ConditionError (List (SourceBinding (Option ObjectId))) := do
  unless geometry.headBinding == some root || geometry.attachments.any (fun edge =>
      edge.appositionScope.isNone && edge.facet == some (.bound root)) do
    throw .invalidScope
  let edges := geometry.attachments.filter (fun edge =>
    edge.role == role && edge.governedSource == root.source &&
    edge.governed == some root && edge.appositionScope.isNone)
  edges.mapM fun edge => do
    let some (.bound child) := edge.facet | throw .invalidScope
    return child

def SourceNominalMember.ownerAlongFromChecked (geometry : SourceNominalMember)
    (root : SourceBinding (Option ObjectId)) (roles : List UD.DepRel) :
    Except ConditionError (Option (SourceBinding (Option ObjectId))) :=
  roles.foldlM (fun current role => do
    let some owner := current | return none
    match ← geometry.ownersAtChecked owner role with
    | [] => return none
    | [child] => return some child
    | _ => throw .invalidScope) (some root)

def SourceNominalMember.ownerAlongChecked (geometry : SourceNominalMember)
    (roles : List UD.DepRel) : Except ConditionError (Option (SourceBinding (Option ObjectId))) := do
  let some root := geometry.headBinding | throw .invalidScope
  geometry.ownerAlongFromChecked root roles

def SourceNominalMember.ownerAlong? (geometry : SourceNominalMember)
    (roles : List UD.DepRel) : Option (SourceBinding (Option ObjectId)) :=
  (geometry.ownerAlongChecked roles).toOption.join

def QualifiedPredicateBranchCase.assess (facts : QualifiedPredicateBranchCase)
    (tree : ClauseTree Component) (frame : SourcePredicateFrame) :
    Except ConditionError QualifiedPredicateBranchReport := do
  let some argument := frame.argumentAt? facts.argumentRole | throw .invalidScope
  let [geometry] := argument.nominalStructure | throw .invalidScope
  let some subject := geometry.headBinding | throw .invalidScope
  let some owner := geometry.ownerAlong? facts.ownerRoles | throw .invalidScope
  let some alternatives := tree.qualifiedAlternatives? argument owner facts.qualificationRole | throw .invalidScope
  let reports ← alternatives.mapM (facts.qualification.assess tree)
  let applicability ← if alternatives.any (fun member => !member.choiceScopes.isEmpty) then
    let paired := alternatives.zip reports
    unless paired.all (fun (member, report) => some report.member == member.headBinding) do
      throw .invalidScope
    let some result := SourceNominalMember.evaluateChoiceObservations?
      (paired.map fun (member, report) => (member, report.status)) | throw .invalidScope
    pure result
  else pure (FactStatus.any (reports.map (·.status)))
  return ⟨frame,subject,owner,reports,applicability⟩

instance : SourceQueryEvaluation (List SourcePredicateFrame) QualifiedPredicateBranchCase
    (Except ConditionError (List QualifiedPredicateBranchReport)) where
  localOccurrence := true
  evaluate query facts := do
    let frames ← query.validatedPredicateFrames
    frames.mapM (facts.assess query.tree)

/-- Unknown branches must not be discarded to manufacture uniqueness. -/
private def QualifiedPredicateBranchReport.uniqueApplicable?
    (reports : List QualifiedPredicateBranchReport) (predicate : Option ObjectId) :
    Option QualifiedPredicateBranchReport := do
  let candidates := reports.filter (fun report =>
    predicate.all (fun action => report.frame.predicate == some action))
  guard (candidates.all (fun report => report.applicability != .undetermined))
  let [selected] := candidates.filter (·.applicability == .established) | none
  return selected

def QualifiedPredicateBranchCase.select (facts : QualifiedPredicateBranchCase)
    (query : SourceQuery Component (List SourcePredicateFrame))
    (predicate : Option ObjectId := none) : Option QualifiedPredicateBranchReport := do
  let reports ← (query.evaluate facts).toOption
  QualifiedPredicateBranchReport.uniqueApplicable? reports predicate

/-- The already selected native source has the same validated frame and
branch evaluator. No author collection of predicate frames is required. -/
def QualifiedPredicateBranchCase.selectNative (facts : QualifiedPredicateBranchCase)
    (source : NativeSentenceSource) (predicate : Option ObjectId := none) :
    Option QualifiedPredicateBranchReport := do
  let frames ← source.predicateFrames?
  let reports ← (frames.mapM (facts.assess source.tree)).toOption
  QualifiedPredicateBranchReport.uniqueApplicable? reports predicate

end CnLaw.Syntax
