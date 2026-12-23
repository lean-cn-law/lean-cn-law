import CnLaw.Syntax.SharedAdjunct
import CnLaw.Kernel.RulePair
import CnLaw.Kernel.Norm
import CnLaw.Syntax.Projection

/-! Compile the explicitly marked part of a realized clause tree.
A lexical spelling, review sentence or mere grammatical edge is not an executable condition. -/
namespace CnLaw.Syntax

open CnLaw.Organization

inductive ConditionError where
  | invalidScope | incompatibleEffects
  | missingRoot | missingOperand | ungroupedOperands | nonLeafOperand
  | unresolvedInput (key : Lean.Name) | duplicateInput
  deriving DecidableEq, Repr

open Objects (ObjectId)

/-- A prohibition can safeguard a right or constrain a power. The link needs
its own dated evidence. Its absence says nothing about the base rule alone. -/
def RelationClaims.linkedProhibition {Instant Facts : Type}
    (expected : NKind)
    (base : RulePair.Rule (FactStatus × FactStatus) (NKind × ObjectId) FactStatus)
    (restriction : Except ConditionError
      (RulePair.Rule Facts (NKind × ObjectId) FactStatus))
    (category : ObjectId)
    (inputs : FactStatus → ObjectId → ObjectId → (ObjectId → ObjectId → FactStatus) →
      (ObjectId → ObjectId → ObjectId → FactStatus) →
      (ObjectId → ObjectId → Objects.ObjectRef → ObjectId → FactStatus) → Facts)
    (evidence : RelationClaims.EvidenceAt Instant) (holder : ObjectId) :
    Except ConditionError (Except FactStatus (ObjectId × (NKind × ObjectId) ×
      (NKind × ObjectId) × (ObjectId → FactStatus))) := do
  let ban ← restriction
  let key : ObjectId ← match expected with
    | .right => pure ⟨"relation.safeguards"⟩
    | .power => pure ⟨"relation.restricts"⟩
    | _ => throw ConditionError.incompatibleEffects
  unless base.effect.1 == expected && ban.effect.1 == .prohibition do
    throw ConditionError.incompatibleEffects
  let scope := if evidence.hasUniqueMeaning base.effect.2 && evidence.hasUniqueMeaning ban.effect.2 then
      ((evidence.answer key [(⟨"role.interest"⟩, base.effect.2),
        (⟨"role.prohibited-action"⟩, ban.effect.2),
        (⟨"role.holder-category"⟩, category)]).map FactStatus.ofBool).getD .undetermined
    else FactStatus.undetermined
  let identity := fun who kind =>
    ((evidence.classificationAt Objects.RelationClaims.identitySystem who kind).map
      FactStatus.ofBool).getD .undetermined
  let observed := fun who event roles action =>
    ((evidence.answer action ((⟨"role.holder"⟩, who) :: (⟨"role.event"⟩, event) :: roles)).map
      FactStatus.ofBool).getD .undetermined
  return (base.conclusion (scope, identity holder category)).map fun interest =>
    (holder, interest, ban.effect, fun event => ban.activeStatus (inputs scope holder event identity
      (fun who e => observed who e [])
      (fun who e org => match org with
        | .category system kind => observed who e
            [(⟨"role.authoritySystem"⟩, system), (⟨"role.authority"⟩, kind)]
        | .object id => observed who e [(⟨"role.authorityObject"⟩, id)]
        | .unidentified => fun _ => .undetermined)))

/-- A source fact may be evaluated against any evidence context. Missing facts stay unknown. -/
structure CompiledCondition (Facts : Type) where
  evaluate : Facts → FactStatus
  inputs : List Lean.Name

private def combineCondition (group : ConditionGrouping)
    (first : CompiledCondition Facts) (rest : List (CompiledCondition Facts)) :
    CompiledCondition Facts :=
  match group with
  | .not inner =>
    let positive := combineCondition inner first rest
    ⟨fun facts => (positive.evaluate facts).not, positive.inputs⟩
  | .all | .any =>
    let evaluate := fun facts =>
      rest.foldl (fun status operand =>
        if group == .any then status.or (operand.evaluate facts) else status.and (operand.evaluate facts))
        (first.evaluate facts)
    ⟨evaluate, first.inputs ++ rest.flatMap (·.inputs)⟩

/-- Use exactly the same three-valued fold in binary projections and syntax. -/
def ConditionGrouping.combinePair (group : ConditionGrouping) (a b : FactStatus) : FactStatus :=
  (combineCondition (Facts := Unit) group ⟨fun _ => a, []⟩ [⟨fun _ => b, []⟩]).evaluate ()

/-- A distributive modifier is a condition of the group directly governing
it. Reuse the same occurrence paths as the sentence projection. A marker
buried inside a single conjunct cannot govern the other members. -/
private def ClauseTree.validConditionScopes (tree : ClauseTree Component) : Bool := Id.run do
  let nodes := tree.positionedSubtrees
  let scopes := nodes.filterMap fun (path, part) =>
    if part.value.terminal?.isNone && part.value.cat.conditionInput.isSome then
      some path.toList
    else none
  if scopes.isEmpty then return true
  let some projected := tree.layout.tree? (tree.components.map (·.text)) | return false
  let edges := projected.sharedAdjunctAttachments
  return scopes.all fun path =>
    nodes.any (fun (address, parent) =>
      address.toList == path.dropLast && parent.value.cat.conditionGrouping.isSome) &&
    edges.any (fun edge => edge.source == path && edge.distribution == .distributive)

/-- Unmarked syntax with one condition simply passes it through. Unmarked syntax
with multiple conditions is ambiguous, never silently interpreted as an AND. The
caller resolves source anchors into typed fact queries, not token strings. -/
def ClauseTree.compileCondition (tree : ClauseTree Component)
    (fact : Lean.Name → Option (Facts → FactStatus)) :
    Except ConditionError (CompiledCondition Facts) := do
  unless tree.validConditionScopes do throw .invalidScope
  let compiled := tree.fold fun label children => do
    let resolved : List (Option (CompiledCondition Facts)) ← children.mapM id
    let parts := resolved.filterMap id
    if let some (.conditional, support, focus) := label.cat.link then
      let (some i, some j) := (support, focus) | throw .invalidScope
      unless i != j && j < resolved.length && parts.length == 1 &&
          (resolved[i]?).any Option.isSome do throw .invalidScope
    let note := label.cat.note
    let group := label.cat.conditionGrouping
    if let some name := label.cat.conditionInput then
      if let .phrase _ .adjunction := label then
        -- The scope and its one typed word are the same input. Consume
        -- the already resolved fact once, only inside its own modifier.
        let [part] := parts | throw .nonLeafOperand
        unless group.isNone && part.inputs == [name] &&
            note.any (·.adjunctDistribution == .distributive) do throw .invalidScope
        return some part
      unless label.terminal?.isSome && parts.isEmpty && group.isNone do throw .nonLeafOperand
      let some resolve := fact name | throw (.unresolvedInput name)
      return some ⟨resolve, [name]⟩
    match group, parts with
    | some _, [] => throw .missingOperand
    | some grouping, first :: rest => return some (combineCondition grouping first rest)
    | none, [] => return none
    | none, [only] => return some only
    | none, _ => throw .ungroupedOperands
  match ← compiled with
  | none => throw .missingRoot
  | some condition =>
      unless condition.inputs.eraseDups.length == condition.inputs.length do throw .duplicateInput
      return condition


/-- Compile in source order and check all required inputs. A moved operand
or an unavailable source model cannot silently drop one of the readers. -/
def ClauseTree.compileInputs (tree : ClauseTree Component)
    (readers : List (Lean.Name × (Facts → FactStatus))) :
    Except ConditionError (CompiledCondition Facts) := do
  let result ← tree.compileCondition fun key => readers.lookup key
  unless result.inputs == readers.map Prod.fst do throw .missingOperand
  return result

/-- A nonempty positional evidence interface. The index counts the
remaining inputs after the first, so a single input is just a status. -/
def EvidenceTuple : Nat → Type
  | 0 => FactStatus
  | n + 1 => FactStatus × EvidenceTuple n

private def tupleReaders (first : Lean.Name) (rest : List Lean.Name) :
    List (Lean.Name × (EvidenceTuple rest.length → FactStatus)) :=
  match rest with
  | [] => [(first, id)]
  | next :: names =>
    (first, Prod.fst) :: (tupleReaders next names).map fun (key, read) =>
      (key, fun facts => read facts.2)

/-- Check the caller's positional contract against the realized tree.
The names fix the meaning of the caller's slots independently of the
selected edition. Never assign slots by walking an unchecked tree. -/
def ClauseTree.compileTuple (tree : ClauseTree Component)
    (first : Lean.Name) (rest : List Lean.Name) :
    Except ConditionError (CompiledCondition (EvidenceTuple rest.length)) :=
  tree.compileInputs (tupleReaders first rest)

/-- Compile the tree once, leaving the evidence context open. The observation
may use a dated relation, an authority check or a computed comparison.
An unresolved reference stays visible in the plan and is unknown when read.
Malformed scopes and repeated keys still fail during compilation. -/
def ClauseTree.conditionPlan (tree : ClauseTree Component)
    (resolve : Facts → Lean.Name → Option FactStatus) :
    Except ConditionError (CompiledCondition Facts) :=
  tree.compileCondition fun key => some fun facts => (resolve facts key).getD .undetermined

/-- Apply a condition to the participant and the action–object pairs of a
governed coordination. A different participant or event domain is outside
the rule, independently of what the evidence provider would answer. -/
def CompiledCondition.inScope [BEq Actor] [BEq Action] [BEq Matter]
    (plan : CompiledCondition Facts) (subject : Actor)
    (members : List (Action × Matter × Qualifiers))
    (actor : Actor) (action : Action) (matter : Matter) (facts : Facts) : Option FactStatus :=
  if actor == subject && members.any (fun entry => entry.1 == action && entry.2.1 == matter)
  then some (plan.evaluate facts) else none

/-- The caller has already evaluated this input in the selected context.
It may itself be the applicability of a provision with no other conditions. -/
def CompiledCondition.fact : CompiledCondition FactStatus := ⟨id, []⟩

/-- When the premise is another rule, keep its own applicability and
exceptions. The conclusion of the new rule is independent of its effect. -/
def CompiledCondition.ofRule (rule : RulePair.Rule Facts Effect FactStatus) :
    CompiledCondition Facts :=
  ⟨rule.activeStatus, []⟩

/-- Combine observations from independent parts of the same case using
the relation bound to their governing node. Each side keeps its own
evidence type and source keys. -/
def CompiledCondition.combine (left : CompiledCondition A)
    (link : FactStatus → FactStatus → FactStatus) (right : CompiledCondition B) :
    CompiledCondition (A × B) :=
  ⟨fun facts => link (left.evaluate facts.1) (right.evaluate facts.2),
    left.inputs ++ right.inputs⟩

/-- Read a requirement from a larger case without changing its input identities.
The same case can provide distinct evidence for the main plan and its exception. -/
def CompiledCondition.contramap (plan : CompiledCondition Facts) (read : Case → Facts) :
    CompiledCondition Case :=
  ⟨plan.evaluate ∘ read, plan.inputs⟩

/-- Both observations must be made in the same context. The caller
provides a single case reader, already scoped to the event and parties. -/
def CompiledCondition.sameCase (left : CompiledCondition Facts)
    (link : FactStatus → FactStatus → FactStatus) (right : CompiledCondition Facts) :
    CompiledCondition Facts :=
  (left.combine link right).contramap fun facts => (facts, facts)

/-- Combine a separately observed fact with a requirement. Use the same
operation as the tree, with the original nesting and three-valued logic. -/
def CompiledCondition.prepend (plan : CompiledCondition Facts) (group : ConditionGrouping) :
    CompiledCondition (FactStatus × Facts) :=
  CompiledCondition.fact.combine group.combinePair plan

/-- Refine the first observation by its bound binary relation. Keep the
remaining observations in their existing order, without regrouping them or
introducing a new source condition. -/
def CompiledCondition.splitFirst (plan : CompiledCondition (FactStatus × Facts))
    (link : FactStatus → FactStatus → FactStatus) :
    CompiledCondition (FactStatus × FactStatus × Facts) :=
  plan.contramap fun facts => (link facts.1 facts.2.1, facts.2.2)

/-- Supply evidence for the actual bound participant in this interpretation.
The caller still controls time, identity and the observation itself. -/
def CompiledCondition.atNode {α : Type} (plan : CompiledCondition Facts) (node : α) :
    CompiledCondition (α → Facts) :=
  plan.contramap fun observe => observe node

/-- Evaluate the same plan at each selected member. Only the bound
interpretation determines how to combine the resulting observations. -/
def CompiledCondition.atNodes {α : Type} (plan : CompiledCondition Facts)
    (nodes : List α) (reduce : List FactStatus → FactStatus) :
    CompiledCondition (α → Facts) :=
  ⟨fun observe => reduce (nodes.map fun key => (plan.atNode key).evaluate observe), plan.inputs⟩

/-- Restrict any compiled requirement to a separately established scope.
Preserve the operand identities and keep the actual evidence as the second
input. Scope alone cannot establish that evidence. -/
def CompiledCondition.withScope (plan : CompiledCondition Facts) :
    CompiledCondition (FactStatus × Facts) :=
  plan.prepend .all

/-- A plan may require a particular interpretation of its source. When
that reading is unavailable, its facts cannot decide the question. Keep
the input identities for review without claiming the rule is inapplicable. -/
def CompiledCondition.underReading (plan : CompiledCondition Facts) (supported : Bool) :
    CompiledCondition Facts :=
  if supported then plan else { plan with evaluate := fun _ => .undetermined }

/-- Apply the effect selected by the interpretation to the compiled
condition. Scope, actor and case checks come from the same observation.
An absent exception clause imposes no block. A declared exception is
evaluated in exactly the same context, preserving unresolved evidence. -/
def CompiledCondition.toRule (plan : CompiledCondition Facts)
    (effect : Effect) (scope : Facts → List FactStatus := fun _ => [])
    (exceptionPlan : Option (CompiledCondition Facts) := none) :
    RulePair.Rule Facts Effect FactStatus where
  applies facts := (scope facts).foldr FactStatus.and (plan.evaluate facts)
  blocked facts := match exceptionPlan with
    | none => .negated
    | some plan => plan.evaluate facts
  effect := effect

end CnLaw.Syntax
