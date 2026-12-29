import Std.Data.TreeSet.Basic
import CnLaw.Kernel.Syntax.Source.Program
import CnLaw.Kernel.Temporal.Edition.Index

/-! Static source trees. The compiler emits postorder rows, never executable
readers. Grammar and payload are parameters so the evidence layer imports
neither the review language nor the elaborator. -/
namespace CnLaw.Syntax.Static

open CnLaw.Organization CnLaw.LawSource

/-- Offsets are character offsets in the selected quotation, end exclusive.
IDs are postorder indices local to one realized shape. -/
structure Occurrence (Grammar Value : Type) where
  row : Row Grammar Value
  first : Nat
  stop : Nat
  start : Nat
  children : List Nat

structure Index (Grammar Value : Type) where
  nodes : Array (Occurrence Grammar Value) := #[]
  named : Std.TreeMap Lean.Name Nat Lean.Name.cmp := {}
  terms : Std.TreeMap Lean.Name (List Nat) Lean.Name.cmp := {}
  text : String := ""

private structure State (Grammar Value : Type) extends Index Grammar Value where
  stack : List Nat := []
  offset : Nat := 0
  pieces : List String := []

variable {Grammar Value : Type}

private def push (s : State Grammar Value) (row : Row Grammar Value) :
    Option (State Grammar Value) := do
  let id := s.nodes.size
  let mut names := s.named
  for key in row.names do
    guard (!names.contains key)
    names := names.insert key id
  let mut terms := s.terms
  for key in row.exports do
    terms := terms.insert key (id :: terms.getD key [])
  let (first, start, stop, pieces, children, rest) ← match row.shape with
    | .token word => do
      guard (!word.isEmpty)
      pure (s.offset, id, s.offset + word.length, word :: s.pieces, [], s.stack)
    | .branch arity => do
      let children := (s.stack.take arity).reverse
      let some child := children.head? | none
      guard (children.length == arity)
      let some node := s.nodes[child]? | none
      pure (node.first, node.start, s.offset, s.pieces, children, s.stack.drop arity)
  let node := { row, first, start, stop, children : Occurrence Grammar Value }
  return { nodes := s.nodes.push node, named := names, terms, offset := stop, pieces, stack := id :: rest }

/-- Right association keeps kernel reduction linear in the number of bytes
appended. Compiled code uses the library's growable buffer instead. -/
private def joinPieces (xs : List String) : String := xs.foldr (· ++ ·) ""

@[csimp] private theorem joinPieces_eq : joinPieces = String.join := by
  funext xs
  unfold joinPieces
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.foldr_cons, ih, String.join_cons]

/-- Check one structural change once. Missing, duplicate and dangling
occurrences cannot silently acquire a field binding. -/
def prepare (rows : Program Grammar Value) : Option (Index Grammar Value) := do
  let s ← rows.foldlM push ({} : State Grammar Value)
  let [_] := s.stack | none
  return { s.toIndex with text := joinPieces s.pieces.reverse }

/-- A prepared structural witness can be shared across many editions.
No authority or current source address is inferred from the shared text. -/
structure Prepared (Grammar Value : Type) where
  rows : Program Grammar Value
  index : Index Grammar Value
  checked : prepare rows = some index

def certify (rows : Program Grammar Value) : Option (Prepared Grammar Value) :=
  match h : prepare rows with
  | none => none
  | some index => some ⟨rows, index, h⟩

/-- The independent corpus lookup is keyed by logical identity AND edition.
It supplies the actual printed provision, even when numbering changed. -/
structure Site where
  identity : ProvisionId
  position : TextPosition
  address : ArticlePosition
  source : SourceText
  deriving DecidableEq

def Site.matches (site : Site) (key : ProvisionId) (ref : Edition.Reference) : Bool :=
  site.identity == key && site.position.article == site.source.provision.article &&
  !site.position.corpusId.isEmpty && !site.position.sha256.isEmpty &&
  site.position.path.all (· > 0) &&
  site.source.provision.law == .registered ref.instrument &&
  site.source.provision.edition == ref.key &&
  site.address.key == site.source.provision.paragraph &&
  match site.address with
  | .article => true
  | .paragraph p => !p.isEmpty && !p.toList.any (fun c => c == '.' || c == '[' || c == ']')
  | .sentence p n path =>
    !p.isEmpty && !p.toList.any (fun c => c == '.' || c == '[' || c == ']') &&
    n > 0 && path.all (· > 0)

structure Record (Grammar Value : Type) where
  site : Site
  tree : Prepared Grammar Value

inductive Failure where
  | outside | missingEvidence | conflict | absent | wrongSource | invalidTree | missingField
  deriving DecidableEq, Repr

/-- Only independent records may establish the address and semantic plan.
A raw imported tree cannot supply its own authority. -/
structure Archive (EditionId Grammar Value : Type) where
  reference : EditionId → Option Edition.Reference
  corpus : ProvisionId → Edition.Reference → Option Site
  record : ProvisionId → EditionId → Except Failure (Record Grammar Value)
  /-- The defining provision and canonical term key are independent of
  where a possibly shortened reference was printed. -/
  targets : ProvisionId → EditionId → Lean.Name → List (ProvisionId × Lean.Name) := fun _ _ _ => []

  /-- A shared definition is not a citation. Resolving a model grants
  no claim that the place where it was defined is currently in force. -/
  model : ProvisionId → EditionId → Lean.Name → Except Failure Value := fun _ _ _ => .error .missingEvidence

variable {E : Type}

def verify (archive : Archive E Grammar Value) (key : ProvisionId)
    (ref : Edition.Reference) (record : Record Grammar Value) : Bool :=
  record.site.matches key ref &&
  archive.corpus key ref == some record.site &&
  record.tree.index.text == record.site.source.quotation

structure Selected (archive : Archive E Grammar Value) (key : ProvisionId) where
  edition : E
  ref : Edition.Reference
  record : Record Grammar Value
  identified : archive.reference edition = some ref
  registered : archive.record key edition = .ok record
  verified : verify archive key ref record = true

/-- Consume the existing window decision without consulting any other
edition. Only the unique case invokes a source reader. -/
def select (archive : Archive E Grammar Value) (key : ProvisionId) :
    Edition.WindowLookup E → Except Failure (Selected archive key)
  | .outsideRecordedPeriods => .error .outside
  | .incompleteEvidence => .error .missingEvidence
  | .conflictingVersions => .error .conflict
  | .unique edition ref =>
    if agreed : archive.reference edition = some ref then
      match h : archive.record key edition with
      | .error issue => .error issue
      | .ok record =>
        if ok : verify archive key ref record = true then .ok ⟨edition, ref, record, agreed, h, ok⟩
        else .error .wrongSource
    else .error .wrongSource

variable {archive : Archive E Grammar Value} {key : ProvisionId}

theorem Selected.corpus_exact (s : Selected archive key) :
    archive.corpus key s.ref = some s.record.site := by
  have h := s.verified
  simp only [verify, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

/-- Arbitrary external data must match the full selected program, including
all annotation identities, scope edges and positions. No digest shortcut. -/
def validate [DecidableEq Grammar] [DecidableEq Value] (s : Selected archive key)
    (site : Site) (rows : Program Grammar Value) : Bool :=
  decide (site = s.record.site ∧ rows = s.record.tree.rows)

theorem validate_exact [DecidableEq Grammar] [DecidableEq Value] (s : Selected archive key)
    (site : Site) (rows : Program Grammar Value) :
    validate s site rows = true ↔ site = s.record.site ∧ rows = s.record.tree.rows := by
  simp [validate]

/-- Queries are indexed by the precise selection. A pointer cannot be
replayed against an unrelated tree, even one with the same words. -/
structure Hit (s : Selected archive key) (name : Lean.Name) where
  id : Nat
  node : Occurrence Grammar Value
  bound : s.record.tree.index.named[name]? = some id
  located : s.record.tree.index.nodes[id]? = some node

def query (s : Selected archive key) (name : Lean.Name) : Except Failure (Hit s name) :=
  match h : s.record.tree.index.named[name]? with
  | none => .error .missingField
  | some id =>
    match found : s.record.tree.index.nodes[id]? with
    | none => .error .invalidTree
    | some node => .ok ⟨id, node, h, found⟩

structure Evidence where
  site : Site
  name : Lean.Name
  id : Nat
  first : Nat
  stop : Nat
  deriving DecidableEq

variable {s : Selected archive key} {name : Lean.Name}

def evidence (hit : Hit s name) : Evidence :=
  ⟨s.record.site, name, hit.id, hit.node.first, hit.node.stop⟩

theorem evidence_exact (hit : Hit s name) :
    archive.corpus key s.ref = some (evidence hit).site ∧
    s.record.tree.index.nodes[(evidence hit).id]? = some hit.node :=
  ⟨s.corpus_exact, hit.located⟩

/-- Point selection delegates all precision and conflict rules to the
existing index. No history traversal or eager source-term projection. -/
def selectAt {Time : Type} [DecidableEq E] [LT Time]
    [DecidableRel ((· < ·) : Time → Time → Prop)] [clock : TemporalValidity.BoundaryClock Time]
    (db : Archive E Grammar Value) (identity : ProvisionId)
    (windows : Edition.WindowIndex E Time) (point : TemporalValidity.LegalBoundary clock.basis) :=
  select db identity (windows.selectionAtObservation point)

/-- Explicit bulk path for an independently supplied list of claimed versions.
Do not use this to authorize a point query. -/
def audit (db : Archive E Grammar Value) (identity : ProvisionId)
    (claims : List (Edition.WindowLookup E)) : Except Failure Unit := do
  if claims.isEmpty then throw .missingEvidence
  for claim in claims do
    let _ ← select db identity claim
  return ()

abbrev Facts := Lean.Name → FactStatus

/-- Interpret only the selected constituent. Its postorder slice is closed
under children. A phrase input cannot hide another condition or group. -/
private def combine {Result : Type} (atom : Lean.Name → Facts → Result)
    (group : ConditionGrouping → Result → List Result → Result)
    (row : Row Grammar Value) (children : List (CompiledCondition Facts Result)) :
    Except ConditionError (Option (CompiledCondition Facts Result)) := do
  match row.input with
  | some input =>
    if row.group.isSome || !children.isEmpty then throw .nonLeafOperand
    return some ⟨atom input, [input]⟩
  | none =>
    let operation := match row.group, children with
      | none, _ :: _ :: _ => some ConditionGrouping.all
      | op, _ => op
    CompiledCondition.ofChildren group operation children

private structure Scope (Result : Type) where
  premise : CompiledCondition Facts Result
  exceptionPlan : Option (CompiledCondition Facts Result) := none

private def Scope.active (plan : Scope Result)
    (withException : Result → Result → Result) : CompiledCondition Facts Result :=
  match plan.exceptionPlan with
  | none => plan.premise
  | some exceptionPlan =>
    ⟨fun facts => withException (plan.premise.evaluate facts) (exceptionPlan.evaluate facts),
      plan.premise.inputs ++ exceptionPlan.inputs⟩

private def scopeAtUsingLocated {Result : Type} (atom : Lean.Name → Facts → Result)
    (group : ConditionGrouping → Result → List Result → Result)
    (withException : Result → Result → Result)
    (id : Nat) (root : Occurrence Grammar Value)
    (_located : s.record.tree.index.nodes[id]? = some root) :
    Except ConditionError (Option (Scope Result)) := do
  -- Walk backwards over postorder spans. An independent subtree occupies
  -- one child slot but its own conditions belong to its own query.
  let mut stop := id + 1
  let mut active := []
  let mut excluded : Std.TreeMap Nat Nat := {}
  for _ in List.range (stop - root.start) do
    if stop <= root.start then break
    let i := stop - 1
    let some node := s.record.tree.index.nodes[i]? | throw .invalidScope
    active := (i, node) :: active
    if i != id && node.row.use == .independent then
      excluded := excluded.insert node.start i
      stop := node.start
    else stop := i
  let mut stack : List (Use × Option (Scope Result)) := []
  for (i, node) in active do
    if i != id && node.row.use == .independent then
      stack := (.independent, none) :: stack
      continue
    let n := node.children.length
    let mut parts := []
    let mut exceptionPlan := none
    for (role, child) in stack.take n do
      match role, child with
      | .premise, some plan => parts := plan.active withException :: parts
      | .exception, some plan =>
        if exceptionPlan.isSome then throw .ungroupedOperands
        exceptionPlan := some (plan.active withException)
      | .exception, none => throw .missingOperand
      | _, _ => pure ()
    if let some input := node.row.input then
      let some target := s.record.tree.index.named[input]? | throw (.unresolvedInput input)
      if target < node.start || target > i then throw .invalidScope
      if let some (_, hi) := excluded.getEntryLE? target then
        if target <= hi then throw .invalidScope
    let plan ← combine atom group node.row parts
    if plan.isNone && exceptionPlan.isSome then throw .missingOperand
    let scope := plan.map fun premise => { premise, exceptionPlan : Scope Result }
    stack := (node.row.use, scope) :: stack.drop n
  let [(_, result)] := stack | throw .invalidScope
  let some result := result | return none
  let mut seen : Std.TreeSet Lean.Name Lean.Name.cmp := {}
  for input in (result.active withException).inputs do
    if seen.contains input then throw .duplicateInput
    seen := seen.insert input
  return some result


private def scopeAtUsing {Result : Type} (atom : Lean.Name → Facts → Result)
    (group : ConditionGrouping → Result → List Result → Result)
    (withException : Result → Result → Result)
    (hit : Hit s name) : Except ConditionError (Scope Result) := do
  let some plan ← scopeAtUsingLocated atom group withException hit.id hit.node hit.located |
    throw .missingRoot
  return plan

/-- The same condition fold over one proven actual occurrence. A well-formed
condition-free constituent is none; malformed inputs still fail closed. -/
def interpretAssessmentAt (id : Nat) (node : Occurrence Grammar Value)
    (located : s.record.tree.index.nodes[id]? = some node) :
    Except ConditionError (Option (CompiledCondition Facts ConditionAssessment)) :=
  (scopeAtUsingLocated (fun input facts => ConditionAssessment.atom input (facts input))
    ConditionAssessment.group ConditionAssessment.withException id node located).map
      (Option.map fun plan => plan.active ConditionAssessment.withException)

private def scopeAt (hit : Hit s name) : Except ConditionError (Scope FactStatus) :=
  scopeAtUsing (fun input facts => facts input) ConditionGrouping.evaluate
    (fun premise exception => premise.and exception.not) hit

def interpret (hit : Hit s name) : Except ConditionError (CompiledCondition Facts) :=
  (scopeAt hit).map fun plan => plan.active (fun premise exception => premise.and exception.not)

/-- Optional structured assessment uses exactly the same source traversal
as the status-only rule; no second set of attachment or scope rules. -/
def interpretAssessment (hit : Hit s name) :
    Except ConditionError (CompiledCondition Facts ConditionAssessment) :=
  (scopeAtUsing (fun input facts => ConditionAssessment.atom input (facts input))
    ConditionAssessment.group ConditionAssessment.withException hit).map
      fun plan => plan.active ConditionAssessment.withException

/-- This interface retains arbitrary facts. Neither a missing condition nor
invalid syntax is an adverse factual observation. -/
def evaluate (hit : Hit s name) (facts : Facts) : Except ConditionError FactStatus :=
  (interpret hit).map fun plan => plan.evaluate facts

theorem evaluate_of_plan (hit : Hit s name) (plan : CompiledCondition Facts)
    (h : interpret hit = .ok plan) (facts : Facts) :
    evaluate hit facts = .ok (plan.evaluate facts) := by
  rw [evaluate, h]
  rfl

/-- A generic payload is not automatically an eligible rule effect. -/
class RuleEffect (V : Type) where
  extract : V → Option V

/-- Only the selected node supplies the effect. The rule and the trigger
share the same selection and admit arbitrary fact assignments. -/
def rule [RuleEffect Value] (hit : Hit s name) : Except ConditionError (RulePair.Rule Facts Value FactStatus) := do
  let some effect := hit.node.row.value.bind RuleEffect.extract | throw .incompatibleEffects
  let plan ← scopeAt hit
  return plan.premise.toRule effect (exceptionPlan := plan.exceptionPlan)

theorem rule_active [RuleEffect Value] (hit : Hit s name) (effect : Value) (facts : Facts)
    (he : hit.node.row.value.bind RuleEffect.extract = some effect) :
    (rule hit).map (fun r => r.activeStatus facts) = evaluate hit facts := by
  unfold rule evaluate interpret
  rw [he]
  cases scopeAt hit with
  | error => rfl
  | ok plan =>
    cases plan with
    | mk premise exceptionPlan =>
      cases exceptionPlan with
      | some => rfl
      | none =>
        change (Except.ok ((premise.evaluate facts).and FactStatus.negated.not) :
          Except ConditionError FactStatus) = .ok (premise.evaluate facts)
        cases premise.evaluate facts <;> rfl

/-- A reusable, typed field operation. The compiler supplies a name,
not a sentence-specific evaluator or a projection out of a tuple. -/
inductive Field (Grammar Value : Type) : Type → Type where
  | source : Field Grammar Value Evidence
  | grammar : Field Grammar Value Grammar
  | value : Field Grammar Value (Option Value)
  | condition : Field Grammar Value (Except ConditionError (CompiledCondition Facts))
  | norm [RuleEffect Value] : Field Grammar Value (Except ConditionError (RulePair.Rule Facts Value FactStatus))

def project (hit : Hit s name) : {α : Type} → Field Grammar Value α → α
  | _, .source => evidence hit
  | _, .grammar => hit.node.row.grammar
  | _, .value => hit.node.row.value
  | _, .condition => interpret hit
  | _, @Field.norm _ _ inst => letI := inst; rule hit

def read {α : Type} (selected : Selected archive key) (fieldName : Lean.Name)
    (field : Field Grammar Value α) : Except Failure α :=
  (query selected fieldName).map fun hit => project hit field

end CnLaw.Syntax.Static
