import Std.Data.TreeSet.Basic
import CnLaw.Kernel.Syntax.Source.Program
import CnLaw.Kernel.Syntax.Source.ParentColumn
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
  /-- One reverse edge per node; the final root uses the array size sentinel. -/
  parents : Array Nat := #[]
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
  let parents ← ParentColumn.build s.nodes (·.children)
  return { s.toIndex with parents, text := joinPieces s.pieces.reverse }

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
    n > 0 && path.all (· > 0) &&
    -- The paragraph label need not be a number (e.g. "b"). Its independently
    -- supplied structural child still fixes the sentence ordinal and tail.
    match site.position.path with
    | _ :: ordinal :: tail => ordinal == n && tail == path
    | _ => false

structure Record (Grammar Value : Type) where
  site : Site
  tree : Prepared Grammar Value

inductive Failure where
  | outside | missingEvidence | conflict | absent | wrongSource | invalidTree | missingField
  deriving DecidableEq, Repr

structure Evidence where
  site : Site
  name : Lean.Name
  id : Nat
  first : Nat
  stop : Nat
  deriving DecidableEq

/-- A shared declaration is not a legal citation. An alias can preserve a
stable identity even when its defining source is no longer effective. Only
an actual selected, independently pinned occurrence supplies `evidence`. -/
inductive ModelTraceKind where
  | atom | unchangedAlias | identityAlias | specificAlias
  | categoryAlias (system : Lean.Name) | categoryDeclaration | categorySystem | citation
  deriving DecidableEq

structure ModelTraceStep where
  owner : ProvisionId
  name : Lean.Name
  kind : ModelTraceKind
  target : Option Lean.Name := none
  targetOwner : Option ProvisionId := none
  evidence : Option Evidence := none
  deriving DecidableEq

structure ModelResolution (Value : Type) where
  value : Value
  steps : List ModelTraceStep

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
  /-- Optional provenance for the same model resolution. Raw archives may
  provide neither source provenance nor a model; absence is not a false claim. -/
  modelWithOrigin : Option (ProvisionId → EditionId → Lean.Name → Except Failure (ModelResolution Value)) := none
  /-- The reverse printed-address index preserves all active declarations.
  Failure of its schedule remains explicit. Raw archives without independent
  address evidence admit no source judgment. -/
  sourceOwners : EditionId → LawSource.Provision → Except Failure (List ProvisionId) :=
    fun _ _ => .error .missingEvidence
  /-- Actual registered structural cut, not source identity. -/
  segmentStart : ProvisionId → EditionId → Except Failure Nat :=
    fun _ _ => .error .missingEvidence

variable {E : Type}

/-- Resolve the exact selected source without loading a prepared syntax tree.
The index is a candidate locator, not an authority for the quotation. -/
def Archive.exactSource (db : Archive E Grammar Value) (choice : Edition.WindowLookup E)
    (source : LawSource.SourceText) : Except Failure Site := do
  let .unique edition ref := choice | throw .missingEvidence
  unless db.reference edition == some ref &&
      source.provision.law == .registered ref.instrument &&
      source.provision.edition == ref.key do throw .wrongSource
  let owners ← db.sourceOwners edition source.provision
  if owners.isEmpty then throw .missingEvidence
  unless owners.Nodup do throw .conflict
  -- A paragraph address may contain several distinct printed sentences.
  -- Validate every independently pinned candidate before comparing the
  -- complete quotation. An incomplete reverse roster is not uniqueness.
  let mut matchingSites := []
  for owner in owners do
    let some site := db.corpus owner ref | throw .missingEvidence
    unless site.matches owner ref && site.source.provision == source.provision do throw .wrongSource
    if site.source == source then matchingSites := site :: matchingSites
  match matchingSites with
  | [] => throw .wrongSource
  | [site] => return site
  | _ => throw .conflict

/-- The exact source reader succeeds on a genuinely unique independently
pinned printed owner. This is a proof of the existing lookup, not another
source-selection mechanism. -/
theorem Archive.exactSource_single (db : Archive E Grammar Value)
    (edition : E) (ref : Edition.Reference) (key : ProvisionId) (site : Site)
    (identified : db.reference edition = some ref)
    (law : site.source.provision.law = .registered ref.instrument)
    (version : site.source.provision.edition = ref.key)
    (owners : db.sourceOwners edition site.source.provision = .ok [key])
    (pinned : db.corpus key ref = some site)
    (siteMatch : site.matches key ref = true) :
    db.exactSource (.unique edition ref) site.source = .ok site := by
  have lawSelf : (LawSource.LawIdentity.registered ref.instrument ==
      LawSource.LawIdentity.registered ref.instrument) = true := by
    change (ref.instrument == ref.instrument) = true
    simp
  simp [Archive.exactSource,identified,law,version,owners,pinned,siteMatch,lawSelf,bind,Except.bind]
  <;> rfl

/-- Evidence uses the original observation boundary and the existing
version index. A missing clock, ambiguous version, or quotation mismatch
never supplies an affirmative source validation. -/
def Archive.sourceValidAt {Time Instant : Type} [DecidableEq E] [LT Time]
    [DecidableRel ((· < ·) : Time → Time → Prop)]
    [clock : TemporalValidity.BoundaryClock Time]
    (db : Archive E Grammar Value) (windows : Edition.WindowIndex E Time)
    (observations : TemporalValidity.EditionClock Instant)
    (source : LawSource.SourceText) (instant : Instant) : Bool :=
  match observations.boundaryAt? clock.basis instant with
  | none => false
  | some point =>
    point.legalDay == observations.legalDay instant &&
      (db.exactSource (windows.selectionAtObservation point) source).isOk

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

/-- The existing selected-source reader succeeds on the exact registered
record and independent verification. In particular, do not normalize the
entire archive to prove this dependent selection match. -/
theorem select_unique_fromRecord (archive : Archive E Grammar Value) (key : ProvisionId)
    (edition : E) (ref : Edition.Reference) (record : Record Grammar Value)
    (identified : archive.reference edition = some ref)
    (registered : archive.record key edition = .ok record)
    (verified : verify archive key ref record = true) :
    select archive key (.unique edition ref) =
      .ok (⟨edition,ref,record,identified,registered,verified⟩ : Selected archive key) := by
  simp only [select, dite_eq_left identified]
  split
  · rename_i issue wrong
    have impossible := wrong.symm.trans registered
    cases impossible
  · rename_i actual found
    have same : actual = record := Except.ok.inj (found.symm.trans registered)
    subst actual
    rw [dite_eq_left verified]

variable {archive : Archive E Grammar Value} {key : ProvisionId}

/-- Read only the immediately preceding printed sentence in this same
paragraph and edition. The reverse source roster supplies candidates;
the ordinary selected-source verifier still authenticates the record,
quotation and complete pinned structure. A missing or competing source
cannot supply a discourse antecedent. No temporal event order follows. -/
def Selected.precedingSentence (s : Selected archive key) :
    Except Failure (Σ priorKey : ProvisionId, Selected archive priorKey) := do
  let actual := s.record.site
  let .sentence label ordinal [] := actual.address | throw .wrongSource
  unless ordinal > 1 do throw .outside
  let address := ArticlePosition.sentence label (ordinal-1)
  let provision := {actual.source.provision with paragraph := address.key}
  let owners ← archive.sourceOwners s.edition provision
  let [owner] := owners | throw (if owners.isEmpty then .missingEvidence else .conflict)
  unless owner != key do throw .wrongSource
  let prior ← select archive owner (.unique s.edition s.ref)
  let site := prior.record.site
  let [paragraph,position] := actual.position.path | throw .wrongSource
  unless position == ordinal && site.address == address &&
      site.source.provision == provision &&
      site.position.corpusId == actual.position.corpusId &&
      site.position.sha256 == actual.position.sha256 &&
      site.position.article == actual.position.article &&
      site.position.path == [paragraph,ordinal-1] do throw .wrongSource
  return ⟨owner,prior⟩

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

/-- An exact, proof-carrying hit of the selected index is precisely the
ordinary query result. The legal selection and both actual map equalities
are part of the Hit's type; no arbitrary index is trusted. -/
theorem Hit.query_exact {s : Selected archive key} {name : Lean.Name} (hit : Hit s name) :
    query s name = .ok hit := by
  cases hit with
  | mk id node bound located =>
    simp only [query]
    split
    · rename_i missing
      rw [bound] at missing
      contradiction
    · rename_i actualId actualBound
      have sameId := Option.some.inj (actualBound.symm.trans bound)
      subst actualId
      split
      · rename_i missing
        rw [located] at missing
        contradiction
      · rename_i actualNode actualLocated
        have sameNode := Option.some.inj (actualLocated.symm.trans located)
        subst actualNode
        rfl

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

/-- One actual selected condition scope. Applicability and exceptions can be
observed independently without rewalking or rebuilding the source. -/
structure ConditionScope (Result : Type) where
  private mk ::
  premise : CompiledCondition Facts Result
  exceptionPlan : Option (CompiledCondition Facts Result) := none
  inputLocations : List (Lean.Name × Nat) := []

private def ConditionScope.active (plan : ConditionScope Result)
    (withException : Result → Result → Result) : CompiledCondition Facts Result :=
  match plan.exceptionPlan with
  | none => plan.premise
  | some exceptionPlan =>
    ⟨fun facts => withException (plan.premise.evaluate facts) (exceptionPlan.evaluate facts),
      plan.premise.inputs ++ exceptionPlan.inputs⟩

private def scopeAtUsingLocated {Result : Type} (index : Index Grammar Value) (atom : Lean.Name → Facts → Result)
    (group : ConditionGrouping → Result → List Result → Result)
    (withException : Result → Result → Result)
    (id : Nat) (root : Occurrence Grammar Value)
    (_located : index.nodes[id]? = some root) (collectLocations : Bool := false)
    (branchId : Option Nat := none) (groupReading : Option (Nat × ConditionGrouping) := none) :
    Except ConditionError (Option (ConditionScope Result)) := do
  if branchId.isSome && groupReading.isSome then throw .invalidScope
  -- Walk backwards over postorder spans. An independent subtree occupies
  -- one child slot but its own conditions belong to its own query.
  let mut stop := id + 1
  let mut active := []
  let mut excluded : Std.TreeMap Nat Nat := {}
  for _ in List.range (stop - root.start) do
    if stop <= root.start then break
    let i := stop - 1
    let some node := index.nodes[i]? | throw .invalidScope
    active := (i, node) :: active
    if i != id && node.row.use == .independent then
      excluded := excluded.insert node.start i
      stop := node.start
    else stop := i
  let mut stack : List (Use × Option (ConditionScope Result)) := []
  let mut narrowed := false
  let mut readingFound := false
  let mut seenAll : Std.TreeSet Lean.Name Lean.Name.cmp := {}
  for (i, node) in active do
    let onPath := branchId.any (fun branch => node.start ≤ branch && branch ≤ i)
    if onPath && (node.row.use == .exception || (node.row.group.any fun op => match op with
      | .not _ => true | _ => false)) then throw .invalidScope
    if i != id && node.row.use == .independent then
      if onPath then throw .invalidScope
      stack := (.independent, none) :: stack
      continue
    let n := node.children.length
    let mut parts := []
    let mut premiseLocations := []
    let mut exceptionPlan := none
    let mut exceptionLocations := []
    -- Stack entries correspond exactly to the source children in reverse
    -- postorder. Resolve a positive OR member by its actual source span.
    -- Each excluded sibling was still compiled and validated above.
    let mut childrenForFold := stack.take n
    if onPath && node.row.group == some .any && branchId != some i then
      let some branch := branchId | throw .invalidScope
      let slots := node.children.reverse.zip childrenForFold
      let containing := slots.filter fun (childId,_) =>
        (index.nodes[childId]?).any (fun child => child.start ≤ branch && branch ≤ childId)
      let [(chosen,(role,plan))] := containing | throw .invalidScope
      unless role == .premise && plan.isSome do throw .invalidScope
      if (slots.filter (fun (_,role,plan) => role == .premise && plan.isSome)).length > 1 then
        childrenForFold := slots.filterMap fun (childId,slot) =>
          if slot.1 == .premise && childId != chosen then none else some slot
        narrowed := true
    for (role, child) in childrenForFold do
      match role, child with
      | .premise, some plan =>
        parts := plan.active withException :: parts
        if collectLocations then premiseLocations := plan.inputLocations :: premiseLocations
      | .exception, some plan =>
        if exceptionPlan.isSome then throw .ungroupedOperands
        exceptionPlan := some (plan.active withException)
        if collectLocations then exceptionLocations := plan.inputLocations
      | .exception, none => throw .missingOperand
      | _, _ => pure ()
    if let some input := node.row.input then
      -- Preserve the full source's uniqueness check even when one sibling
      -- is not part of this particular projected interpretation.
      if branchId.isSome then
        if seenAll.contains input then throw .duplicateInput
        seenAll := seenAll.insert input
      let some target := index.named[input]? | throw (.unresolvedInput input)
      if target < node.start || target > i then throw .invalidScope
      if let some (_, hi) := excluded.getEntryLE? target then
        if target <= hi then throw .invalidScope
    let mut row := node.row
    if let some (target, operation) := groupReading then
      if target == i then
        unless [some ConditionGrouping.all, some .any].contains node.row.group &&
            [ConditionGrouping.all, .any].contains operation &&
            parts.length ≥ 2 && node.row.input.isNone &&
            node.row.use == .premise && exceptionPlan.isNone do throw .invalidScope
        readingFound := true
        row := { node.row with group := some operation }
    let plan ← combine atom group row parts
    if plan.isNone && exceptionPlan.isSome then throw .missingOperand
    let locations := if !collectLocations then [] else match node.row.input with
      | some input => [(input,i)]
      | none => premiseLocations.flatten
    let scope := plan.map fun premise =>
      { premise, exceptionPlan, inputLocations := locations ++ exceptionLocations : ConditionScope Result }
    stack := (node.row.use, scope) :: stack.drop n
  let [(_, result)] := stack | throw .invalidScope
  if branchId.isSome && !narrowed then throw .invalidScope
  if groupReading.isSome && !readingFound then throw .invalidScope
  let some result := result | return none
  let activePlan := result.active withException
  unless !collectLocations || activePlan.inputs == result.inputLocations.map Prod.fst do throw .invalidScope
  let mut seen : Std.TreeSet Lean.Name Lean.Name.cmp := {}
  for input in activePlan.inputs do
    if seen.contains input then throw .duplicateInput
    seen := seen.insert input
  return some result


private def scopeAtUsing {Result : Type} (atom : Lean.Name → Facts → Result)
    (group : ConditionGrouping → Result → List Result → Result)
    (withException : Result → Result → Result)
    (hit : Hit s name) : Except ConditionError (ConditionScope Result) := do
  let some plan ← scopeAtUsingLocated s.record.tree.index atom group withException hit.id hit.node hit.located |
    throw .missingRoot
  return plan

/-- The same condition fold over one proven actual occurrence. A well-formed
condition-free constituent is none; malformed inputs still fail closed. -/
def interpretAssessmentAt (id : Nat) (node : Occurrence Grammar Value)
    (located : s.record.tree.index.nodes[id]? = some node) :
    Except ConditionError (Option (CompiledCondition Facts ConditionAssessment)) :=
  (scopeAtUsingLocated s.record.tree.index (fun input facts => ConditionAssessment.atom input (facts input))
    ConditionAssessment.group ConditionAssessment.withException id node located).map
      (Option.map fun plan => plan.active ConditionAssessment.withException)

/-- The same assessment fold with canonical operand-owner locations. -/
def interpretAssessmentLocatedAt (id : Nat) (node : Occurrence Grammar Value)
    (located : s.record.tree.index.nodes[id]? = some node) :
    Except ConditionError (Option (CompiledCondition Facts ConditionAssessment × List (Lean.Name × Nat))) :=
  (scopeAtUsingLocated s.record.tree.index (fun input facts => ConditionAssessment.atom input (facts input))
    ConditionAssessment.group ConditionAssessment.withException id node located true).map
      (Option.map fun plan => (plan.active ConditionAssessment.withException,plan.inputLocations))

private def CompiledCondition.formulaStatus (formula : CompiledCondition Facts ConditionFormula) :
    CompiledCondition Facts :=
  let actual := formula.evaluate (fun _ => .undetermined)
  ⟨fun facts => actual.evaluate facts,formula.inputs⟩

private def ConditionScope.formulaStatus (scope : ConditionScope ConditionFormula) :
    ConditionScope FactStatus :=
  ⟨CompiledCondition.formulaStatus scope.premise,scope.exceptionPlan.map CompiledCondition.formulaStatus,
    scope.inputLocations⟩

private def formulaScopeAt (index : Index Grammar Value) (id : Nat)
    (node : Occurrence Grammar Value) (located : index.nodes[id]? = some node)
    (collectLocations : Bool := false) (branch : Option Nat := none)
    (groupReading : Option (Nat × ConditionGrouping) := none) :
    Except ConditionError (ConditionScope ConditionFormula) := do
  let some scope ← scopeAtUsingLocated index (fun input _ => ConditionFormula.atom input)
      ConditionFormula.group ConditionFormula.withException id node located collectLocations
      branch groupReading | throw .missingRoot
  return scope

private def scopeAt (hit : Hit s name) : Except ConditionError (ConditionScope FactStatus) :=
  (formulaScopeAt s.record.tree.index hit.id hit.node hit.located).map ConditionScope.formulaStatus

/-- The same one-fold condition preparation retains the ordinary premise
and exception separately. The active result is the usual shared algebra. -/
def interpretScope (hit : Hit s name) : Except ConditionError (ConditionScope FactStatus) :=
  scopeAt hit

def interpret (hit : Hit s name) : Except ConditionError (CompiledCondition Facts) :=
  (interpretScope hit).map fun plan => plan.active (fun premise exception => premise.and exception.not)

/-- The ordinary selected condition as immutable first-order data, with the
same ordered input names as the ordinary status query. No hypothetical
operator, authority choice, or observation is introduced. -/
private def ConditionScope.activeFormula (scope : ConditionScope ConditionFormula) :
    ConditionFormula × List Lean.Name :=
  let active := scope.active ConditionFormula.withException
  (active.evaluate (fun _ => .undetermined),active.inputs)

def interpretFormula (hit : Hit s name) :
    Except ConditionError (ConditionFormula × List Lean.Name) :=
  (formulaScopeAt s.record.tree.index hit.id hit.node hit.located).map ConditionScope.activeFormula

private theorem ConditionScope.activeFormula_status (scope : ConditionScope ConditionFormula) :
    scope.formulaStatus.active (fun premise exception => premise.and exception.not) =
      ⟨fun facts => scope.activeFormula.1.evaluate facts,scope.activeFormula.2⟩ := by
  rcases scope with ⟨premise, exceptionPlan, locations⟩
  cases exceptionPlan <;> rfl

/-- An ordinary selected source formula proves its original status query
for every supplied fact function, including unknowns and exception results.
The actual selected hit and fold failures are preserved; this certifies no
individual occurrence of a fact and does not replace located evidence. -/
theorem interpret_eq_formula (hit : Hit s name) :
    interpret hit = (interpretFormula hit).map
      (fun program => ⟨fun facts => program.1.evaluate facts,program.2⟩) := by
  unfold interpret interpretScope scopeAt interpretFormula
  cases formulaScopeAt s.record.tree.index hit.id hit.node hit.located with
  | error issue => rfl
  | ok scope => exact congrArg Except.ok scope.activeFormula_status

/-- The actual input owner locations come from the same condition fold.
No second traversal or guess from the lexical binding locates an operand. -/
private def interpretScopeLocatedAt (index : Index Grammar Value) (id : Nat)
    (node : Occurrence Grammar Value) (located : index.nodes[id]? = some node) :
    Except ConditionError (ConditionScope FactStatus) :=
  (formulaScopeAt index id node located true).map ConditionScope.formulaStatus

def interpretScopeLocated (hit : Hit s name) : Except ConditionError (ConditionScope FactStatus) :=
  interpretScopeLocatedAt s.record.tree.index hit.id hit.node hit.located

def ConditionScope.activeStatusPlan (scope : ConditionScope FactStatus) : CompiledCondition Facts :=
  scope.active (fun premise exception => premise.and exception.not)

def interpretLocated (hit : Hit s name) :
    Except ConditionError (CompiledCondition Facts × List (Lean.Name × Nat)) := do
  let scope ← interpretScopeLocated hit
  return (scope.activeStatusPlan,scope.inputLocations)

-- The located index reader has a single actual root/node lookup and fold.
-- Both status and proof formula projections consume this same source result.
private def formulaScopeIndex (index : Index Grammar Value) (name : Lean.Name)
    (collectLocations : Bool) :
    Except ConditionError (ConditionScope ConditionFormula) := do
  let some id := index.named[name]? | throw .missingRoot
  match located : index.nodes[id]? with
  | none => throw .invalidScope
  | some node => formulaScopeAt index id node located collectLocations

/-- Structural compilation on a single local source index. This does not
establish that the index is the effective law, resolve model references, or
authorize a legal rule. A selected-source proof uses the equality below. -/
def compileConditionIndex (index : Index Grammar Value) (name : Lean.Name) :
    Except ConditionError (CompiledCondition Facts × List (Lean.Name × Nat)) :=
  (formulaScopeIndex index name true).map fun scope =>
    (scope.formulaStatus.activeStatusPlan,scope.inputLocations)

/-- A checked occurrence uses exactly the same structural compiler. This
equality transports the actual source fold without re-reading an archive. -/
theorem interpretLocated_index (hit : Hit s name) :
    interpretLocated hit = compileConditionIndex s.record.tree.index name := by
  symm
  simp [interpretLocated,interpretScopeLocated,compileConditionIndex,formulaScopeIndex,hit.bound]
  split
  · rename_i outside
    have absent : s.record.tree.index.nodes[hit.id]? = none := outside
    have impossible : (none : Option (Occurrence Grammar Value)) = some hit.node :=
      absent.symm.trans hit.located
    cases impossible
  · rename_i node found
    have sameNode := Option.some.inj (found.symm.trans hit.located)
    subst node
    unfold interpretScopeLocatedAt
    cases folded : formulaScopeAt s.record.tree.index hit.id hit.node hit.located true <;> rfl

/-- Proof-only first-order receipt of the same located source fold. The
ordinary compiler is its status projection, with no independent traversal. -/
abbrev proofConditionFormulaIndex (index : Index Grammar Value) (name : Lean.Name) :
    Except ConditionError ((ConditionFormula × List Lean.Name) × List (Lean.Name × Nat)) :=
  (formulaScopeIndex index name true).map fun scope =>
    (scope.activeFormula,scope.inputLocations)

theorem compileConditionIndex_formulaReceipt (index : Index Grammar Value) (name : Lean.Name) :
    compileConditionIndex index name = (proofConditionFormulaIndex index name).map
      (fun receipt => (⟨fun facts => receipt.1.1.evaluate facts,receipt.1.2⟩,receipt.2)) := by
  unfold compileConditionIndex proofConditionFormulaIndex
  cases folded : formulaScopeIndex index name true with
  | error issue => rfl
  | ok scope =>
    have active := scope.activeFormula_status
    change scope.formulaStatus.activeStatusPlan =
      ⟨fun facts => scope.activeFormula.1.evaluate facts,scope.activeFormula.2⟩ at active
    change Except.ok (scope.formulaStatus.activeStatusPlan,scope.inputLocations) =
      Except.ok (⟨fun facts => scope.activeFormula.1.evaluate facts,scope.activeFormula.2⟩,scope.inputLocations)
    rw [active]

/-- A finite actual formula receipt suffices for the same compiled condition
evaluation. No equality of closures or dependent archive normalization. -/
theorem compileConditionIndex_evaluate_fromFormula (index : Index Grammar Value)
    (name : Lean.Name) (expected : ConditionFormula)
    (checked : (proofConditionFormulaIndex index name).toOption.map (fun receipt => receipt.1.1) =
      some expected) (facts : Facts) :
    ((compileConditionIndex index name).toOption.map (fun result => result.1.evaluate facts)) =
      some (expected.evaluate facts) := by
  rw [compileConditionIndex_formulaReceipt]
  cases found : proofConditionFormulaIndex index name with
  | error issue => simp [found,Except.toOption] at checked
  | ok receipt =>
    have same : receipt.1.1 = expected := by
      simpa [found,Except.toOption] using checked
    simp [Except.map,Except.toOption,same]

/-- Structural status-only fold on one actual index. It uses the same
operand checks and status algebra as interpret, without collecting locations.
It is not an effective-source or model-resolution decision. -/
def compileConditionStatusIndex (index : Index Grammar Value) (name : Lean.Name) :
    Except ConditionError (CompiledCondition Facts) :=
  (formulaScopeIndex index name false).map fun scope => scope.formulaStatus.activeStatusPlan

/-- The existing status-only fold, projected to a finite proof receipt.
This does not collect locations or evaluate a higher-order closure. -/
abbrev proofConditionStatusFormulaIndex (index : Index Grammar Value) (name : Lean.Name) :
    Except ConditionError (ConditionFormula × List Lean.Name) :=
  (formulaScopeIndex index name false).map ConditionScope.activeFormula

theorem compileConditionStatusIndex_formulaReceipt (index : Index Grammar Value) (name : Lean.Name) :
    compileConditionStatusIndex index name = (proofConditionStatusFormulaIndex index name).map
      (fun receipt => ⟨fun facts => receipt.1.evaluate facts,receipt.2⟩) := by
  unfold compileConditionStatusIndex proofConditionStatusFormulaIndex
  cases folded : formulaScopeIndex index name false with
  | error issue => rfl
  | ok scope =>
    have active := scope.activeFormula_status
    change scope.formulaStatus.activeStatusPlan =
      ⟨fun facts => scope.activeFormula.1.evaluate facts,scope.activeFormula.2⟩ at active
    change Except.ok scope.formulaStatus.activeStatusPlan =
      Except.ok ⟨fun facts => scope.activeFormula.1.evaluate facts,scope.activeFormula.2⟩
    rw [active]

theorem interpret_status_index (hit : Hit s name) :
    interpret hit = compileConditionStatusIndex s.record.tree.index name := by
  have sameFold : formulaScopeIndex s.record.tree.index name false =
      formulaScopeAt s.record.tree.index hit.id hit.node hit.located false := by
    simp [formulaScopeIndex,hit.bound]
    split
    · rename_i outside
      have absent : s.record.tree.index.nodes[hit.id]? = none := outside
      have impossible : (none : Option (Occurrence Grammar Value)) = some hit.node :=
        absent.symm.trans hit.located
      cases impossible
    · rename_i node found
      have sameNode := Option.some.inj (found.symm.trans hit.located)
      subst node
      rfl
  unfold interpret interpretScope scopeAt compileConditionStatusIndex
  rw [sameFold]
  cases folded : formulaScopeAt s.record.tree.index hit.id hit.node hit.located false <;> rfl

/-- Select one actual positive condition alternative, retaining its common
ancestors, unrelated alternatives and exceptions. The branch must be a
named source condition or an actual constituent owning one. No source
fact is synthesized for the other legitimate branches. -/
private def branchUsing {Result : Type} {branchName : Lean.Name}
    (atom : Lean.Name → Facts → Result) (group : ConditionGrouping → Result → List Result → Result)
    (withException : Result → Result → Result) (root : Hit s name) (branch : Hit s branchName) :
    Except ConditionError (ConditionScope Result) := do
  unless root.node.start ≤ branch.node.start && branch.id < root.id do throw .invalidScope
  let some scope ← scopeAtUsingLocated s.record.tree.index atom group withException root.id root.node root.located true (some branch.id) |
    throw .missingRoot
  unless scope.inputLocations.any (fun (input,owner) => input == branchName ||
      (branch.node.start ≤ owner && owner ≤ branch.id)) do throw .invalidScope
  return scope

def interpretBranchLocated {branchName : Lean.Name} (root : Hit s name) (branch : Hit s branchName) :
    Except ConditionError (CompiledCondition Facts × List (Lean.Name × Nat)) := do
  let scope ← branchUsing (fun input _ => ConditionFormula.atom input)
    ConditionFormula.group ConditionFormula.withException root branch
  return (scope.formulaStatus.activeStatusPlan,scope.inputLocations)

/-- Hypothetical grouping reading at one actual selected occurrence. This
does not authenticate a reading declaration or confer a legal judgment.
The common fold supplies the original source operands and exact locations. -/
def interpretGroupReadingFormulaLocated {groupName : Lean.Name} (root : Hit s name)
    (target : Hit s groupName) (operation : ConditionGrouping) :
    Except ConditionError (ConditionFormula × List (Lean.Name × Nat)) := do
  unless root.node.start ≤ target.node.start && target.id ≤ root.id do throw .invalidScope
  let scope ← formulaScopeAt s.record.tree.index root.id root.node root.located true
    none (some (target.id,operation))
  let plan := scope.active ConditionFormula.withException
  return (plan.evaluate (fun _ => .undetermined),scope.inputLocations)

/-- Proof-facing compilation of a conditional alternative on a local raw
index. This is exactly the same structural formula fold as the selected
query; it confers neither source identity nor legal applicability. -/
def compileGroupingFormulaIndex (index : Index Grammar Value) (rootName groupName : Lean.Name)
    (operation : ConditionGrouping) :
    Except ConditionError (ConditionFormula × List (Lean.Name × Nat)) := do
  let some root := index.named[rootName]? | throw .missingRoot
  let some target := index.named[groupName]? | throw .missingRoot
  match located : index.nodes[root]? with
  | none => throw .invalidScope
  | some node =>
    let some targetNode := index.nodes[target]? | throw .invalidScope
    unless node.start ≤ targetNode.start && target ≤ root do throw .invalidScope
    let scope ← formulaScopeAt index root node located true none (some (target,operation))
    let plan := scope.active ConditionFormula.withException
    return (plan.evaluate (fun _ => .undetermined),scope.inputLocations)

/-- A real selected query is the compact raw formula of its exact index.
The query must still carry its registered site and actual named hits. -/
theorem interpretGroupReadingFormulaLocated_index {groupName : Lean.Name} (root : Hit s name)
    (target : Hit s groupName) (operation : ConditionGrouping) :
    interpretGroupReadingFormulaLocated root target operation =
      compileGroupingFormulaIndex s.record.tree.index name groupName operation := by
  symm
  simp [compileGroupingFormulaIndex,interpretGroupReadingFormulaLocated,root.bound,target.bound,target.located]
  split
  · rename_i absent
    have impossible : (none : Option (Occurrence Grammar Value)) = some root.node :=
      absent.symm.trans root.located
    cases impossible
  · rename_i node found
    have same : node = root.node := Option.some.inj (found.symm.trans root.located)
    subst node
    by_cases bounds : root.node.start ≤ target.node.start ∧ target.id ≤ root.id
    · simp only [if_pos bounds]
    · simp only [if_neg bounds]

/-- Existing query interface, now evaluated from the same canonical
first-order source program rather than an opaque per-reading closure. -/
def interpretGroupReadingLocated {groupName : Lean.Name} (root : Hit s name)
    (target : Hit s groupName) (operation : ConditionGrouping) :
    Except ConditionError (CompiledCondition Facts × List (Lean.Name × Nat)) := do
  let (formula,locations) ← interpretGroupReadingFormulaLocated root target operation
  return (⟨fun facts => formula.evaluate facts,locations.map Prod.fst⟩,locations)

def interpretBranch {branchName : Lean.Name} (root : Hit s name) (branch : Hit s branchName) :
    Except ConditionError (CompiledCondition Facts) :=
  (interpretBranchLocated root branch).map Prod.fst

def interpretBranchAssessment {branchName : Lean.Name} (root : Hit s name) (branch : Hit s branchName) :
    Except ConditionError (CompiledCondition Facts ConditionAssessment) := do
  let scope ← branchUsing (fun input facts => ConditionAssessment.atom input (facts input))
    ConditionAssessment.group ConditionAssessment.withException root branch
  return scope.active ConditionAssessment.withException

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
  unfold rule evaluate interpret interpretScope
  rw [he]
  cases scopeAt hit with
  | error => rfl
  | ok plan =>
    obtain ⟨premise,exceptionPlan,_⟩ := plan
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
