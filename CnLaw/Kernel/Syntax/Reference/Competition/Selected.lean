import CnLaw.Kernel.Syntax.Tree.Static
import CnLaw.Kernel.Temporal.Query
import CnLaw.Kernel.Syntax.Reference.CompetitionSearch

namespace CnLaw.Syntax.Static
open CnLaw.LegalModel

variable {E F T A : Type} {db : Registry E} {key : ProvisionId} {s : Selected db key}

-- Resolve only the actual named occurrence in the source index, using
-- the same name/node lookup as query. There is no external resolver,
-- spelling heuristic, or independent interpretation model.
private def Index.readingTarget (index : Index Label Bindings) (name : Lean.Name) :
    Except Failure (Nat × Occurrence Label Bindings) := do
  let some id := index.named[name]? | throw .missingField
  let some node := index.nodes[id]? | throw .invalidTree
  return (id,node)

/-- The same strictly descending reading-declaration walk and local
formula validation on the actual structural index. This is source
shape data only. Source/edition authentication remains on the Selected
cursor and the real archive. -/
def Index.readingDeclarationAt (index : Index Label Bindings) (root : Nat) :
    Except Failure (Nat × ReadingDeclaration) := do
  let some initial := index.nodes[root]? | throw .invalidTree
  let mut current := (root,initial)
  for _ in [:root - initial.start + 1] do
    let (id,node) := current
    let refs := node.row.grammar.references
    let parents := refs.filterMap fun link => match link with
      | .inherited name => some name
      | _ => none
    let localChoices := refs.filterMap fun link => match link with
      | .alternatives choices => some choices
      | _ => none
    match parents, localChoices with
    | [], [choices] =>
      unless choices.valid do throw .conflict
      match choices with
      | .classification _ => pure ()
      | .conditionGrouping roster =>
        for alternative in roster.alternatives do
          let spec := alternative.program.program
          let (target,_) ← index.readingTarget spec.target
          unless target == id do throw .wrongSource
          unless (compileGroupingFormulaIndex index spec.target spec.target spec.operation).isOk do
            throw .invalidTree
      | .eventDeadline roster =>
        for alternative in roster.alternatives do
          let (target,_) ← index.readingTarget alternative.program.program.target
          unless target == id && node.row.grammar.adjunction &&
            node.row.grammar.dependency == some .obl do throw .wrongSource
      return (id,choices)
    | [name], [] =>
      let (target,actual) ← index.readingTarget name
      if target < node.start || target >= id then throw .wrongSource
      current := (target,actual)
    | [], [] => throw .missingField
    | _, _ => throw .conflict
  throw .invalidTree

/-- The same location-dependent formula reader validates the same local
hypothetical operation as the raw index fold. -/
theorem interpretGroupReadingLocated_isOk_index {name : Lean.Name}
    (hit : Hit s name) (operation : ConditionGrouping) :
    (interpretGroupReadingLocated hit hit operation).isOk =
      (compileGroupingFormulaIndex s.record.tree.index name name operation).isOk := by
  unfold interpretGroupReadingLocated
  rw [interpretGroupReadingFormulaLocated_index]
  cases compileGroupingFormulaIndex s.record.tree.index name name operation <;> rfl

/-- Attach the checked declaration to the exact selected source; the
original Cursor reader remains the only selected interpretation reader. -/
def Cursor.selectedReadingDeclaration (c : Cursor s) : Except Failure (Cursor s × ReadingDeclaration) := do
  let (id,declaration) ← s.record.tree.index.readingDeclarationAt c.id
  let some anchor := Cursor.at? s id | throw .invalidTree
  return (anchor,declaration)

/-- A checked direct declaration at this actual coordinate returns the
same selected cursor, without re-evaluating the declaration's full
registered source or constructing a different archive. -/
theorem Cursor.selectedReadingDeclaration_fromIndex (c : Cursor s)
    (declaration : ReadingDeclaration)
    (checked : s.record.tree.index.readingDeclarationAt c.id = .ok (c.id,declaration)) :
    c.selectedReadingDeclaration = .ok (c,declaration) := by
  have same : Cursor.at? s c.id = some c := by
    cases c with
    | mk id node located =>
      simp only [Cursor.at?]
      split
      · rename_i missing
        rw [located] at missing
        contradiction
      · rename_i actualNode actualLocated
        have sameNode := Option.some.inj (actualLocated.symm.trans located)
        subst actualNode
        rfl
  simp [Cursor.selectedReadingDeclaration,checked,same,bind,Except.bind] <;> rfl

def Cursor.readingDeclaration (c : Cursor s) : Except Failure (Cursor s × Readings) := do
  let (anchor,declaration) ← c.selectedReadingDeclaration
  match declaration with
  | .classification roster => return (anchor,roster)
  | _ => throw .wrongSource

def Cursor.readingAnchor (c : Cursor s) : Except Failure (Cursor s) :=
  Prod.fst <$> c.selectedReadingDeclaration

def Cursor.authenticateReadingDeclaration [DecidableEq E] (origin : Cursor s)
    (expected : ReadingDeclaration) : Except Failure Unit := do
  let (anchor,actual) ← origin.selectedReadingDeclaration
  unless anchor.id == origin.id && actual == expected do throw .wrongSource
  let site ← db.exactSource (.unique s.edition s.ref) s.record.site.source
  unless site == s.record.site do throw .wrongSource

/-- Exact same selected declaration and the real archive's exact source
point suffice for the original authentication; no raw structural check
alone adopts a reading or establishes a legal observation. -/
theorem Cursor.authenticateReadingDeclaration_fromSelected [DecidableEq E] (origin : Cursor s)
    (expected : ReadingDeclaration)
    (declared : origin.selectedReadingDeclaration = .ok (origin,expected))
    (pinned : db.exactSource (.unique s.edition s.ref) s.record.site.source = .ok s.record.site) :
    origin.authenticateReadingDeclaration expected = .ok () := by
  simp [Cursor.authenticateReadingDeclaration,declared,pinned,bind,Except.bind] <;> rfl

/-- Closed input for the proof checker only. Never selects a legal edition.
Ambiguous, variant or inherited declarations require a selected cursor.
Comparisons.bind checks the result against the actual selected anchor. -/
def Article.proofReadings? (a : Article E Label Bindings) (owner field : Lean.Name) :
    Option Readings := do
  let [sentence] := a.sentences.filter (·.owner == owner) | none
  let [row] := sentence.rows.filter (fun item => item.row.names.contains (owner ++ field)) | none
  guard (row.labels.isEmpty && !row.requireLabel)
  guard (!row.row.grammar.references.any fun link => match link with
    | .inherited _ => true
    | _ => false)
  let [declared] := row.row.grammar.references.filterMap
    (fun link => match link with | .alternatives r => some r | _ => none) | none
  guard declared.valid
  match declared with
  | .classification roster => return roster
  | _ => none

/-- Use the actual interpretation, including its required context, for
both the comparison and arbitrary later facts. -/
def classificationCandidate {Concept Identity Subject Property : Type}
    {Criterion : ConceptReading → Type} (key : Lean.Name)
    (window : TemporalValidity.RecordedWindow)
    (interpretation : DatedInterpretation
      (fun t => ObjectClassificationQuery t Concept Identity Subject Property Criterion)) :
    NodeCompetition.Candidate
      (ObjectClassificationQuery T Concept Identity Subject Property Criterion) T Bool :=
  ⟨key, fun q t =>
      match interpretation.requiredContext with
      | none => window.inForceAt q.clock t
      | some ctx => window.inForceAt q.clock t ∧ ctx.window.inForceAt q.clock t,
    fun q t answer => interpretation.judgesObjectAt {q with instant := t} answer,
    fun q t _ _ h g => interpretation.judgesObjectAt_unique {q with instant := t} h g⟩


open CnLaw.Objects CnLaw.TemporalValidity

abbrev ClassificationQuery (t : Type) :=
  ObjectClassificationQuery t ObjectId ObjectId ObjectId ObjectId (ContextualClassification ObjectId)

def ReadingAlternative.interpretation (a : ReadingAlternative) (window : RecordedWindow)
    (context : Option RequiredEditionContext) : Option (DatedInterpretation ClassificationQuery) :=
  match a.program with
  | .classification concept =>
    some (ObjectClassificationQuery.interpretClassification (fun _ c => c.criterion) concept.identity)
  | .refinement concept refinement =>
    some (ObjectClassificationQuery.interpretRefinement window concept.identity
      (fun _ c => c.criterion) (fun _ c => c.regimeCriterion refinement.identity))
  | .designation subject property concepts =>
    match context with
    | none => none
    | some ctx => some (ObjectClassificationQuery.interpretDesignation ctx subject.identity property
        (fun q actual => ∀ concept ∈ concepts.map (·.identity),
          q.classifiesAt (fun _ c => c.criterion) concept actual true))

/-- The canonical program generates all comparison candidates. These raw
candidates are mathematical/hypothetical and do not authenticate a source
or an observation by themselves. No caller-supplied candidate function is
accepted by the source-bound competition. -/
def Readings.candidate? (r : Readings) (context : Option LawSource.SourceText)
    (t : Type) (alternative : ReadingAlternative) :
    Option (NodeCompetition.Candidate (ClassificationQuery t) t Bool) :=
  let ctx := r.context.bind fun spec =>
    context.map fun source => (⟨source, spec.window⟩ : RequiredEditionContext)
  (alternative.interpretation r.window ctx).map (classificationCandidate alternative.key r.window)

def Readings.candidates (r : Readings) (context : Option LawSource.SourceText) (t : Type) :
    Array (NodeCompetition.Candidate (ClassificationQuery t) t Bool) :=
  (r.alternatives.filterMap (r.candidate? context t)).toArray

/-- Key projection depends only on the declared alternative and the presence
of the independently supplied context, not on its source text or the
implementation of any interpretation predicate. -/
theorem Readings.candidate_key (r : Readings) (context : Option LawSource.SourceText)
    (t : Type) (a : ReadingAlternative) :
    (r.candidate? context t a).map (·.key) =
      match a.program with
      | .designation .. => if r.context.isSome && context.isSome then some a.key else none
      | _ => some a.key := by
  cases hc : r.context <;> cases context <;> cases hp : a.program <;>
    simp [Readings.candidate?, ReadingAlternative.interpretation, classificationCandidate, hc, hp]

/-- The exact ordered key projection of the canonical candidate array.
A missing required context cannot silently be counted as a candidate. -/
theorem Readings.candidates_keys (r : Readings) (context : Option LawSource.SourceText)
    (t : Type) : ((r.candidates context t).map (·.key)).toList =
      r.alternatives.filterMap (fun a => match a.program with
        | .designation .. => if r.context.isSome && context.isSome then some a.key else none
        | _ => some a.key) := by
  simp only [Readings.candidates, Array.toList_map, List.toList_toArray,
    List.map_filterMap, Readings.candidate_key]

/-- With the declared context supplied, every declared candidate contributes
its original key in declaration order. No observed fact or law reduction
is needed for this structural theorem. -/
theorem Readings.candidates_keys_of_context (r : Readings) (source : LawSource.SourceText)
    (t : Type) (present : r.context.isSome = true) :
    ((r.candidates (some source) t).map (·.key)).toList = r.keys := by
  rw [Readings.candidates_keys]
  have projected (a : ReadingAlternative) :
      (match a.program with
        | .designation .. => if r.context.isSome && (some source).isSome then some a.key else none
        | _ => some a.key) = some a.key := by
    cases a.program <;> simp [present]
  simp only [projected, List.filterMap_eq_map', Readings.keys]

/-- Exact key coverage implies the corresponding size, without reducing
the candidate functions or source evidence. -/
theorem Readings.candidates_size_of_keys (r : Readings) (context : Option LawSource.SourceText)
    (t : Type) (exactKeys : ((r.candidates context t).map (·.key)).toList = r.keys) :
    (r.candidates context t).size = r.keys.length := by
  simpa using congrArg List.length exactKeys

structure Comparisons (origin : Cursor s) (roster : Readings)
    (context : Option LawSource.SourceText) (t : Type) where
  valid : roster.valid = true
  exactKeys : ((roster.candidates context t).map (·.key)).toList = roster.keys
  certificates : Array (NodeCompetition.Certificate (roster.candidates context t))
  complete : ∀ i j : Fin (roster.candidates context t).size, i < j →
    (i.val,j.val) ∈ (NodeCompetition.coverage (roster.candidates context t) certificates).certified.toList

/-- Build the existing typed comparison bundle from a checked finite
search. The candidates are exactly those emitted by the actual canonical
program; every predicate decision proves or refutes that same candidate
predicate. Finite samples alone do not certify missing cases or complete
pairwise opposition: the exact coverage proof is a separate argument. -/
def Comparisons.fromSearch {origin : Cursor s} {roster : Readings}
    {context : Option LawSource.SourceText}
    (valid : roster.valid = true)
    (exactKeys : ((roster.candidates context T).map (·.key)).toList = roster.keys)
    (samples : List (ClassificationQuery T × T))
    (decision : ∀ (i j : Fin (roster.candidates context T).size) facts instant,
      (facts,instant) ∈ samples → ∀ before,
      Decidable (NodeCompetition.OppositeAt (candidates := roster.candidates context T)
        i j facts instant before))
    (complete : ∀ i j : Fin (roster.candidates context T).size, i < j →
      (i.val,j.val) ∈ (NodeCompetition.coverage (roster.candidates context T)
        (NodeCompetition.searchCertificates (candidates := roster.candidates context T)
          samples decision)).certified.toList) :
    Comparisons origin roster context T :=
  ⟨valid,exactKeys,NodeCompetition.searchCertificates
    (candidates := roster.candidates context T) samples decision,complete⟩


/-- Build the source-bound comparison bundle from partial proved cases and
source-independent coverage of the exact ordered roster. Missing evidence
cannot establish a legal conclusion. -/
def Comparisons.fromCertifiedCases {origin : Cursor s} {roster : Readings}
    {context : Option LawSource.SourceText}
    (valid : roster.valid = true)
    (exactKeys : ((roster.candidates context T).map (·.key)).toList = roster.keys)
    (cases : List (NodeCompetition.CertifiedCase (roster.candidates context T)))
    (complete : NodeCompetition.projectedCaseCoverage roster.keys.length
      (cases.map NodeCompetition.CertifiedCase.indexAnswers) = true) :
    Comparisons origin roster context T :=
  ⟨valid,exactKeys,NodeCompetition.searchCertifiedCases cases,
    NodeCompetition.searchCertifiedCases_complete cases _
      (roster.candidates_size_of_keys context T exactKeys) complete⟩

structure Competition (c : Cursor s) (t : Type) where
  private mk ::
  roster : Readings
  context : Option LawSource.SourceText
  declared : c.node.row.grammar.references.filterMap
    (fun link => match link with | .alternatives r => some r | _ => none) = [.classification roster]
  proof : Comparisons c roster context t

structure Competition.Choice {c : Cursor s} (contest : Competition c T) where
  private mk ::
  key : Lean.Name
  alternative : ReadingAlternative
  found : contest.roster.alternatives.find? (·.key == key) = some alternative

/-- A comparison proof certifies the program, not a particular case type
or the witnesses' legal authority. A formal judgment requires the actual
selected anchor and (for designation) same-edition context. The supplied
window index must come from the law's verified edition register, not a
hypothetical timeline. Arbitrary later facts still use source verification. -/
def Competition.Choice.judges {c : Cursor s} {contest : Competition c T}
    {Instant Time : Type} [DecidableEq E] [LT Time]
    [DecidableRel ((· < ·) : Time → Time → Prop)] [clock : BoundaryClock Time]
    (choice : contest.Choice) (windows : Edition.WindowIndex E Time)
    (facts : ClassificationQuery Instant) (instant : Instant) (answer : Bool) : Prop :=
  ∃ point, facts.clock.boundaryAt? clock.basis instant = some point ∧
    point.legalDay = facts.clock.legalDay instant ∧
    windows.selectionAtObservation point = .unique s.edition s.ref ∧
    (db.exactSource (.unique s.edition s.ref) s.record.site.source).isOk = true ∧
    (match choice.alternative.program with
      | .designation .. => contest.context.any fun source =>
          (db.exactSource (.unique s.edition s.ref) source).isOk
      | _ => true) = true ∧
    ∃ candidate, contest.roster.candidate? contest.context Instant choice.alternative = some candidate ∧
      let verified := { facts with classification :=
        { facts.classification with sourceValid := db.sourceValidAt windows facts.clock } }
      candidate.applies verified instant ∧ candidate.known verified instant answer

def Competition.choose {c : Cursor s} (contest : Competition c T)
    (requested : Option Lean.Name) : Except Failure contest.Choice := do
  let some key := requested.orElse (fun _ => contest.roster.preferred) | throw .conflict
  match found : contest.roster.alternatives.find? (·.key == key) with
  | some alternative => return ⟨key,alternative,found⟩
  | none => throw .missingField

/-- The context is selected by the exact registered reference and term,
not supplied by a proof or discovered by a module import. -/
def Readings.contextSource [DecidableEq E] (roster : Readings) (_origin : Cursor s)
    (contextEdition : E) : Except Failure (Option LawSource.SourceText) := do
  let some spec := roster.context | return none
  unless db.reference contextEdition == some spec.edition &&
      spec.edition.instrument == s.ref.instrument do throw .wrongSource
  let [(owner, term)] := db.targets key contextEdition spec.term | throw .missingEvidence
  let selected ← select db owner (.unique contextEdition spec.edition)
  discard <| selected.term term
  discard <| db.exactSource (.unique contextEdition spec.edition) selected.record.site.source
  return some selected.record.site.source

/-- Read the declared support term using exactly the selected registry and
edition. A same-spelling or same-typed unrelated object does not suffice. -/
private def ReadingObjectSpec.checkedSource [DecidableEq E] (spec : ReadingObjectSpec)
    (_origin : Cursor s) (edition : E) : Except Failure LawSource.SourceText := do
  let some ref := db.reference edition | throw .missingEvidence
  unless ref.instrument == s.ref.instrument do throw .wrongSource
  let [(target, term)] := db.targets key edition spec.term | throw .missingEvidence
  let selected ← select db target (.unique edition ref)
  let found ← selected.term term
  discard <| db.exactSource (.unique edition ref) selected.record.site.source
  unless found.origin.identity == some spec.identity do throw .wrongSource
  return selected.record.site.source

private def ReadingObjectSpec.checkBase [DecidableEq E] (spec : ReadingObjectSpec)
    (origin : Cursor s) : Except Failure Unit := do
  let link ← origin.resolve spec.term
  discard <| db.exactSource (.unique link.target.edition link.target.ref) link.target.record.site.source
  unless link.origin.identity == some spec.identity do throw .wrongSource

/-- The same source authentication also preserves the independent refinement
sources for generic logical witnesses. Conflicting sources for one symbolic
criterion are not interchangeable. No separate interpretation reader. -/
def Readings.authenticatedRefinements [DecidableEq E] (roster : Readings) (origin : Cursor s)
    (contextEdition : E) : Except Failure (List ((Objects.ObjectId × Objects.ObjectId) × LawSource.SourceText)) := do
  discard <| db.exactSource (.unique s.edition s.ref) s.record.site.source
  let mut refinements := []
  for alternative in roster.alternatives do
    match alternative.program with
    | .classification concept => concept.checkBase origin
    | .refinement concept qualification =>
      concept.checkBase origin
      let source ← qualification.checkedSource origin s.edition
      let role := (concept.identity,qualification.identity)
      if let some old := refinements.lookup role then
        unless old == source do throw .conflict
      else refinements := (role,source) :: refinements
    | .designation subject _ concepts =>
      discard <| subject.checkedSource origin contextEdition
      for concept in concepts do discard <| concept.checkedSource origin contextEdition
  return refinements

def Readings.authenticate [DecidableEq E] (roster : Readings) (origin : Cursor s)
    (contextEdition : E) : Except Failure Unit :=
  discard <| roster.authenticatedRefinements origin contextEdition

def Comparisons.bind [DecidableEq E] {roster : Readings} {origin : Cursor s}
    {context : Option LawSource.SourceText} (bundle : Comparisons origin roster context T)
    (contextEdition : E) : Except Failure (Competition origin T) := do
  origin.authenticateReadingDeclaration (.classification roster)
  unless (← roster.contextSource origin contextEdition) == context do throw .wrongSource
  roster.authenticate origin contextEdition
  unless (NodeCompetition.coverage (roster.candidates context T)
      bundle.certificates).certified.toList.Nodup do throw .conflict
  if h : origin.node.row.grammar.references.filterMap
      (fun link => match link with | .alternatives r => some r | _ => none) = [.classification roster] then
    return ⟨roster,context,h,bundle⟩
  else throw .wrongSource

section
variable {Concept Identity Subject Property : Type} {Criterion : ConceptReading → Type}
    [DecidableEq Identity] [DecidableEq Subject] [DecidableEq Property]
    (q : ObjectClassificationQuery T Concept Identity Subject Property Criterion)

theorem recordedRole_exact (window : TemporalValidity.ProvisionWindow)
    (reading : DatedInterpretation
      (fun t => ObjectClassificationQuery t Concept Identity Subject Property Criterion))
    (subject : Subject) (role : Property)
    (records : CnLaw.LegalModel.Facts T (Identity × Subject) Property Bool) (answer : Bool)
    (h : q.agreesWithRecordedRoleAt window reading subject role records answer) :
    CnLaw.LegalModel.Facts.uniqueVerifiedValueAt records q.classification.sourceValid
      (q.object, subject) role q.instant = some answer :=
  h.2.2

theorem designation_requires_effect (effective : Prop) (subject : Subject) (role : Property)
    (qualifies : Identity → Prop) (answer : Bool) (inactive : ¬ effective) :
    ¬ q.judgesDesignationAt effective subject role qualifies answer :=
  fun h => inactive h.1

end
end CnLaw.Syntax.Static
