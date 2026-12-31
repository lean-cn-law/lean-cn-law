import CnLaw.Kernel.Source.EditionBindings
import CnLaw.Kernel.Logic.Quantifier

/-! Generic temporal classification and clause-query combinators. -/
namespace CnLaw.LegalModel

/-- AI: The selected reading may carry a separately sourced classification and
an optional classification under a particular context. -/
structure ContextualClassification (Identity : Type) (_ : ConceptReading) where
  criterion : LegalModel (Identity → Prop)
  regimeCriterion : Identity → Option (LegalModel (Identity → Option Bool)) := fun _ => none

open LawSource

/-- AI: Only the law source is looked up by legal day; factual records keep the
case's original instant and their own precision. -/
def sourceEvidenceAt (validity : Provision → Option TemporalValidity.RecordedWindow)
    (clock : TemporalValidity.EditionClock Instant)
    (source : SourceText) (instant : Instant) : Bool :=
  sourceInForceAt validity clock instant source

/-- AI: A day-indexed legal property can be reviewed at the caller's real time.
Transport the period, not the recorded facts, identity, value or citations. -/
def TemporalProperty.withLegalClock
    (property : TemporalProperty TemporalValidity.Day Subject Key Value Source)
    (clock : TemporalValidity.EditionClock Instant) : TemporalProperty Instant Subject Key Value Source :=
  property.reindex clock.legalDay

/-- AI: Verify this exact day-indexed property and its source at the caller's instant. -/
def TemporalProperty.recordedAtWithLegalClock [DecidableEq Subject] [DecidableEq Key] [DecidableEq Value]
    (property : TemporalProperty TemporalValidity.Day Subject Key Value SourceText)
    (validity : Provision → Option TemporalValidity.RecordedWindow)
    (clock : TemporalValidity.EditionClock Instant) (instant : Instant) : Prop :=
  let recorded := property.withLegalClock clock
  (Facts.verifiedAt [recorded.toRelation] (sourceEvidenceAt validity clock) recorded.subject recorded.key instant).any
    (·.value == recorded.value) = true

/-- 只给某项归类查询提供解释、判据及其法源效力；不装入其他案件事实。 -/
structure ClassificationEvidence (Instant Key : Type) (Criterion : ConceptReading → Type) where
  readingsAt : Instant → Key → List ConceptReading
  classificationsAt : Instant → (key : Key) → (reading : ConceptReading) → List (Criterion reading)
  sourceValid : SourceText → Instant → Bool

/-- AI: One object is evaluated under an explicitly selected, source-checked
interpretation. Merely lacking observation of the object proves neither answer. -/
def ClassificationEvidence.judgesObjectAt {Instant Key Identity : Type}
    {Criterion : ConceptReading → Type} (evidence : ClassificationEvidence Instant Key Criterion)
    (observed : Instant → Identity → Prop) (key : Key)
    (choiceAt : Instant → Option (SelectedReading Criterion))
    (model : (reading : ConceptReading) → Criterion reading → LegalModel (Identity → Prop))
    (instant : Instant) (object : Identity) (answer : Bool) : Prop :=
  observed instant object ∧
    SelectedReading.holdsFor (choiceAt instant)
      ((evidence.readingsAt instant key).filter fun reading => evidence.sourceValid reading.source instant)
      (evidence.classificationsAt instant key)
      (fun reading criterion => evidence.sourceValid (model reading criterion).reading.source instant)
      (fun selection => (model selection.reading selection.classification).expected object ↔ answer = true)

/-- AI: Classify an identified object without presupposing that its legal
category or any relation applies. A caller supplies observations and the
chosen, dated interpretation independently. -/
structure ObjectClassificationQuery (Instant Concept Identity Subject Property : Type)
    (Criterion : ConceptReading → Type) where
  instant : Instant
  clock : TemporalValidity.EditionClock Instant
  object : Identity
  classification : ClassificationEvidence Instant Concept Criterion
  observed : Instant → Identity → Prop
  selectedAt : Concept → Instant → Option (SelectedReading Criterion)
  facts : Facts Instant Subject Property Identity

theorem ClassificationEvidence.judgesObjectAt_unique {Instant Key Identity : Type}
    {Criterion : ConceptReading → Type} (evidence : ClassificationEvidence Instant Key Criterion)
    (observed : Instant → Identity → Prop) (key : Key)
    (choiceAt : Instant → Option (SelectedReading Criterion))
    (model : (reading : ConceptReading) → Criterion reading → LegalModel (Identity → Prop))
    (instant : Instant) (object : Identity) {a b : Bool}
    (left : evidence.judgesObjectAt observed key choiceAt model instant object a)
    (right : evidence.judgesObjectAt observed key choiceAt model instant object b) : a = b := by
  obtain ⟨_, l, hl, _, _, _, el⟩ := left
  obtain ⟨_, r, hr, _, _, _, er⟩ := right
  cases Option.some.inj (hl.symm.trans hr)
  cases a <;> cases b <;> simp_all

/-- AI: Use the caller's chosen evidence to classify an object at the query
instant. A term index identifies the interpretation but does not supply evidence. -/
def ObjectClassificationQuery.classifiesAt
    (query : ObjectClassificationQuery Instant Concept Identity Subject Property Criterion)
    (model : (reading : ConceptReading) → Criterion reading → LegalModel (Identity → Prop))
    (concept : Concept) (object : Identity) (answer : Bool) : Prop :=
  query.classification.judgesObjectAt query.observed concept (query.selectedAt concept)
    model query.instant object answer

/-- Introduce a classification from an explicit selection and the required
evidence. A negative answer requires a proof of the negative criterion. -/
theorem ObjectClassificationQuery.classifiesAt_of_selected
    (query : ObjectClassificationQuery Instant Concept Identity Subject Property Criterion)
    (model : (reading : ConceptReading) → Criterion reading → LegalModel (Identity → Prop))
    (concept : Concept) (object : Identity) (answer : Bool) (selected : SelectedReading Criterion)
    (observed : query.observed query.instant object)
    (choice : query.selectedAt concept query.instant = some selected)
    (registered : selected.reading ∈ query.classification.readingsAt query.instant concept)
    (readingActive : query.classification.sourceValid selected.reading.source query.instant = true)
    (criterionPresent : selected.classification ∈
      query.classification.classificationsAt query.instant concept selected.reading)
    (criterionActive : query.classification.sourceValid
      (model selected.reading selected.classification).reading.source query.instant = true)
    (answerAgrees : (model selected.reading selected.classification).expected object ↔ answer = true) :
    query.classifiesAt model concept object answer :=
  ⟨observed, selected, choice, List.mem_filter.mpr ⟨registered, readingActive⟩,
    criterionPresent, criterionActive, answerAgrees⟩

/-- AI: Resolve a sourced, uniquely designated object, then test the queried
identity. An invalid interval, unknown observation or unresolved designation
gives neither a positive nor a negative answer. -/
def ObjectClassificationQuery.judgesDesignationAt [DecidableEq Subject] [DecidableEq Property]
    [DecidableEq Identity]
    (query : ObjectClassificationQuery Instant Concept Identity Subject Property Criterion)
    (effective : Prop) (subject : Subject) (property : Property)
    (qualifies : Identity → Prop) (answer : Bool) : Prop :=
  effective ∧ query.observed query.instant query.object ∧
    ∃ actual : Identity,
      Facts.uniqueVerifiedValueAt query.facts query.classification.sourceValid
        subject property query.instant = some actual ∧
      qualifies actual ∧ (query.object = actual ↔ answer = true)

theorem ObjectClassificationQuery.judgesDesignationAt_unique [DecidableEq Subject]
    [DecidableEq Property] [DecidableEq Identity]
    (query : ObjectClassificationQuery Instant Concept Identity Subject Property Criterion)
    (effective : Prop) (subject : Subject) (property : Property)
    (qualifies : Identity → Prop) {a b : Bool}
    (left : query.judgesDesignationAt effective subject property qualifies a)
    (right : query.judgesDesignationAt effective subject property qualifies b) : a = b := by
  obtain ⟨_, _, l, hl, _, el⟩ := left
  obtain ⟨_, _, r, hr, _, er⟩ := right
  cases Option.some.inj (hl.symm.trans hr)
  cases a <;> cases b <;> simp_all

/-- AI: A typed interpretation is a reusable judgment, not an enum naming
a later article-specific dispatch function. -/
structure DatedInterpretation (Query : Type → Type) where
  judgesObjectAt : {Instant : Type} → Query Instant → Bool → Prop
  judgesObjectAt_unique : {Instant : Type} → (query : Query Instant) → {a b : Bool} →
    judgesObjectAt query a → judgesObjectAt query b → a = b
  requiredContext : Option RequiredEditionContext := none

def ObjectClassificationQuery.interpretClassification
    (model : (reading : ConceptReading) → Criterion reading → LegalModel (Identity → Prop))
    (concept : Concept) :
    DatedInterpretation (fun instant => ObjectClassificationQuery instant Concept Identity Subject Property Criterion) :=
  ⟨fun query => query.classifiesAt model concept query.object,
    fun {_} query {_ _} left right => query.classification.judgesObjectAt_unique _ _ _ _ _ _ left right, none⟩

/-- A refinement classifies the same observed object with a sourced base
criterion and a second, independently sourced judgment. Missing refinement
evidence does not count as a negative result. -/
def ObjectClassificationQuery.interpretRefinement
    (window : TemporalValidity.RecordedWindow) (concept : Concept)
    (base : (reading : ConceptReading) → Criterion reading → LegalModel (Identity → Prop))
    (refineWith : (reading : ConceptReading) → Criterion reading →
      Option (LegalModel (Identity → Option Bool))) :
    DatedInterpretation (fun instant => ObjectClassificationQuery instant Concept Identity Subject Property Criterion) :=
  ⟨fun q answer =>
    window.inForceAt q.clock q.instant ∧ q.observed q.instant q.object ∧
      SelectedReading.holdsFor (q.selectedAt concept q.instant)
        ((q.classification.readingsAt q.instant concept).filter
          fun reading => q.classification.sourceValid reading.source q.instant)
        (q.classification.classificationsAt q.instant concept)
        (fun reading selected => q.classification.sourceValid (base reading selected).reading.source q.instant)
        fun selected => ∃ refined, refineWith selected.reading selected.classification = some refined ∧
          q.classification.sourceValid refined.reading.source q.instant = true ∧
          ∃ (underBase underRefinement : Bool),
            ((base selected.reading selected.classification).expected q.object ↔ underBase = true) ∧
            refined.expected q.object = some underRefinement ∧
            answer = (underBase && underRefinement),
    by
      intro instant q a b left right
      obtain ⟨_, _, l, hl, _, _, _, lm, he, _, li, lr, hi, hr, la⟩ := left
      obtain ⟨_, _, r, hr', _, _, _, rm, he', _, ri, rr, hi', hr'', rb⟩ := right
      have same := Option.some.inj (hl.symm.trans hr')
      subst r
      have sameModel := Option.some.inj (he.symm.trans he')
      subst rm
      have sameRegime := Option.some.inj (hr.symm.trans hr'')
      have sameIdeology : li = ri := by cases li <;> cases ri <;> simp_all
      rw [la, rb, sameIdeology, sameRegime], none⟩

/-- The absence of the second criterion prevents either Boolean answer.
The caller must identify the actual selected reading; unknown is not false. -/
theorem ObjectClassificationQuery.refinement_unresolved_of_missing
    (query : ObjectClassificationQuery Instant Concept Identity Subject Property Criterion)
    (window : TemporalValidity.RecordedWindow) (concept : Concept)
    (base : (reading : ConceptReading) → Criterion reading → LegalModel (Identity → Prop))
    (refineWith : (reading : ConceptReading) → Criterion reading →
      Option (LegalModel (Identity → Option Bool)))
    (selected : SelectedReading Criterion)
    (choice : query.selectedAt concept query.instant = some selected)
    (missing : refineWith selected.reading selected.classification = none) (answer : Bool) :
    ¬ (ObjectClassificationQuery.interpretRefinement window concept base refineWith).judgesObjectAt
      query answer := by
  rintro ⟨_, _, actual, chosen, _, _, _, refined, found, _⟩
  have same := Option.some.inj (chosen.symm.trans choice)
  subst selected
  rw [missing] at found
  contradiction

def ObjectClassificationQuery.interpretDesignation [DecidableEq Subject] [DecidableEq Property]
    [DecidableEq Identity]
    (context : RequiredEditionContext) (subject : Subject) (property : Property)
    (qualifies : {Instant : Type} → ObjectClassificationQuery Instant Concept Identity Subject Property Criterion →
      Identity → Prop) :
    DatedInterpretation (fun instant => ObjectClassificationQuery instant Concept Identity Subject Property Criterion) :=
  ⟨fun query => query.judgesDesignationAt (context.window.inForceAt query.clock query.instant) subject property (qualifies query),
    fun {_} query {_ _} left right => query.judgesDesignationAt_unique _ _ _ _ left right,
    some context⟩

/-- AI: A cited classification is only usable inside the citing provision's
window. The selected interpretation still checks its own source and facts. -/
def DatedInterpretation.judgesObjectDuring
    (interpretation : DatedInterpretation
      (fun instant => ObjectClassificationQuery instant Concept Identity Subject Property Criterion))
    (window : TemporalValidity.ProvisionWindow) (answer : Bool)
    (query : ObjectClassificationQuery Instant Concept Identity Subject Property Criterion) : Prop :=
  window.inForceAt query.clock query.instant ∧ interpretation.judgesObjectAt query answer

/-- AI: The identity and instant of a classification and of an observed role must agree. -/
def ObjectClassificationQuery.agreesWithRecordedRoleAt [DecidableEq Identity]
    [DecidableEq Subject] [DecidableEq Property]
    (query : ObjectClassificationQuery Instant Concept Identity Subject Property Criterion)
    (window : TemporalValidity.ProvisionWindow)
    (interpretation : DatedInterpretation
      (fun instant => ObjectClassificationQuery instant Concept Identity Subject Property Criterion))
    (subject : Subject) (property : Property)
    (recorded : Facts Instant (Identity × Subject) Property Bool) (answer : Bool) : Prop :=
  window.inForceAt query.clock query.instant ∧ interpretation.judgesObjectAt query answer ∧
    Facts.uniqueVerifiedValueAt recorded query.classification.sourceValid
      (query.object, subject) property query.instant = some answer

/-- Quantify over the effective instants of the supplied source window. -/
def holdsDuring {Instant : Type} (window : TemporalValidity.ProvisionWindow)
    (clock : TemporalValidity.EditionClock Instant) (assertion : Instant → Prop) : Prop :=
  ∀ instant, window.statusAtInstant clock instant = .inForce → assertion instant

/-- AI: Read a typed field of a selected clause, retaining the verified source
and period. A missing record or a conflicting record is not a negative fact. -/
def Facts.recordedClausePropertyAt [DecidableEq Subject]
    (subject : Subject) (field : ClauseField Assertion Value) (instant : Instant)
    (assertionAt : Instant → Option Assertion) (subjectOf : Assertion → Subject)
    (period : Assertion → PropertyPeriod Instant)
    (readings : List ConceptReading) (sourceValid : SourceText → Instant → Bool) :
    Option (TemporalProperty Instant Subject Lean.Name Value SourceText) := do
  let assertion ← assertionAt instant
  let id := subjectOf assertion
  if subject != id then none else
    let records : Facts Instant Subject Lean.Name Value := readings.map fun reading =>
      ⟨id, field.name, field.select assertion, period assertion, .recorded reading.source⟩
    (Facts.readAt records sourceValid subject field.name instant).unique?

/-- AI: A competing reading narrows or widens the factual domain independently
of the clause's own condition. It is not entered as an accepted interpretation. -/
def unverifiedScopeReading (reading : ConceptReading) (id : String)
    (methods : List CnLaw.Interpretation.Method) (basis : CnLaw.Interpretation.AuthorityBasis)
    (domain condition : Case → Prop) :
    LegalModel (CnLaw.Interpretation.Candidate Case) :=
  ⟨reading, ⟨id, reading.source.provision.referenceKey, methods, basis, .unverified, domain, fun facts => domain facts ∧ condition facts⟩⟩

/-- AI: Review a difference in the scope of one existing model. Both
applicability and its conclusion are evaluated from the same predicate. -/
def unverifiedRangeReading (reading : ConceptReading) (id sourceTitle : String)
    (methods : List CnLaw.Interpretation.Method) (range : Case → Prop) :
    LegalModel (CnLaw.Interpretation.Candidate Case) :=
  ⟨reading, ⟨id, reading.source.provision.referenceKey, methods,
    { kind := .statutoryText, sourceTitle }, .unverified, range, range⟩⟩

/-- AI：时变关系是事实的唯一记录，两个端点各有身份，关系本身带时效和解释依据。
不要同时存一条关系和一份等价属性，否则解释或时效改变时，两份记录可能不一致。
例如任职开始可按任命日或到任日解释；不要把某个日期写死在任职对象上。
需要属性形式的结果时，使用 `projectAt`，不把投影结果写回事实库。 -/
structure TemporalRelation (Instant Left Kind Right : Type) (Source : Type := SourceText) where
  left : Left
  kind : Kind
  right : Right
  period : PropertyPeriod Instant
  basis : PropertyBasis Source
  affirmed : Bool := true

/-- Bind an interpreted relation to the registered source window at the caller's instant. -/
def TemporalRelation.during (window : TemporalValidity.ProvisionWindow)
    (clock : TemporalValidity.EditionClock Instant) (reading : ConceptReading)
    (left : Left) (kind : Kind) (right : Right) :
    TemporalRelation Instant Left Kind Right :=
  ⟨left, kind, right, ⟨fun instant => window.statusAtInstant clock instant == .inForce⟩,
    .interpreted reading, true⟩

def TemporalRelation.withLegalClock (relation : TemporalRelation TemporalValidity.Day Left Kind Right Source)
    (clock : TemporalValidity.EditionClock Instant) : TemporalRelation Instant Left Kind Right Source :=
  ⟨relation.left, relation.kind, relation.right,
    ⟨fun t => relation.period.contains (clock.legalDay t)⟩, relation.basis, relation.affirmed⟩

/-- AI：查询两个端点之间的关系；缺少证据或证据冲突都不是否定。 -/
def TemporalRelation.uniqueTruthAt [DecidableEq Left] [DecidableEq Kind] [DecidableEq Right]
    (relations : List (TemporalRelation Instant Left Kind Right Source))
    (readingApplies : CnLaw.Interpretation.Reading Source → Instant → Bool)
    (left : Left) (kind : Kind) (right : Right) (instant : Instant) : Option Bool :=
  let readings := TemporalFactRelation.entriesAtUsing relations
    (fun r => decide (r.left = left ∧ r.kind = kind ∧ r.right = right))
    (·.period) (·.basis) readingApplies instant
  agreedValue? (readings.map (·.affirmed))

/-- Exact compatibility of the binary projection with its previous
selection and duplicate collapse, for every clock, source and role value. -/
theorem TemporalRelation.uniqueTruthAt_eq_eraseDups
    [DecidableEq Left] [DecidableEq Kind] [DecidableEq Right]
    (relations : List (TemporalRelation Instant Left Kind Right Source))
    (readingApplies : CnLaw.Interpretation.Reading Source → Instant → Bool)
    (left : Left) (kind : Kind) (right : Right) (instant : Instant) :
    TemporalRelation.uniqueTruthAt relations readingApplies left kind right instant =
      (match ((relations.filter fun r =>
        decide (r.left = left ∧ r.kind = kind ∧ r.right = right) &&
          r.period.contains instant && r.basis.isApplicable readingApplies instant).map
            (·.affirmed)).eraseDups with
      | [answer] => some answer
      | _ => none) := by
  simp only [TemporalRelation.uniqueTruthAt, TemporalFactRelation.entriesAtUsing_eq_filter,
    agreedValue_eq_eraseDups]
  all_goals
    first
    | rfl
    | generalize hvalues : ((relations.filter fun r =>
        decide (r.left = left ∧ r.kind = kind ∧ r.right = right) &&
          r.period.contains instant && r.basis.isApplicable readingApplies instant).map
            (·.affirmed)).eraseDups = values
      cases values with
      | nil => rfl
      | cons answer rest => cases rest <;> rfl

-- One legal day may contain independently changing facts. Missing, conflicting
-- and explicitly false observations are different cases.
example (source : Source) :
    let morning : TemporalRelation (Nat × Nat) Nat Nat Nat Source :=
      ⟨1, 2, 3, ⟨fun t => t.2 == 9⟩, .recorded source, true⟩
    let noon := {morning with period := ⟨fun t => t.2 == 12⟩, affirmed := false}
    let conflict := {morning with affirmed := false}
    TemporalRelation.uniqueTruthAt [morning, noon] (fun _ _ => true) 1 2 3 (1, 9) = some true ∧
    TemporalRelation.uniqueTruthAt [morning, noon] (fun _ _ => true) 1 2 3 (1, 12) = some false ∧
    TemporalRelation.uniqueTruthAt [morning, noon] (fun _ _ => true) 1 2 3 (1, 13) = none ∧
    TemporalRelation.uniqueTruthAt [morning, morning] (fun _ _ => true) 1 2 3 (1, 9) = some true ∧
    TemporalRelation.uniqueTruthAt [morning, conflict] (fun _ _ => true) 1 2 3 (1, 9) = none ∧
    TemporalRelation.uniqueTruthAt [morning] (fun _ _ => true) 3 2 1 (1, 9) = none ∧
    TemporalRelation.uniqueTruthAt [morning] (fun _ _ => true) 1 4 3 (1, 9) = none := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- AI：调用者带入时点、事实核验函数和选定的解释；解释可以不返回结果。
先核验关系的时效和法源，再核验投影解释的依据。返回的是这个查询时点的属性，
不能由此推出别的时点也成立。无适用解释、无可核依据或无结果时返回 `none`；
这不等于关系不成立，也不自动采用另一个解释。 -/
def TemporalRelation.projectAt [DecidableEq Instant]
    (relation : TemporalRelation Instant Left Kind Right) (instant : Instant)
    (sourceValid : SourceText → Instant → Bool)
    (query : Instant → TemporalRelation Instant Left Kind Right →
      Option (Key × Value × ConceptReading)) :
    Option (TemporalProperty Instant Left Key Value SourceText) := do
  let source := match relation.basis with
    | .recorded source => source
    | .interpreted reading => reading.source
  if !(relation.period.contains instant && sourceValid source instant) then none
  else
    let (key, value, interpretation) ← query instant relation
    if !sourceValid interpretation.source instant then none
    else some ⟨relation.left, key, value, ⟨fun t => decide (t = instant)⟩,
      .interpreted interpretation⟩

-- One stored relationship can support two different query-time projections.
-- Neither projection supplies a second fact, and an unavailable interpretation is unknown.
example (reading : ConceptReading) :
    let r : TemporalRelation Nat Nat Nat Nat := ⟨1, 2, 3, ⟨fun _ => true⟩, .recorded reading.source, true⟩
    let yes : SourceText → Nat → Bool := fun _ _ => true
    (r.projectAt 9 yes (fun _ e => some (e.kind, e.right, reading))).map (·.value) = some 3 ∧
    (r.projectAt 9 yes (fun _ e => some (e.kind, e.right + 1, reading))).map (·.value) = some 4 ∧
    (r.projectAt (Key := Nat) (Value := Nat) 9 (fun _ _ => false)
      (fun _ e => some (e.kind, e.right, reading))).isNone = true :=
  ⟨rfl, rfl, rfl⟩

end CnLaw.LegalModel
