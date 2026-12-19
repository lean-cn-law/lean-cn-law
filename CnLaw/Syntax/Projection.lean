import CnLaw.Syntax.Article
import CnLaw.Kernel.ActorIdentityEvidence

/-! AI: One typed projection supplies the grammatical anchor, the edition-bound model and
the review binding. No token spelling is used to choose a semantic projection. -/
namespace CnLaw.Syntax

open CnLaw.LegalModel


/-! AI: These functions express common typed claims about a named group. They
reuse the declared group identity and never infer actual members from its name. -/
namespace GroupClaims

variable {Group Status : Type}

def classification (group : (Time : Type) → TemporalConcept Group) (kind : Lean.Name)
    (Time : Type) (hasKindAt : Time → Group → Lean.Name → Prop) (instant : Time) : Prop :=
  hasKindAt instant (group Time).id kind

def membership (group : (Time : Type) → TemporalConcept Group)
    (Time Identity : Type) (belongsAt : Time → Identity → Group → Prop)
    (instant : Time) (identity : Identity) : Prop :=
  belongsAt instant identity (group Time).id

def memberKind (group : (Time : Type) → TemporalConcept Group) (kind : Lean.Name)
    (Time Identity : Type) (hasKindAt : Time → Identity → Lean.Name → Prop)
    (belongsAt : Time → Identity → Group → Prop) (instant : Time) (identity : Identity) : Prop :=
  membership group Time Identity belongsAt instant identity → hasKindAt instant identity kind

def membershipFromStatus (group : (Time : Type) → TemporalConcept Group)
    (kind : Lean.Name) (status : Status)
    (Time Identity : Type) (hasKindAt : Time → Identity → Lean.Name → Prop)
    (hasStatusAt : Time → Identity → Status → Prop) (belongsAt : Time → Identity → Group → Prop)
    (instant : Time) (identity : Identity) : Prop :=
  hasKindAt instant identity kind →
    hasStatusAt instant identity status → membership group Time Identity belongsAt instant identity

end GroupClaims

structure NodeProjection (Sentence : Type → Type) (Subject : Type) (Value : Type → Type) where
  anchor : Anchor
  sentence : BoundSentenceSyntax Sentence Subject
  project : ∀ Instant : Type, Value Instant

def NodeProjection.layout (node : NodeProjection Sentence Subject Value) : Layout :=
  .anchored node.anchor

def NodeProjection.review (node : NodeProjection Sentence Subject Value) : ReviewTypeBinding :=
  .reducedTermAtType node.project

def NodeProjection.modelAt? (node : NodeProjection Sentence Subject Value)
    (selected : ReadingTree) (Instant : Type) : Option (LegalModel (Value Instant)) :=
  let original := (node.sentence.model Instant).reading.source
  let target := selected.reading.source
  if original.provision.law == target.provision.law &&
      original.provision.article == target.provision.article &&
      original.provision.paragraph == target.provision.paragraph &&
      original.quotation == target.quotation then
    selected.project? node.anchor.slot node.anchor.role (node.project Instant)
  else none

/-- AI: A paired marker can reuse the same typed field without defining another model. -/
def NodeProjection.field {Sentence Value : Type → Type} {Subject : Type}
    (sentence : BoundSentenceSyntax Sentence Subject) (slot : Lean.Name) (role : PhraseKind)
    (select : ∀ {Instant : Type}, Sentence Instant → Value Instant) :
    NodeProjection Sentence Subject Value :=
  ⟨⟨slot, role⟩, sentence, fun Instant => select (sentence.syntax.model Instant)⟩

def NodeProjection.atSlot (node : NodeProjection Sentence Subject Value) (key : Lean.Name) :
    NodeProjection Sentence Subject Value :=
  {node with anchor := {node.anchor with slot := key}}

def NodeProjection.modification {Sentence Value : Type → Type} {Subject : Type} (sentence : BoundSentenceSyntax Sentence Subject)
    (slot : Lean.Name) (field : ∀ {Instant : Type}, Sentence Instant → Value Instant) :
    NodeProjection Sentence Subject (fun Instant => CnLaw.Objects.PropertyAttribution Subject (Value Instant)) :=
  ⟨⟨slot, .modifier⟩, sentence, fun Instant => sentence.syntax.modifies field Instant⟩

def NodeProjection.coordination {Sentence Left Right : Type → Type} {Subject : Type} (sentence : BoundSentenceSyntax Sentence Subject)
    (slot : Lean.Name) (left : ∀ {Instant : Type}, Sentence Instant → Left Instant)
    (right : ∀ {Instant : Type}, Sentence Instant → Right Instant) :
    NodeProjection Sentence Subject
      (fun Instant => CnLaw.Objects.PropertyCoordination Subject (Left Instant) (Right Instant)) :=
  ⟨⟨slot, .coordination⟩, sentence, fun Instant => sentence.syntax.coordinates left right Instant⟩

/-- AI: A punctuation anchor projects the entire typed coordination group. -/
def NodeProjection.coordinationGroup {Sentence First Second : Type → Type} {Subject : Type}
    {Rest : Type → List Type} (sentence : BoundSentenceSyntax Sentence Subject) (slot : Lean.Name)
    (first : ∀ {Instant : Type}, Sentence Instant → First Instant)
    (second : ∀ {Instant : Type}, Sentence Instant → Second Instant)
    (rest : ∀ {Instant : Type}, Sentence Instant → CnLaw.Objects.PropertyTail (Rest Instant)) :
    NodeProjection Sentence Subject
      (fun Instant => CnLaw.Objects.PropertyCoordinationGroup Subject (First Instant) (Second Instant) (Rest Instant)) :=
  ⟨⟨slot, .coordination⟩, sentence, fun Instant => sentence.syntax.coordinateGroup first second rest Instant⟩

/-- AI: Some values have a static type even though the provenance and applicable reading vary. -/
def NodeProjection.fixedReview (node : NodeProjection Sentence Subject (fun _ => Value)) :
    ReviewTypeBinding :=
  .reducedTerm (node.project CnLaw.TemporalValidity.Day)

/-- AI: Reuse the one authored typed node in the layout, review and model exports. -/
def NodeProjection.leaf (node : NodeProjection Sentence Subject Value) : Layout :=
  .projected ⟨node.anchor, node.review, fun selected Instant =>
    match node.modelAt? selected Instant with
    | some model => some ⟨Value Instant, model⟩
    | none => none⟩

def NodeProjection.fixedLeaf (node : NodeProjection Sentence Subject (fun _ => Value)) : Layout :=
  .projected ⟨node.anchor, node.fixedReview, fun selected Instant =>
    match node.modelAt? selected Instant with
    | some model => some ⟨Value, model⟩
    | none => none⟩

/-- An authored word points at an existing, possibly time-parameterized projection.
The syntax-tree word supplies the spelling; the projection supplies the model and its date. -/
def NodeProjection.word (node : NodeProjection Sentence Subject Value)
    (review : SourceComponent Component) : ClauseTree Component :=
  .projected node.leaf review

/-- Point at a local relation without repeating its own anchor. -/
def NodeProjection.localWord (node : NodeProjection Sentence Subject Value)
    (review : SourceComponent Component) : ClauseTree Component :=
  node.word review

/-- Reuse a declared projection at another word, retaining its own anchor. -/
def NodeProjection.refWord (node : NodeProjection Sentence Subject Value)
    (slot : Lean.Name) (review : SourceComponent Component) : ClauseTree Component :=
  (node.atSlot slot).word review

/-- The tree supplies the punctuation and its native category. These two
local references supply the legal readings of the already declared members. -/
def NodeProjection.pairedWord {Sentence Left Right : Type → Type} {Subject : Type}
    (left : NodeProjection Sentence Subject Left)
    (right : NodeProjection Sentence Subject Right)
    (slot : Lean.Name) (review : SourceComponent Component) : ClauseTree Component :=
  (coordinationGroup (Rest := fun _ => []) left.sentence slot
    (fun {Instant} _ => left.project Instant)
    (fun {Instant} _ => right.project Instant) (fun _ => ())).word review

/-- A modifier which introduces a projection once, at this word. The result type
is fixed; the source checks in `modelAt?` still apply at the selected instant. -/
def NodeProjection.fixedModifierWord {Sentence : Type → Type} {Subject Value : Type}
    (sentence : BoundSentenceSyntax Sentence Subject) (slot : Lean.Name)
    (select : ∀ {Instant : Type}, Sentence Instant → Value)
    (review : SourceComponent Component) : ClauseTree Component :=
  .projected (NodeProjection.field (Value := fun _ => Value) sentence slot .modifier select).fixedLeaf review

/-- AI: The projected term supplies the domain; the syntax anchor stays available
separately and is never chosen by the display label. -/
def NodeProjection.classifiedLeaf {Sentence Value : Type → Type} {Subject : Type}
    (node : NodeProjection Sentence Subject Value)
    [domain : ReviewDomain (Value CnLaw.TemporalValidity.Day)]
    (text explanation : String) (component : Component) (facets : List ReviewScopeFacet := [])
    (ai : List CnLaw.Interpretation.ReviewAuthoredField := []) : ClauseTree Component :=
  .projected node.leaf ⟨text, domain.key, explanation, component, facets, ai⟩

def NodeProjection.classifiedFixedLeaf {Sentence : Type → Type} {Subject Value : Type}
    (node : NodeProjection Sentence Subject (fun _ => Value))
    [domain : ReviewDomain Value]
    (text explanation : String) (component : Component) (facets : List ReviewScopeFacet := [])
    (ai : List CnLaw.Interpretation.ReviewAuthoredField := []) : ClauseTree Component :=
  .projected node.fixedLeaf ⟨text, domain.key, explanation, component, facets, ai⟩

/-- Reuse selected classification readings in the citing provision's window.
The author supplies the competing readings and their scope, not a second date check for each. -/
def ClauseTree.retainedCitingClassification {Component : Type u}
    {Instant Concept Identity Subject Property Value : Type} {Criterion : ConceptReading → Type}
    (anchor : Anchor) (word : SourceComponent Component)
    (sourceInForce : CnLaw.TemporalValidity.EditionClock Instant → Instant → CnLaw.LawSource.SourceText → Bool)
    (window : CnLaw.TemporalValidity.ProvisionWindow)
    (resolve : CnLaw.LawSource.SourceText → Option (ClauseFieldUse Value))
    (sourceTitle : String)
    (first second : ConceptReading × String × List CnLaw.Interpretation.Method ×
      DatedInterpretation (fun t => ObjectClassificationQuery t Concept Identity Subject Property Criterion))
    (context : CnLaw.LawSource.SourceText → Bool := fun _ => true)
    (withoutContext : SourceComponent Component → SourceComponent Component := id) :
    ClauseTree Component :=
  let candidate := fun (reading, key, methods, interpretation) =>
    unverifiedRangeReading reading key sourceTitle methods
      (interpretation.judgesObjectDuring (Instant := Instant) window true)
  ClauseTree.retainedCitingCandidates anchor word
    (fun source facts => sourceInForce facts.clock facts.instant source = true)
    resolve (candidate first) (candidate second) context withoutContext

namespace NodeCompetition

private def observingScope {Facts Instant Requirement : Type}
    (observe : Facts → Instant → ScopeCondition Requirement) (domain : Facts → Instant → Prop) :
    Candidate Facts Instant Bool :=
  let answer facts instant :=
    match observe facts instant with
    | .established => some true
    | .excluded => some false
    | .requires _ => none
  ⟨.anonymous, domain,
    fun facts instant actual => answer facts instant = some actual,
    fun _ _ _ _ left right => Option.some.inj (left.symm.trans right)⟩

open CnLaw.Semantics.Shared.LegalIdentityRelations in
/-- Bind the recorded-identity witness adapter to the authored alternatives.
The live query still validates legal sources and actual case facts separately. -/
def Alternatives.withRecordedIdentity {Model Instant : Type}
    (readings : Alternatives Model) (scope : Model → ActorIdentityScope)
    (domain : (CnLaw.Organization.OrgId ⊕ CnLaw.Objects.PersonId) → Instant → Prop) :
    Alternatives Model :=
  readings.withObservation fun model =>
    observingScope
      (fun (facts : (CnLaw.Organization.OrgId ⊕ CnLaw.Objects.PersonId) ×
            IdentityHistory Instant CnLaw.LawSource.SourceText) instant =>
        (scope model).conditionAtInstant facts.2 (fun _ _ => false) instant facts.1)
      (fun facts instant => domain facts.1 instant)

/-- Compare the actual date-dependent classification, not a second evaluator.
The interpretation supplies its own required context; missing evidence is not a negative result. -/
def Candidate.objectClassification
    {Instant Concept Identity Subject Property : Type} {Criterion : ConceptReading → Type}
    (reading : ConceptReading) (window : CnLaw.TemporalValidity.ProvisionWindow)
    (candidate : Terminology.Candidate (DatedInterpretation
      (fun t => ObjectClassificationQuery t Concept Identity Subject Property Criterion))) :
    Candidate (ObjectClassificationQuery Instant Concept Identity Subject Property Criterion) Instant Bool :=
  let interpret := candidate.interpret reading
  ⟨candidate.key, fun q instant =>
      match interpret.requiredContext with
      | none => window.inForceAt q.clock instant
      | some context => window.inForceAt q.clock instant ∧ context.window.inForceAt q.clock instant,
    fun q instant answer => interpret.judgesObjectAt { q with instant } answer,
    fun q instant _ _ left right =>
      interpret.judgesObjectAt_unique { q with instant } left right⟩

end NodeCompetition

end CnLaw.Syntax
