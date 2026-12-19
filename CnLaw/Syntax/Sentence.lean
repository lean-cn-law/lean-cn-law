import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Objects
import CnLaw.Kernel.TemporalOrganization

/-! AI: Sentence-specific typing and review composition, outside the legal kernel.
The namespaces of previous public declarations are preserved for compatibility. -/

namespace CnLaw.Objects

/-- AI: A typed sentence and its subject, independent of any review display. -/
structure SentenceSyntax (Sentence : Type → Type) (Subject : Type) where
  model : ∀ Instant : Type, Sentence Instant
  subject : ∀ {Instant : Type}, Sentence Instant → Subject

/-- AI: Relate a sentence property to the subject it modifies. -/
def SentenceSyntax.modifies {Field : Type → Type} (sentence : SentenceSyntax Sentence Subject)
    (select : ∀ {Instant : Type}, Sentence Instant → Field Instant) (instant : Type) :
    PropertyAttribution Subject (Field instant) :=
  ⟨sentence.subject (sentence.model instant), select (sentence.model instant)⟩

/-- AI: Relate two properties in their source order, without adding logical conjunction. -/
def SentenceSyntax.coordinates {Left Right : Type → Type} (sentence : SentenceSyntax Sentence Subject)
    (left : ∀ {Instant : Type}, Sentence Instant → Left Instant)
    (right : ∀ {Instant : Type}, Sentence Instant → Right Instant) (instant : Type) :
    PropertyCoordination Subject (Left instant) (Right instant) :=
  ⟨sentence.subject (sentence.model instant), left (sentence.model instant), right (sentence.model instant)⟩

/-- AI: Preserve the typed member order of one source coordination group. -/
def SentenceSyntax.coordinateGroup {First Second : Type → Type} {Rest : Type → List Type}
    (sentence : SentenceSyntax Sentence Subject)
    (first : ∀ {Instant : Type}, Sentence Instant → First Instant)
    (second : ∀ {Instant : Type}, Sentence Instant → Second Instant)
    (rest : ∀ {Instant : Type}, Sentence Instant → PropertyTail (Rest Instant))
    (instant : Type) : PropertyCoordinationGroup Subject (First instant) (Second instant) (Rest instant) :=
  let value := sentence.model instant
  ⟨sentence.subject value, first value, second value, rest value⟩

end CnLaw.Objects

namespace CnLaw.LegalModel
open Lean

/-- AI: One source-bound sentence model. Its typed syntax projections inherit
the source and interpretation of the sentence supplied by the caller. -/
structure BoundSentenceSyntax (Sentence : Type → Type) (Subject : Type) where
  model : ∀ Instant : Type, LegalModel (Sentence Instant)
  subject : ∀ {Instant : Type}, Sentence Instant → Subject

def BoundSentenceSyntax.syntax (sentence : BoundSentenceSyntax Sentence Subject) :
    CnLaw.Objects.SentenceSyntax Sentence Subject :=
  ⟨fun Instant => (sentence.model Instant).expected, sentence.subject⟩

/-- AI: Project from the already selected legal model. For a historical query
use the model bound to that edition; projection does not select an edition. -/
def BoundSentenceSyntax.derive {Value : Type → Type} (sentence : BoundSentenceSyntax Sentence Subject)
    (relation : CnLaw.Objects.SentenceSyntax Sentence Subject → ∀ Instant : Type, Value Instant) (Instant : Type) :
    LegalModel (Value Instant) :=
  ⟨(sentence.model Instant).reading, relation sentence.syntax Instant⟩

def BoundSentenceSyntax.field {Field : Type → Type} (sentence : BoundSentenceSyntax Sentence Subject)
    (select : ∀ {Instant : Type}, Sentence Instant → Field Instant) (Instant : Type) :
    LegalModel (Field Instant) :=
  sentence.derive (fun syntaxModel t => select (syntaxModel.model t)) Instant

def BoundSentenceSyntax.modification {Field : Type → Type}
    (sentence : BoundSentenceSyntax Sentence Subject)
    (select : ∀ {Instant : Type}, Sentence Instant → Field Instant) (Instant : Type) :
    LegalModel (CnLaw.Objects.PropertyAttribution Subject (Field Instant)) :=
  sentence.derive (fun syntaxModel => syntaxModel.modifies select) Instant

def BoundSentenceSyntax.coordination {Left Right : Type → Type}
    (sentence : BoundSentenceSyntax Sentence Subject)
    (left : ∀ {Instant : Type}, Sentence Instant → Left Instant)
    (right : ∀ {Instant : Type}, Sentence Instant → Right Instant) (Instant : Type) :
    LegalModel (CnLaw.Objects.PropertyCoordination Subject (Left Instant) (Right Instant)) :=
  sentence.derive (fun syntaxModel => syntaxModel.coordinates left right) Instant

/-- AI: The author supplies the attributed field and its evidence, not an
algorithm for looking up a date or deciding a fact at that date. -/
def ReviewTypeBinding.organizationCategoryFrom {Sentence : Type → Type}
    (model : (Instant : Type) → LegalModel (Sentence Instant))
    (subject : ∀ {Instant : Type}, Sentence Instant → CnLaw.Organization.TemporalOrganization)
    (field : ∀ {Instant : Type}, ClauseField (Sentence Instant) CnLaw.Organization.OrgType)
    (category : CnLaw.Organization.OrganizationCategory)
    (validity : ∀ {Instant : Type}, Sentence Instant → CnLaw.TemporalValidity.ProvisionWindow)
    (readings : List ConceptReading)
    (sourceWindow : CnLaw.LawSource.Provision → Option CnLaw.TemporalValidity.ProvisionWindow) :
    ReviewTypeBinding :=
  .termAtType fun Instant =>
    CnLaw.Organization.TemporalOrganization.establishesClauseCategoryAt
      (Instant := Instant) (model Instant).expected subject field category validity readings sourceWindow

/-- AI: Evidence already bound by the sentence authoring entry, shared by
review projections. A source span alone does not select a semantic relation. -/
class SentenceReviewContext where
  Shape : Type → Type
  model : (Instant : Type) → LegalModel (Shape Instant)
  validity : CnLaw.TemporalValidity.ProvisionWindow
  readings : List ConceptReading
  sourceWindow : CnLaw.LawSource.Provision → Option CnLaw.TemporalValidity.ProvisionWindow

/-- AI: The author chooses two fields, not the clause's source and time data.
The field key only indexes the same temporary single-field query; it does not
declare another property or legal fact. -/
def ReviewTypeBinding.classification [ctx : SentenceReviewContext]
    (subject : ∀ {Instant : Type}, ctx.Shape Instant → CnLaw.Organization.TemporalOrganization)
    (category : ∀ {Instant : Type}, ctx.Shape Instant → CnLaw.Organization.OrganizationCategory) :
    ReviewTypeBinding :=
  organizationCategoryFrom ctx.model subject
    (fun {_} => ⟨`organizationClassification, fun sentence => (category sentence).id⟩)
    (category (ctx.model Unit).expected) (fun _ => ctx.validity) ctx.readings ctx.sourceWindow

/-- AI: Display a concept with its existing identity and the readings supplied
at the caller's actual instant. This does not select an authoritative meaning. -/
def ReviewTypeBinding.temporalConcept (key : Key) : ReviewTypeBinding :=
  .termAtType (α := fun Instant => (Instant → Key → List ConceptReading) → Instant → TemporalConcept Key)
    (fun (Instant : Type) (readingsAt : Instant → Key → List ConceptReading) (instant : Instant) =>
      ⟨key, readingsAt instant key⟩)

/-- AI: Review consumes the derived legal model, not a second, hand-built relation. -/
def ReviewTypeBinding.sentenceField {Field : Type → Type} (sentence : BoundSentenceSyntax Sentence Subject)
    (select : ∀ {Instant : Type}, Sentence Instant → Field Instant) : ReviewTypeBinding :=
  .termAtType fun Instant => (sentence.field select Instant).expected

def ReviewTypeBinding.sentenceModification {Field : Type → Type} (sentence : BoundSentenceSyntax Sentence Subject)
    (select : ∀ {Instant : Type}, Sentence Instant → Field Instant) : ReviewTypeBinding :=
  .termAtType fun Instant => (sentence.modification select Instant).expected

def ReviewTypeBinding.sentenceCoordination {Left Right : Type → Type}
    (sentence : BoundSentenceSyntax Sentence Subject)
    (left : ∀ {Instant : Type}, Sentence Instant → Left Instant)
    (right : ∀ {Instant : Type}, Sentence Instant → Right Instant) : ReviewTypeBinding :=
  .termAtType fun Instant => (sentence.coordination left right Instant).expected

/-- AI: A single authored review declaration supplies its existing sentence model,
explicitly retained editions, names for published identities, and the ordered fields. -/
syntax "reviewed_clause " ident " : " term " of " term:max " at " "." &"retained "
  term " in " ident &" as " ident " aliases_by_edition " term (" with_review_adapter " ident)? " := " term : command

macro_rules
  | `(reviewed_clause $mapping:ident : $component:term of $base:term at .retained
      $editions:term in $family:ident as $history:ident aliases_by_edition $names:term $[with_review_adapter $adapter:ident]? := $fields:term) =>
    `(@[legal_versioned_model] def $history :=
        LegalModel.Versioned.fromEditions $family id
          [LegalModel.Versioned.EditionCase.fromModel $editions $base] (namedProjections := $names)
      @[legal_versioned_components $history $[with_review_adapter $adapter]?] def $mapping : LegalModel.OrderedSourceMapping $base $component :=
        $fields)

/-- AI: For a time-parametric sentence, derive the syntax input and retain the
day-based source witness from the same model. The witness does not choose
a time type for the sentence projections passed to the review body. -/
syntax "reviewed_clause " ident " : " term " of_temporal " ident " at " "." &"retained "
  term " in " ident &" as " ident " aliases_by_edition " term
  " syntax_subject " term " := " "fun " ident " => " term : command

macro_rules
  | `(reviewed_clause $mapping:ident : $component:term of_temporal $base:ident at .retained
      $editions:term in $family:ident as $history:ident aliases_by_edition $names:term
      syntax_subject $subject:term := fun $sentence:ident => $fields:term) =>
    `(reviewed_clause $mapping : $component of ($base CnLaw.TemporalValidity.Day) at .retained
        $editions in $family as $history aliases_by_edition $names :=
      let $sentence := LegalModel.BoundSentenceSyntax.mk $base $subject
      $fields)

end CnLaw.LegalModel
