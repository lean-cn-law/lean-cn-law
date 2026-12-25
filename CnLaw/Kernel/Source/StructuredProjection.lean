import CnLaw.Kernel.Entity.Objects
import CnLaw.Kernel.Interpretation.Model

/-! AI: Project typed record fields for an existing Norm comparison without creating a second legal model. -/
namespace CnLaw.LegalModel

/-- AI: Each field retains its own equality type; the comparison identifies only the field. -/
structure ProjectionField (α : Type) where
  name : Lean.Name
  agrees : α → α → Bool
  reflexive : ∀ value, agrees value value = true

def ProjectionField.on [DecidableEq β] (name : Lean.Name) (get : α → β) : ProjectionField α :=
  ⟨name, fun expected actual => decide (get expected = get actual), fun _ => by simp⟩

/-- AI: Unique field names let the existing comparator check an omission of each field individually. -/
structure StructuredFields (α : Type) where
  fields : List (ProjectionField α)
  unique : (fields.map ProjectionField.name).Nodup := by decide

def StructuredFields.normShape (shape : StructuredFields α) (model : LegalModel α) :
    LegalModel (List Lean.Name) :=
  ⟨model.reading, shape.fields.map ProjectionField.name⟩

def StructuredFields.matching (shape : StructuredFields α) (expected actual : α) : List Lean.Name :=
  (shape.fields.filter fun field => field.agrees expected actual).map ProjectionField.name

/-- AI: A field's value, not a textual label invented by the decoder, determines whether it matches. -/
def StructuredFields.decode (shape : StructuredFields α) (model : LegalModel α)
    (decodeRecord : String → Option α) (text : String) : Option (List Lean.Name) :=
  (decodeRecord text).map (shape.matching model.expected)

/-- AI: The source-composition profile projects its subject text from the same
ordered node mapping. A different quotation cannot inherit the projection. -/
def OrderedSourceMapping.sourceCompositionProjection {base : LegalModel Model}
    (mapping : OrderedSourceMapping base Component) (comparison : LegalModel (List Value))
    (sameSource : comparison.reading.source = base.reading.source := by decide) :
    EnumerationProjection comparison :=
  let _ := sameSource
  .sourceComposition comparison (mapping.components.head?.map SourceComponent.text |>.getD "")

/-- AI: Derive a review binding from a typed field or expression of the same
polymorphic model. The projection is authored once; the exporter infers its type. -/
def ReviewTypeBinding.projectAtType {Model Value : Type → Type}
    (model : ∀ Instant : Type, Model Instant) (select : ∀ {Instant : Type}, Model Instant → Value Instant) :
    ReviewTypeBinding :=
  .termAtType fun Instant => select (model Instant)

/-- AI: The same subject/property projection when the fields need no instant parameter. -/
def ReviewTypeBinding.property (model : Model) (subject : Model → Subject) (select : Model → Property) :
    ReviewTypeBinding :=
  .term (CnLaw.Objects.PropertyAttribution.mk (subject model) (select model))

end CnLaw.LegalModel
