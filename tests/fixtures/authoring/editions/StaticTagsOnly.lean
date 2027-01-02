import CnLaw.Kernel.Metadata.StaticTags
import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace LightMetadataCompatibility
open Lean CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.LegalModel CnLaw.Objects

@[legal_model] def exampleModel : Nat := 1
@[legal_action] inductive ExampleAction where
  | act
@[legal_non_action] inductive ExampleClassification where
  | category
@[legal_auxiliary "source-free fixture support"] def exampleAuxiliary : Bool := true
def ordinaryUnmarked : Nat := 2

run_cmd do
  let env ← getEnv
  unless modelTag.hasTag env ``exampleModel &&
      actionTypeTag.hasTag env ``ExampleAction &&
      nonActionTypeTag.hasTag env ``ExampleClassification &&
      !(modelTag.hasTag env ``ordinaryUnmarked) &&
      !(modelTag.hasTag env ``exampleAuxiliary) &&
      !(actionTypeTag.hasTag env ``ExampleClassification) &&
      !(nonActionTypeTag.hasTag env ``ExampleAction) &&
      editionFamilyTag.hasTag env ``CnLaw.Semantics.Constitution.editionFamily &&
      auxiliaryTag.getParam? env ``exampleAuxiliary == some "source-free fixture support" do
    throwError "shared static metadata was not preserved"
  unless !(getAttributeImpl env `norm_projection).isOk &&
      !(getAttributeImpl env `legal_organization).isOk do
    throwError "static author imports unexpectedly load reviewer-only metadata"

-- This synthetic fixture checks the closed author lowerer, not a legal classification.
edition_family for registered "fixture-organization-reference" titled "Synthetic reference only" where
  enacted ("2020-01-01", 20200101)

formalized_article referenceSample retained_from .enacted2020 where
  | S legacyReference source 1 "1"
    | NOUN "institution" => model legacyCategory : ObjectRef := (.organizationType ⟨"fixture.kind"⟩)
  | S scopedReference source 1 "2"
    | NOUN "institution" => model explicitCategory : ObjectRef := (.category ⟨"fixture.system"⟩ ⟨"fixture.kind"⟩)

private def authoredReferences : List ObjectRef :=
  referenceSample.sentences.flatMap fun sentence =>
    sentence.rows.flatMap fun timed => (timed.row.value.getD []).filterMap (·.referent)

#guard authoredReferences ==
  [.category ⟨"classification.compatibility.organization-type"⟩ ⟨"fixture.kind"⟩,
   .category ⟨"fixture.system"⟩ ⟨"fixture.kind"⟩]
#guard (ObjectRef.organizationType ⟨"fixture.kind"⟩).categoryKeyFor?
  ⟨"classification.compatibility.organization-type"⟩ == some ⟨"fixture.kind"⟩
#guard (ObjectRef.organizationType ⟨"fixture.kind"⟩).categoryKeyFor? ⟨"fixture.system"⟩ == none
#guard (ObjectRef.organizationType ⟨"fixture.kind"⟩) != .object ⟨"fixture.kind"⟩
#guard (ObjectRef.organization ⟨"fixture.member"⟩) == .object ⟨"fixture.member"⟩

end LightMetadataCompatibility
