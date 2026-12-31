import CnLaw.Kernel.Metadata.StaticTags
import CnLaw.Semantics.Constitution.Editions

namespace LightMetadataCompatibility
open Lean CnLaw.LegalModel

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

end LightMetadataCompatibility
