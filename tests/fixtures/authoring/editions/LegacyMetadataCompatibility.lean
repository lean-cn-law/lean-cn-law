import CnLaw.Kernel.Metadata.Declarations
import CnLaw.Semantics.Constitution.GeneralPrinciples.AdministrativeDivisions
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

namespace LegacyMetadataCompatibility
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
    throwError "old Declarations entry no longer exposes the same static metadata"
  unless projectionTag.hasTag env ``CnLaw.Semantics.Constitution.LocalOrgans.firstParagraphProjection &&
      projectionTag.hasTag env ``CnLaw.Semantics.Constitution.LocalOrgans.secondParagraphEdgesProjection &&
      projectionTag.hasTag env ``CnLaw.Semantics.Constitution.LocalOrgans.ethnicAutonomousAreasProjection &&
      organizationTag.hasTag env ``CnLaw.Semantics.OrganizationAuthority.npcNames &&
      organizationTag.hasTag env ``CnLaw.Semantics.OrganizationAuthority.npcscNames do
    throwError "legacy reviewer and organization metadata were not retained"

end LegacyMetadataCompatibility
