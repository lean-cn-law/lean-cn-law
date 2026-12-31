import CnLaw.Kernel.Entity.Objects

open CnLaw CnLaw.Objects CnLaw.LegalModel
open CnLaw.Objects.RelationClaims

-- The exact prior category terms retain their identities and classification system.
example : Category.personRef = .category identitySystem Category.person := rfl
example : Category.organizationRef = .category identitySystem Category.organization := rfl
example : Category.socialClassRef = .category identitySystem Category.socialClass := rfl
example : Category.personRef.categoryKeyFor? identitySystem = some Category.person := by
  exact (ObjectRef.categoryKeyFor_exact Category.personRef identitySystem Category.person).2 rfl

private def subject : ObjectId := ObjectId.ofString "fixture.subject"
private def period : PropertyPeriod Nat := ⟨fun t => t == 1⟩
private def claims : List (DatedClaim Nat Nat) := [
  existenceRecord (ObjectId.ofString "fixture.existence") subject period (.recorded 1) true,
  classificationRecord (ObjectId.ofString "fixture.classification") identitySystem subject
    Category.person period (.recorded 2) true]

#guard Category.personRef.matchesAt subject claims (fun _ _ => true) 1 == some true
#guard Category.personRef.matchesAt subject claims (fun _ _ => true) 2 == none
#guard Category.organizationRef.matchesAt subject claims (fun _ _ => true) 1 == none
#guard Category.personRef.matchesAt subject ([] : List (DatedClaim Nat Nat))
    (fun _ _ => true) 1 == none
#check TemporalObjectRelation.uniqueAttributeAtFor
#check TemporalConcept.meaningAt
