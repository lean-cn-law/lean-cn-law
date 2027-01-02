import CnLaw.Kernel.Entity.ObjectId

/-! The former organization-reference vocabulary is static compatibility data,
not a claim that an object has a category at any time. -/
namespace CnLaw.Organization

/-- Extensible classification tag for an organization's statutory status
(defined by versioned semantic modules rather than a closed kernel enum). -/
structure OrgType where
  key : String
  deriving DecidableEq, Repr, Inhabited

end CnLaw.Organization

namespace CnLaw.Objects.ObjectRef

/-- The historical unscoped organization-type vocabulary. Its key supplies
no evidence of classification. -/
def legacyOrganizationSystem : ObjectId := ⟨"classification.compatibility.organization-type"⟩

@[match_pattern]
abbrev organization := ObjectRef.object

abbrev organizationType (category : CnLaw.Organization.OrgType) : ObjectRef :=
  .category legacyOrganizationSystem (ObjectId.ofString category.key)

end CnLaw.Objects.ObjectRef
