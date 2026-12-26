import CnLaw.Kernel.Syntax.Tree.Projection

/-! AI: Shared legal object names for the generic syntax review projection. -/
namespace CnLaw.Syntax

instance {Subject Value : Type} :
    CnLaw.Syntax.ReviewDomain (CnLaw.Objects.PropertyAttribution Subject Value) :=
  ⟨"modification", "属性归属", "Property attribution", some .relation⟩

instance {Subject Left Right : Type} :
    CnLaw.Syntax.ReviewDomain (CnLaw.Objects.PropertyCoordination Subject Left Right) :=
  ⟨"coordination", "属性并列", "Property coordination", some .relation⟩

instance : CnLaw.Syntax.ReviewDomain CnLaw.Organization.OrganizationCategory :=
  ⟨"organizationType", "组织类别", "Organization category", some .propertyCategory⟩

instance {Subject First Second : Type} {Rest : List Type} :
    CnLaw.Syntax.ReviewDomain (CnLaw.Objects.PropertyCoordinationGroup Subject First Second Rest) :=
  ⟨"coordination", "属性并列", "Property coordination", some .relation⟩

end CnLaw.Syntax
