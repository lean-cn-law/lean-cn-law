import BeforeOriginal
import BeforeAlias

namespace AliasMatch
open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitutional.PeopleAssessors
-- Both sides import precisely the same attributes and kernel. The second copy only
-- renames its namespace, so the two versions can subsequently be imported together.
theorem allowance :
    RightsManagementAndGuarantees.art30AllowanceAndExpenseModel.expected =
    RightsManagementAndGuaranteesPrev.art30AllowanceAndExpenseModel.expected := by rfl

theorem employer :
    RightsManagementAndGuarantees.art29EmployerProtectionModel.expected =
    RightsManagementAndGuaranteesPrev.art29EmployerProtectionModel.expected := by rfl

end AliasMatch
