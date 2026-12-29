-- @audit-tag stable-data-certificate
import CnLaw.Semantics.Constitution.StateInstitutions.StateCouncil.StableDataSource
import CnLaw.Semantics.Constitution.StateInstitutions.StateCouncil.StableData

namespace CnLaw.Semantics.Constitution.StateCouncil

/-- A stale payload, failed selected source or unresolved identity fails closed.
  The generated list and heads must agree with the actual selected syntax. -/
theorem stableData_agrees_with_selected_source :
    StableDataSource.selected? = some
      { offices := StableData.offices, councilHead := StableData.councilHead,
        ministryHead := StableData.ministryHead, commissionHead := StableData.commissionHead,
        compositionOrigin := StableData.compositionOrigin, councilOrigin := StableData.councilOrigin,
        departmentOrigin := StableData.departmentOrigin } := by
  decide +kernel

end CnLaw.Semantics.Constitution.StateCouncil

#print axioms CnLaw.Semantics.Constitution.StateCouncil.stableData_agrees_with_selected_source
