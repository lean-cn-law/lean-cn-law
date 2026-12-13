-- @norm-verify-advisory
import CnLaw.Semantics.CivilCommercial.GeneralProvisions.ExactTimePeriodNormCheck
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.LocalLegislationNormCheck
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.DeputiesAndPowersNormCheck
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.EstablishmentNormCheck
import CnLaw.Semantics.Constitution.StateInstitutions.CentralMilitaryCommissionNormCheck
import CnLaw.Semantics.Constitution.StateInstitutions.StateCouncil.DepartmentalWorkNormCheck
import CnLaw.Semantics.Constitution.StateInstitutions.StateCouncil.CouncilAdministrationNormCheck
import CnLaw.Semantics.Constitution.StateInstitutions.StateCouncil.CouncilFunctions
import CnLaw.Semantics.Constitutional.Legislation.NormSource2023
import CnLaw.Semantics.Constitution.StateInstitutions.StateCouncil.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.StateCouncil.OrganicLawNormSource2024
import CnLaw.Semantics.Constitution.StateInstitutions.PresidencyNormCheck
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.DeputyMandateNormCheck
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeWorkNormCheck
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.MotionsAndQuestionsNormCheck
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeDecisionsNormCheck
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeDistinctionsNormCheck
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteePersonnelNormCheck
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeReviewNormCheck
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeLegislationNormCheck
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeListsNormCheck
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.DeputyProtectionNormCheck
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.StandingCommitteeTermNormCheck
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.LegislativePowersNormCheck
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.RepresentationEvidenceNormCheck
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.PersonnelNormCheck
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CongressNormCheck
import CnLaw.Semantics.Shared.ComparisonConditions
import CnLaw.Semantics.Constitution.StateInstitutions.ConstitutionSemanticsNormCheck
import CnLaw.Semantics.Constitution.StateInstitutions.SupervisionCommissionHistoryNormCheck
import CnLaw.Semantics.CivilCommercial.GeneralProvisions.CrossProvisionNormCheck
import CnLaw.Semantics.Constitutional.Legislation.OrganizationAuthorityNormCheck
import CnLaw.Semantics.Constitution.StateInstitutions.ConstitutionAuthorityNormCheck

/-! Explicit, advisory cross-layer checking target (not part of default builds). -/

-- 国务院组织专题：统一入口只注入真实来源并运行模型回归。
#guard (CnLaw.Semantics.Constitution.StateCouncil.organizationNormRegressions
  NormSemanticsPilot.constitution NormSemanticsPilot.organic
  (include_str "../../corpus/constitution-history/edition-1982.txt")
  (include_str "../../corpus/constitution-history/edition-2004.txt")
  (include_str "../../corpus/constitution-history/edition-2018.txt")).all id

#guard (CnLaw.Semantics.Constitution.CouncilFunctions.councilFunctionRegressions
  NormSemanticsPilot.constitution NormSemanticsPilot.legislation2023
  (include_str "../../corpus/constitution-history/edition-1982.txt")
  (include_str "../../corpus/constitution-history/edition-2004.txt")
  (include_str "../../corpus/constitution-history/edition-2018.txt")
  (include_str "../../corpus/constitution-history/amendment-2018.txt")).all id
