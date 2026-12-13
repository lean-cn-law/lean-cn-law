-- @norm-verify-advisory
import CnLaw.Semantics.CivilCommercial.GeneralProvisions.ExactTimePeriodNormCheck
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.LocalLegislation
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.DeputiesAndPowers
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Establishment
import CnLaw.Semantics.Constitution.StateInstitutions.CentralMilitaryCommission
import CnLaw.Semantics.Constitution.StateInstitutions.StateCouncil.DepartmentalWork
import CnLaw.Semantics.Constitution.StateInstitutions.StateCouncil.CouncilAdministration
import CnLaw.Semantics.Constitution.StateInstitutions.StateCouncil.CouncilFunctions
import CnLaw.Semantics.Constitutional.Legislation.NormSource2023
import CnLaw.Semantics.Constitution.StateInstitutions.StateCouncil.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.StateCouncil.OrganicLawNormSource2024
import CnLaw.Semantics.Constitution.StateInstitutions.Presidency
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.DeputyMandate
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeWork
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.MotionsAndQuestions
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeDecisions
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeDistinctions
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteePersonnel
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeReview
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeLegislationNormCheck
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeLists
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.DeputyProtection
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

#guard (CnLaw.Semantics.Constitution.LocalOrgans.establishmentRegressions
  NormSemanticsPilot.constitution
  (include_str "../../corpus/constitution-history/edition-1982.txt")
  (include_str "../../corpus/constitution-history/edition-2004.txt")
  (include_str "../../corpus/constitution-history/edition-2018.txt")).all id

#guard (CnLaw.Semantics.Constitution.LocalOrgans.DeputiesAndPowers.deputiesRegressions
  NormSemanticsPilot.constitution
  (include_str "../../corpus/constitution-history/edition-1982.txt")
  (include_str "../../corpus/constitution-history/edition-2004.txt")
  (include_str "../../corpus/constitution-history/edition-2018.txt")
  (include_str "../../corpus/constitution-history/amendment-1993.txt")
  (include_str "../../corpus/constitution-history/amendment-2004.txt")).all id

#guard (CnLaw.Semantics.Constitution.LocalOrgans.LocalLegislation.localLegislationRegressions
  NormSemanticsPilot.constitution
  (include_str "../../corpus/constitution-history/edition-1982.txt")
  (include_str "../../corpus/constitution-history/edition-2004.txt")
  (include_str "../../corpus/constitution-history/edition-2018.txt")
  (include_str "../../corpus/constitution-history/amendment-2018.txt")).all id

#guard (CnLaw.Semantics.Constitution.CentralMilitaryCommission.centralMilitaryCommissionNormRegressions
  NormSemanticsPilot.constitution
  (include_str "../../corpus/constitution-history/edition-1982.txt")
  (include_str "../../corpus/constitution-history/edition-2004.txt")
  (include_str "../../corpus/constitution-history/edition-2018.txt")).all id

#guard (CnLaw.Semantics.Constitution.CouncilAdministration.councilAdministrationNormRegressions
  NormSemanticsPilot.constitution
  (include_str "../../corpus/constitution-history/edition-2018.txt")
  (include_str "../../corpus/constitution-history/edition-2004.txt")
  (include_str "../../corpus/constitution-history/edition-1982.txt")
  (include_str "../../corpus/constitution-history/amendment-2004.txt")).all id

#guard (CnLaw.Semantics.Constitution.DepartmentalWork.departmentalWorkNormRegressions
  NormSemanticsPilot.constitution NormSemanticsPilot.legislation2023
  (include_str "../../corpus/constitution-history/edition-1982.txt")
  (include_str "../../corpus/constitution-history/edition-2004.txt")
  (include_str "../../corpus/constitution-history/edition-2018.txt")).all id

#guard (CnLaw.Semantics.Constitution.Presidency.presidencyNormRegressions
  NormSemanticsPilot.constitution
  (include_str "../../corpus/constitution-history/edition-1982.txt")
  (include_str "../../corpus/constitution-history/edition-2004.txt")
  (include_str "../../corpus/constitution-history/edition-2018.txt")
  (include_str "../../corpus/constitution-history/amendment-2018.txt")).all id

#guard (CnLaw.Semantics.Constitution.DeputyProtection.deputyProtectionNormRegressions
  NormSemanticsPilot.constitution
  (include_str "../../corpus/constitution-history/edition-2018.txt")).all id

#guard (CnLaw.Semantics.Constitution.DeputyMandate.deputyMandateNormRegressions
  NormSemanticsPilot.constitution
  (include_str "../../corpus/constitution-history/edition-2018.txt")
  (include_str "../../corpus/constitution-history/edition-2004.txt")).all id

#guard (CnLaw.Semantics.Constitution.CommitteeDecisions.committeeDecisionsNormRegressions
  NormSemanticsPilot.constitution
  (include_str "../../corpus/constitution-history/edition-2018.txt")
  (include_str "../../corpus/constitution-history/edition-2004.txt")).all id

#guard (CnLaw.Semantics.Constitution.CommitteeDistinctions.committeeDistinctionsNormRegressions
  NormSemanticsPilot.constitution
  (include_str "../../corpus/constitution-history/edition-2004.txt")
  (include_str "../../corpus/constitution-history/edition-2018.txt")).all id

#guard (CnLaw.Semantics.Constitution.CommitteeLists.committeeListsNormRegressions
  NormSemanticsPilot.constitution
  (include_str "../../corpus/constitution-history/edition-2004.txt")
  (include_str "../../corpus/constitution-history/edition-2018.txt")).all id

#guard (CnLaw.Semantics.Constitution.CommitteePersonnel.committeePersonnelNormRegressions
  NormSemanticsPilot.constitution
  (include_str "../../corpus/constitution-history/edition-2018.txt")
  (include_str "../../corpus/constitution-history/edition-2004.txt")).all id

#guard (CnLaw.Semantics.Constitution.CommitteeReview.committeeReviewNormRegressions
  NormSemanticsPilot.constitution
  (include_str "../../corpus/constitution-history/edition-2004.txt")
  (include_str "../../corpus/constitution-history/edition-2018.txt")).all id

#guard (CnLaw.Semantics.Constitution.CommitteeWork.committeeWorkNormRegressions
  NormSemanticsPilot.constitution
  (include_str "../../corpus/constitution-history/edition-2018.txt")
  (include_str "../../corpus/constitution-history/edition-2004.txt")).all id

#guard (CnLaw.Semantics.Constitution.MotionsAndQuestions.motionsAndQuestionsNormRegressions
  NormSemanticsPilot.constitution
  (include_str "../../corpus/constitution-history/edition-2004.txt")
  (include_str "../../corpus/constitution-history/edition-2018.txt")).all id
