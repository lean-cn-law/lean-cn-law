import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers

/-! 宪法第89条第1至12项。按指定版本核对明列职权；个案措施的效力另行判断。第18项的另行授权由 `assessArt89Grant` 核验。 -/
namespace CnLaw.Semantics.Constitution.CouncilFunctions
open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

inductive Edition where | enacted1982 | amended2004 | amended2018 deriving DecidableEq, Repr
inductive Function where
  | prescribeMeasures | makeAdministrativeRegulations | issueDecisions | issueOrders
  | submitBill (recipient : OrgId)
  | assignMinistryAndCommissionDuties | leadMinistriesAndCommissions
  | leadNationalAdministrationOutsideDepartments
  | leadLocalAdministrativeOrgans | divideCentralAndProvincialAdministrativePowers
  | prepareDevelopmentPlan | implementDevelopmentPlan | prepareBudget | executeBudget
  | leadAndManageEconomy | leadAndManageUrbanRuralConstruction | leadAndManageEcologicalCivilization
  | leadManageEducation | leadManageScience | leadManageCulture | leadManageHealth | leadManageSports | leadManageFamilyPlanning
  | leadManageCivilAffairs | leadManagePublicSecurity | leadManageJudicialAdministration | leadManageSupervision
  | manageForeignAffairs | concludeTreatiesWithForeignStates | concludeAgreementsWithForeignStates
  | leadManageDefenseConstruction | leadManageEthnicAffairs | safeguardMinorityEquality | safeguardRegionalAutonomy
  | protectOverseasChineseLegitimateInterests | protectReturneeLawfulInterests | protectRelativesLawfulInterests
  deriving DecidableEq, Repr

/-- 核对该版本为指定机关明列的职权；提出议案时还核对受案机关。 -/
def item (edition : Edition) (actor : OrgId) (action : Function) : Option Nat := do
  guard (actor == stateCouncilOrgId)
  match action with
  | .prescribeMeasures | .makeAdministrativeRegulations | .issueDecisions | .issueOrders => return 1
  | .submitBill recipient =>
    guard (recipient == npcOrgId || recipient == npcscOrgId)
    return 2
  | .assignMinistryAndCommissionDuties | .leadMinistriesAndCommissions
  | .leadNationalAdministrationOutsideDepartments => return 3
  | .leadLocalAdministrativeOrgans | .divideCentralAndProvincialAdministrativePowers => return 4
  | .prepareDevelopmentPlan | .implementDevelopmentPlan | .prepareBudget | .executeBudget => return 5
  | .leadAndManageEconomy | .leadAndManageUrbanRuralConstruction => return 6
  | .leadAndManageEcologicalCivilization =>
    guard (edition == .amended2018)
    return 6

  | .leadManageEducation | .leadManageScience | .leadManageCulture | .leadManageHealth
  | .leadManageSports | .leadManageFamilyPlanning => return 7
  | .leadManageCivilAffairs | .leadManagePublicSecurity | .leadManageJudicialAdministration => return 8
  | .leadManageSupervision =>
    guard (edition != .amended2018)
    return 8
  | .manageForeignAffairs | .concludeTreatiesWithForeignStates | .concludeAgreementsWithForeignStates => return 9
  | .leadManageDefenseConstruction => return 10
  | .leadManageEthnicAffairs | .safeguardMinorityEquality | .safeguardRegionalAutonomy => return 11
  | .protectOverseasChineseLegitimateInterests | .protectReturneeLawfulInterests | .protectRelativesLawfulInterests => return 12

/-- 第89条第8项明列的工作可直接核对。其他事项须有适用于该版本及事项的依据。 -/
def eighthItemScope (edition : Edition) (action : Function)
    (applicableBasis : Edition → Function → FactStatus) : FactStatus :=
  if item edition stateCouncilOrgId action == some 8 then .established
  else applicableBasis edition action

/-- 第89条第1项规定“根据宪法和法律”。具体行为的依据由调用方提供，机关职权归属不能单独证明个案合法。 -/
def firstItemBasis (actor : OrgId) (action : Function) (basis : FactStatus) :=
  (FactStatus.ofBool (item .amended2018 actor action == some 1)).and basis
end CnLaw.Semantics.Constitution.CouncilFunctions
