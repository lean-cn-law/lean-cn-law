import CnLaw.Semantics.Constitutional.Constitution.InstitutionalPowers

/-! Constitution art. 89(1–12). Express attribution in the specified edition.
This classification does not decide the validity of an individual measure.
Item 18 has its own grant-evidence entry point, `assessArt89Grant`. -/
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

/-- Only expressly listed functions of the specified organ, recipient and edition. -/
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

/-- Art. 89(8): expressly named functions suffice. For a further matter the
caller must establish its inclusion on an applicable legal basis. -/
def eighthItemScope (edition : Edition) (action : Function)
    (applicableBasis : Edition → Function → FactStatus) : FactStatus :=
  if item edition stateCouncilOrgId action == some 8 then .established
  else applicableBasis edition action

/-- Art. 89(1) requires a constitutional and statutory basis. The caller
supplies evidence applicable to the particular act; attribution alone is insufficient. -/
def firstItemBasis (actor : OrgId) (action : Function) (basis : FactStatus) :=
  (FactStatus.ofBool (item .amended2018 actor action == some 1)).and basis
end CnLaw.Semantics.Constitution.CouncilFunctions
