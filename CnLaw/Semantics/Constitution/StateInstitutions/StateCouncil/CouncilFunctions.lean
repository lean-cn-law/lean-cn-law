import CnLaw.Kernel.LawSource
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers

/-! 宪法第89条第1至12项。按指定版本核对明列职权；个案措施的效力另行判断。第18项的另行授权由 `assessArt89Grant` 核验。 -/
namespace CnLaw.Semantics.Constitution.CouncilFunctions
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 形式化模型 -/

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
/-! ## 原文及模型期望 -/
def functionUniverse : List Function :=
  [.prescribeMeasures,.makeAdministrativeRegulations,.issueDecisions,.issueOrders,
    .submitBill npcOrgId,.submitBill npcscOrgId,.assignMinistryAndCommissionDuties,.leadMinistriesAndCommissions,
    .leadNationalAdministrationOutsideDepartments,.leadLocalAdministrativeOrgans,.divideCentralAndProvincialAdministrativePowers,
    .prepareDevelopmentPlan,.implementDevelopmentPlan,.prepareBudget,.executeBudget,.leadAndManageEconomy,
    .leadAndManageUrbanRuralConstruction,.leadAndManageEcologicalCivilization,
    .leadManageEducation,.leadManageScience,.leadManageCulture,.leadManageHealth,.leadManageSports,.leadManageFamilyPlanning,
    .leadManageCivilAffairs,.leadManagePublicSecurity,.leadManageJudicialAdministration,.leadManageSupervision,
    .manageForeignAffairs,.concludeTreatiesWithForeignStates,.concludeAgreementsWithForeignStates,.leadManageDefenseConstruction,
    .leadManageEthnicAffairs,.safeguardMinorityEquality,.safeguardRegionalAutonomy,.protectOverseasChineseLegitimateInterests,
    .protectReturneeLawfulInterests,.protectRelativesLawfulInterests]

/-- 第89条第1至12项的原文位置及由模型导出的明列职权。 -/
def councilFunctionBinding (i : Nat) : Option (CnLaw.LawSource.ScopeBinding Function) := do
  let quotation ← ["（一）根据宪法和法律，规定行政措施，制定行政法规，发布决定和命令；",
    "（二）向全国人民代表大会或者全国人民代表大会常务委员会提出议案；",
    "（三）规定各部和各委员会的任务和职责，统一领导各部和各委员会的工作，并且领导不属于各部和各委员会的全国性的行政工作；",
    "（四）统一领导全国地方各级国家行政机关的工作，规定中央和省、自治区、直辖市的国家行政机关的职权的具体划分；",
    "（五）编制和执行国民经济和社会发展计划和国家预算；",
    "（六）领导和管理经济工作和城乡建设、生态文明建设；",
    "（七）领导和管理教育、科学、文化、卫生、体育和计划生育工作；",
    "（八）领导和管理民政、公安、司法行政等工作；",
    "（九）管理对外事务，同外国缔结条约和协定；",
    "（十）领导和管理国防建设事业；",
    "（十一）领导和管理民族事务，保障少数民族的平等权利和民族自治地方的自治权利；",
    "（十二）保护华侨的正当的权利和利益，保护归侨和侨眷的合法的权利和利益；"][i]?
  return ⟨⟨.registered "cn_01_001","2018-03-11",⟨89,0⟩,"1"⟩, quotation,
    functionUniverse.filter (fun a => item .amended2018 stateCouncilOrgId a == some (i+1))⟩

/-! ## 模型回归 -/
example : item .amended2004 stateCouncilOrgId .leadManageSupervision = some 8 := by decide
example : item .amended2018 stateCouncilOrgId .leadManageSupervision = none := by decide

end CnLaw.Semantics.Constitution.CouncilFunctions
