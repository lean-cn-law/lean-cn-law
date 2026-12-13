import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers

/-! 宪法第89条第1至12项。按指定版本核对明列职权；个案措施的效力另行判断。第18项的另行授权由 `assessArt89Grant` 核验。 -/
namespace CnLaw.Semantics.Constitution.CouncilFunctions

/-! ## 法源声明 -/

@[legal_source] def functionSource1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨89,0⟩,"1"⟩
  quotation := "（一）根据宪法和法律，规定行政措施，制定行政法规，发布决定和命令；"

@[legal_source] def functionSource2 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨89,0⟩,"1"⟩
  quotation := "（二）向全国人民代表大会或者全国人民代表大会常务委员会提出议案；"

@[legal_source] def functionSource3 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨89,0⟩,"1"⟩
  quotation := "（三）规定各部和各委员会的任务和职责，统一领导各部和各委员会的工作，并且领导不属于各部和各委员会的全国性的行政工作；"

@[legal_source] def functionSource4 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨89,0⟩,"1"⟩
  quotation := "（四）统一领导全国地方各级国家行政机关的工作，规定中央和省、自治区、直辖市的国家行政机关的职权的具体划分；"

@[legal_source] def functionSource5 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨89,0⟩,"1"⟩
  quotation := "（五）编制和执行国民经济和社会发展计划和国家预算；"

@[legal_source] def functionSource6 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨89,0⟩,"1"⟩
  quotation := "（六）领导和管理经济工作和城乡建设、生态文明建设；"

@[legal_source] def functionSource7 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨89,0⟩,"1"⟩
  quotation := "（七）领导和管理教育、科学、文化、卫生、体育和计划生育工作；"

@[legal_source] def functionSource8 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨89,0⟩,"1"⟩
  quotation := "（八）领导和管理民政、公安、司法行政等工作；"

@[legal_source] def functionSource9 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨89,0⟩,"1"⟩
  quotation := "（九）管理对外事务，同外国缔结条约和协定；"

@[legal_source] def functionSource10 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨89,0⟩,"1"⟩
  quotation := "（十）领导和管理国防建设事业；"

@[legal_source] def functionSource11 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨89,0⟩,"1"⟩
  quotation := "（十一）领导和管理民族事务，保障少数民族的平等权利和民族自治地方的自治权利；"

@[legal_source] def functionSource12 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨89,0⟩,"1"⟩
  quotation := "（十二）保护华侨的正当的权利和利益，保护归侨和侨眷的合法的权利和利益；"

@[legal_source] def source1982Item6 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","1982-12-04",⟨89,0⟩,"1"⟩
  quotation := "（六）领导和管理经济工作和城乡建设；"

@[legal_source] def source1982Item8 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","1982-12-04",⟨89,0⟩,"1"⟩
  quotation := "（八）领导和管理民政、公安、司法行政和监察等工作；"

@[legal_source] def source2004Item6 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2004-03-14",⟨89,0⟩,"1"⟩
  quotation := "（六）领导和管理经济工作和城乡建设；"

@[legal_source] def source2004Item8 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2004-03-14",⟨89,0⟩,"1"⟩
  quotation := "（八）领导和管理民政、公安、司法行政和监察等工作；"

open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 形式化模型 -/

@[legal_model] inductive Edition where | enacted1982 | amended2004 | amended2018 deriving DecidableEq, Repr
@[legal_model] inductive Function where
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
@[legal_model] def item (edition : Edition) (actor : OrgId) (action : Function) : Option Nat := do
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
@[legal_model] def eighthItemScope (edition : Edition) (action : Function)
    (applicableBasis : Edition → Function → FactStatus) : FactStatus :=
  if item edition stateCouncilOrgId action == some 8 then .established
  else applicableBasis edition action

/-- 第89条第1项规定“根据宪法和法律”。具体行为的依据由调用方提供，机关职权归属不能单独证明个案合法。 -/
@[legal_model] def firstItemBasis (actor : OrgId) (action : Function) (basis : FactStatus) :=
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
@[law_binding] def functionBinding1 : CnLaw.LegalModel.ScopeBinding Function :=
  .ofSource functionSource1 (functionUniverse.filter (fun a => item .amended2018 stateCouncilOrgId a == some 1))

@[law_binding] def functionBinding2 : CnLaw.LegalModel.ScopeBinding Function :=
  .ofSource functionSource2 (functionUniverse.filter (fun a => item .amended2018 stateCouncilOrgId a == some 2))

@[law_binding] def functionBinding3 : CnLaw.LegalModel.ScopeBinding Function :=
  .ofSource functionSource3 (functionUniverse.filter (fun a => item .amended2018 stateCouncilOrgId a == some 3))

@[law_binding] def functionBinding4 : CnLaw.LegalModel.ScopeBinding Function :=
  .ofSource functionSource4 (functionUniverse.filter (fun a => item .amended2018 stateCouncilOrgId a == some 4))

@[law_binding] def functionBinding5 : CnLaw.LegalModel.ScopeBinding Function :=
  .ofSource functionSource5 (functionUniverse.filter (fun a => item .amended2018 stateCouncilOrgId a == some 5))

@[law_binding] def functionBinding6 : CnLaw.LegalModel.ScopeBinding Function :=
  .ofSource functionSource6 (functionUniverse.filter (fun a => item .amended2018 stateCouncilOrgId a == some 6))

@[law_binding] def functionBinding7 : CnLaw.LegalModel.ScopeBinding Function :=
  .ofSource functionSource7 (functionUniverse.filter (fun a => item .amended2018 stateCouncilOrgId a == some 7))

@[law_binding] def functionBinding8 : CnLaw.LegalModel.ScopeBinding Function :=
  .ofSource functionSource8 (functionUniverse.filter (fun a => item .amended2018 stateCouncilOrgId a == some 8))

@[law_binding] def functionBinding9 : CnLaw.LegalModel.ScopeBinding Function :=
  .ofSource functionSource9 (functionUniverse.filter (fun a => item .amended2018 stateCouncilOrgId a == some 9))

@[law_binding] def functionBinding10 : CnLaw.LegalModel.ScopeBinding Function :=
  .ofSource functionSource10 (functionUniverse.filter (fun a => item .amended2018 stateCouncilOrgId a == some 10))

@[law_binding] def functionBinding11 : CnLaw.LegalModel.ScopeBinding Function :=
  .ofSource functionSource11 (functionUniverse.filter (fun a => item .amended2018 stateCouncilOrgId a == some 11))

@[law_binding] def functionBinding12 : CnLaw.LegalModel.ScopeBinding Function :=
  .ofSource functionSource12 (functionUniverse.filter (fun a => item .amended2018 stateCouncilOrgId a == some 12))

@[law_binding] def historicFunctions1982 :=
  CnLaw.LegalModel.ValueBinding.ofSources source1982Item6 [source1982Item8] (item .enacted1982, eighthItemScope .enacted1982)

@[law_binding] def historicFunctions2004 :=
  CnLaw.LegalModel.ValueBinding.ofSources source2004Item6 [source2004Item8] (item .amended2004, eighthItemScope .amended2004)

@[law_binding] def firstItemBasisBinding :=
  CnLaw.LegalModel.ValueBinding.ofSource functionSource1 firstItemBasis

@[law_binding] def eighthItemScopeBinding :=
  CnLaw.LegalModel.ValueBinding.ofSource functionSource8 (eighthItemScope .amended2018)

/-- 已有审核入口复用明确的各项绑定，避免另建第二份法源清单。 -/
def councilFunctionBinding (i : Nat) : Option (CnLaw.LegalModel.ScopeBinding Function) :=
  [functionBinding1, functionBinding2, functionBinding3, functionBinding4, functionBinding5, functionBinding6, functionBinding7, functionBinding8, functionBinding9, functionBinding10, functionBinding11, functionBinding12][i]?

/-! ## 模型回归 -/
example : item .amended2004 stateCouncilOrgId .leadManageSupervision = some 8 := by decide
example : item .amended2018 stateCouncilOrgId .leadManageSupervision = none := by decide

end CnLaw.Semantics.Constitution.CouncilFunctions
