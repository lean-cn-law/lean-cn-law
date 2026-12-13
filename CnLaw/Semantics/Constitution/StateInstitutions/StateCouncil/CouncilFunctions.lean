import CnLawNormVerify.Comparison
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
/-! ## 原文术语映射 -/

private def readActions : String → Option (List Function)
  | "根据宪法和法律，规定行政措施，制定行政法规，发布决定和命令" =>
    some [.prescribeMeasures,.makeAdministrativeRegulations,.issueDecisions,.issueOrders]
  | "向全国人民代表大会或者全国人民代表大会常务委员会提出议案" =>
    some [.submitBill npcOrgId,.submitBill npcscOrgId]
  | "向全国人民代表大会常务委员会或者全国人民代表大会提出议案" =>
    some [.submitBill npcscOrgId,.submitBill npcOrgId]
  | "规定各部和各委员会的任务和职责，统一领导各部和各委员会的工作，并且领导不属于各部和各委员会的全国性的行政工作" =>
    some [.assignMinistryAndCommissionDuties,.leadMinistriesAndCommissions,.leadNationalAdministrationOutsideDepartments]
  | "统一领导全国地方各级国家行政机关的工作，规定中央和省、自治区、直辖市的国家行政机关的职权的具体划分" =>
    some [.leadLocalAdministrativeOrgans,.divideCentralAndProvincialAdministrativePowers]
  | "编制和执行国民经济和社会发展计划和国家预算" =>
    some [.prepareDevelopmentPlan,.implementDevelopmentPlan,.prepareBudget,.executeBudget]
  | "领导和管理经济工作和城乡建设、生态文明建设" =>
    some [.leadAndManageEconomy,.leadAndManageUrbanRuralConstruction,.leadAndManageEcologicalCivilization]
  | "统一领导全国地方各级国家行政机关的工作" => some [.leadLocalAdministrativeOrgans]
  | "领导和管理经济工作和城乡建设" => some [.leadAndManageEconomy,.leadAndManageUrbanRuralConstruction]
  | "领导和管理教育、科学、文化、卫生、体育和计划生育工作" =>
    some [.leadManageEducation,.leadManageScience,.leadManageCulture,.leadManageHealth,.leadManageSports,.leadManageFamilyPlanning]
  | "领导和管理民政、公安、司法行政等工作" => some [.leadManageCivilAffairs,.leadManagePublicSecurity,.leadManageJudicialAdministration]
  | "领导和管理民政、公安、司法行政和监察等工作" =>
    some [.leadManageCivilAffairs,.leadManagePublicSecurity,.leadManageJudicialAdministration,.leadManageSupervision]
  | "管理对外事务，同外国缔结条约和协定" => some [.manageForeignAffairs,.concludeTreatiesWithForeignStates,.concludeAgreementsWithForeignStates]
  | "同外国缔结条约和协定，管理对外事务" => some [.concludeTreatiesWithForeignStates,.concludeAgreementsWithForeignStates,.manageForeignAffairs]
  | "领导和管理国防建设事业" => some [.leadManageDefenseConstruction]
  | "领导和管理民族事务，保障少数民族的平等权利和民族自治地方的自治权利" =>
    some [.leadManageEthnicAffairs,.safeguardMinorityEquality,.safeguardRegionalAutonomy]
  | "保护华侨的正当的权利和利益，保护归侨和侨眷的合法的权利和利益" =>
    some [.protectOverseasChineseLegitimateInterests,.protectReturneeLawfulInterests,.protectRelativesLawfulInterests]
  | "保护华侨的正当的权利和利益，保护归侨的合法的权利和利益" =>
    some [.protectOverseasChineseLegitimateInterests,.protectReturneeLawfulInterests]
  | _ => none

/-- 将经核对的表述解码为动作，项号只用于查询模型。未知表述保留待定。 -/
private inductive ObservedAction where
  | council (action : Function)
  | enactLaw | ratifyForeignInstrument | commandArmedForces
  deriving DecidableEq

private def observed : String → Option (List ObservedAction)
  | "最终制定法律" => some [.enactLaw]
  | "管理对外事务，批准同外国缔结的条约和重要协定" => some [.council .manageForeignAffairs,.ratifyForeignInstrument]
  | "领导全国武装力量" => some [.commandArmedForces]
  | s => (readActions s).map (List.map .council)

/-! ## Norm–Semantics 对照接口
输入为指定版本锚定记录及待比较记录。 -/

def compareExtracted (edition : Edition) (i : Nat) (base r : Norm) : Option Bool := do
  guard (r == {base with who := r.who, what := r.what} && r.kind == .power)
  guard (["国务院","中华人民共和国主席","全国人民代表大会"].contains r.who)
  if r.who != "国务院" then return false
  let actions ← observed r.what
  let queries : List Function := [.prescribeMeasures,.makeAdministrativeRegulations,.issueDecisions,.issueOrders,
    .submitBill npcOrgId,.submitBill npcscOrgId,.assignMinistryAndCommissionDuties,.leadMinistriesAndCommissions,
    .leadNationalAdministrationOutsideDepartments,.leadLocalAdministrativeOrgans,.divideCentralAndProvincialAdministrativePowers,
    .prepareDevelopmentPlan,.implementDevelopmentPlan,.prepareBudget,.executeBudget,.leadAndManageEconomy,
    .leadAndManageUrbanRuralConstruction,.leadAndManageEcologicalCivilization,
    .leadManageEducation,.leadManageScience,.leadManageCulture,.leadManageHealth,.leadManageSports,.leadManageFamilyPlanning,
    .leadManageCivilAffairs,.leadManagePublicSecurity,.leadManageJudicialAdministration,.leadManageSupervision,
    .manageForeignAffairs,.concludeTreatiesWithForeignStates,.concludeAgreementsWithForeignStates,.leadManageDefenseConstruction,
    .leadManageEthnicAffairs,.safeguardMinorityEquality,.safeguardRegionalAutonomy,.protectOverseasChineseLegitimateInterests,
    .protectReturneeLawfulInterests,.protectRelativesLawfulInterests]
  let expected := queries.filter fun a => item edition stateCouncilOrgId a == some (i+1)
  return decide (actions.Perm (expected.map ObservedAction.council))

/-! ## 模型回归 -/
example : item .amended2004 stateCouncilOrgId .leadManageSupervision = some 8 := by decide
example : item .amended2018 stateCouncilOrgId .leadManageSupervision = none := by decide

/-! ## 真实抽取回归（参数化） -/
open NormSemanticsPilot (lookup)

def councilFunctionRegressions (constitution legislation2023 : CnLawNormVerify.Snapshot)
    (text1982 text2004 text2018 amendment2018 : String) : List Bool :=
  let art := lookup ⟨constitution.law,constitution.edition,⟨89,0⟩,"1"⟩ constitution
  let lines89 (text : String) :=
    (((text.splitOn "\n").dropWhile (!·.startsWith "第八十九条")).drop 1).take 12
  let current := lines89 text2018
  let history (text : String) :=
    (lines89 text).take 6 == current.take 5 ++ ["（六）领导和管理经济工作和城乡建设；"]
  let oldMiddle (text : String) :=
    (lines89 text).drop 6 == (current.drop 6).set 1 "（八）领导和管理民政、公安、司法行政和监察等工作；"
  let selected (i : Nat) : Option Norm := do
    let q ← current[i]?
    let [r] ← art.decode (fun rs => some (rs.filter (·.quote == q))) | none
    return r
  let comparison (i : Nat) (edit : Norm → Norm) : Option Bool := do
    let base ← selected i
    compareExtracted .amended2018 i base (edit base)
  let corroborates (edition : String) : Option Bool := do
    let [r] ← (lookup ⟨legislation2023.law,edition,⟨72,0⟩,"1"⟩ legislation2023).decode some | none
    return r.kind == .power && r.who == "国务院" && r.what == "根据宪法和法律，制定行政法规" &&
      r.quote == "国务院根据宪法和法律，制定行政法规。" && comparison 0 id == some true
  [history text1982,
   history text2004,
   current[5]? == some "（六）领导和管理经济工作和城乡建设、生态文明建设；",
   amendment2018.contains "中第六项“（六）领导和管理经济工作和城乡建设”修改为“（六）领导和管理经济工作和城乡建设、生态文明建设”",
   oldMiddle text1982,
   oldMiddle text2004,
   amendment2018.contains "第八项“（八）领导和管理民政、公安、司法行政和监察等工作”修改为“（八）领导和管理民政、公安、司法行政等工作”",
   (List.range 12).all (fun i => comparison i id == some true),
   comparison 1 (fun r => {r with what := "向全国人民代表大会常务委员会或者全国人民代表大会提出议案"}) == some true,
   comparison 1 (fun r => {r with what := "最终制定法律"}) == some false,
   comparison 1 (fun r => {r with who := "中华人民共和国主席"}) == some false,
   comparison 0 (fun r => {r with who := "全国人民代表大会"}) == some false,
   comparison 3 (fun r => {r with what := "统一领导全国地方各级国家行政机关的工作"}) == some false,
   comparison 5 (fun r => {r with what := "领导和管理经济工作和城乡建设"}) == some false,
   comparison 0 (fun r => {r with cond := ["未经核验的依据"]}) == none,
   comparison 1 (fun r => {r with who := ""}) == none,
   item .amended2004 stateCouncilOrgId .leadAndManageEcologicalCivilization == none,
   item .amended2018 npcOrgId .makeAdministrativeRegulations == none,
   item .amended2018 stateCouncilOrgId (.submitBill stateCouncilOrgId) == none,
   firstItemBasis stateCouncilOrgId .makeAdministrativeRegulations .undetermined == .undetermined,
   comparison 7 (fun r => {r with what := r.what.replace "司法行政等" "司法行政和监察等"}) == some false,
   comparison 8 (fun r => {r with what := "同外国缔结条约和协定，管理对外事务"}) == some true,
   comparison 8 (fun r => {r with what := "管理对外事务，批准同外国缔结的条约和重要协定"}) == some false,
   comparison 9 (fun r => {r with what := "领导全国武装力量"}) == some false,
   comparison 11 (fun r => {r with what := r.what.replace "归侨和侨眷" "归侨"}) == some false,
   comparison 7 (fun r => {r with what := "领导和管理其他工作"}) == none,
   eighthItemScope .amended2004 .leadManageSupervision (fun _ _ => .undetermined) == .established,
   eighthItemScope .amended2018 .leadManageSupervision (fun _ _ => .undetermined) == .undetermined,
   eighthItemScope .amended2018 .leadManageEducation (fun _ _ => .undetermined) == .undetermined,
   lookup ⟨constitution.law,"2004-03-14",⟨89,0⟩,"1"⟩ constitution == .unavailableEdition,
   corroborates "2023-03-13" == some true,
   corroborates "2023-03-15" == none,
   corroborates "2004-03-14" == none]

end CnLaw.Semantics.Constitution.CouncilFunctions
