import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.StateCouncil.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.StateCouncil.CouncilAdministration

/-! 宪法第90至92条。主管机关、发文依据、审计对象及负责与报告的相对机关分别判断。 -/
namespace CnLaw.Semantics.Constitution.DepartmentalWork

/-! ## 已核对法源 -/

@[legal_source] def departmentalHeadsBindingSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨90,0⟩,"1"⟩
  quotation := "国务院各部部长、各委员会主任负责本部门的工作；召集和主持部务会议或者委员会会议、委务会议，讨论决定本部门工作的重大问题。"

@[legal_source] def source2018Art91p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨91,0⟩,"1"⟩
  quotation := "国务院设立审计机关，对国务院各部门和地方各级政府的财政收支，对国家的财政金融机构和企业事业组织的财务收支，进行审计监督。"

@[legal_source] def source2018Art91p2 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨91,0⟩,"2"⟩
  quotation := "审计机关在国务院总理领导下，依照法律规定独立行使审计监督权，不受其他行政机关、社会团体和个人的干涉。"

@[legal_source] def source2018Art92p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨92,0⟩,"1"⟩
  quotation := "国务院对全国人民代表大会负责并报告工作；在全国人民代表大会闭会期间，对全国人民代表大会常务委员会负责并报告工作。"

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 法源声明 -/

@[legal_source] def departmentIssuingSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨90,0⟩,"2"⟩
  quotation := "各部、各委员会根据法律和国务院的行政法规、决定、命令，在本部门的权限内，发布命令、指示和规章。"

@[legal_source] def departmentRuleCompanion : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_02_035","2023-03-13",⟨91,0⟩,"1"⟩
  quotation := "国务院各部、委员会、中国人民银行、审计署和具有行政管理职能的直属机构以及法律规定的机构，可以根据法律和国务院的行政法规、决定、命令，在本部门的权限范围内，制定规章。"

/-! ## 形式化模型 -/

@[legal_model] inductive DepartmentMeeting where | ministry | commission | commissionAffairs deriving DecidableEq

/-- 第90条第一款。部长或主任召集并主持所属部门的相应会议，讨论决定本部门工作的重大问题。 -/
@[legal_model] def departmentMeeting (body : StateCouncil.Body) (head : Personnel.Office) (meeting : DepartmentMeeting)
    (majorMatterOfDepartment : FactStatus) :=
  let matchesBody := match body, meeting with
    | .ministry, .ministry | .commission, .commission | .commission, .commissionAffairs => true
    | _, _ => false
  (FactStatus.ofBool (matchesBody && head == StateCouncil.responsibleOffice body)).and majorMatterOfDepartment

/-- 第90条第二款。依据指适用于本次发文的法律或国务院行政法规、决定、命令；职权范围须另核。 -/
@[legal_model] def issue (body : StateCouncil.Body) (document : CouncilAdministration.Instrument)
    (applicableBasis withinDepartment : FactStatus) :=
  FactStatus.all [.ofBool (body != .council && document != .decision),applicableBasis,withinDepartment]

@[legal_model] inductive AuditSubject where | councilDepartment | localGovernment | stateFinancialInstitution | enterpriseOrInstitution
  deriving DecidableEq
@[legal_model] inductive Accounts where | budgetary | financial deriving DecidableEq

/-- 第91条第一款按对象分别列举财政收支、财务收支。个案对象性质由调用者核定。 -/
@[legal_model] def auditedAccounts : AuditSubject → Accounts
  | .councilDepartment | .localGovernment => .budgetary
  | .stateFinancialInstitution | .enterpriseOrInstitution => .financial

/-- 国务院设立审计机关；总理领导与依法独立行使审计监督权同时成立。 -/
@[legal_model] def auditFounder := stateCouncilOrgId
@[legal_model] def auditLeader : Personnel.Office := .premier
@[legal_model] def independentExercise (actor : OrgId) (lawfulBasis : FactStatus) :=
  (FactStatus.ofBool (actor == naoOrgId)).and lawfulBasis

@[legal_model] inductive Interferer where | otherAdministrativeOrgan | socialGroup | person deriving DecidableEq
@[legal_model] def protectedFrom : List Interferer := [.otherAdministrativeOrgan,.socialGroup,.person]

@[legal_model] inductive Accountability where | beResponsible | reportWork deriving DecidableEq

/-- 第92条首句对全国人大的义务未附闭会条件；后句向常委会负责并报告工作以闭会为条件。 -/
@[legal_model] def owes (actor recipient : OrgId) (_ : Accountability) (recess : FactStatus) : FactStatus :=
  if actor != stateCouncilOrgId then .negated
  else if recipient == npcOrgId then .established
  else if recipient == npcscOrgId then recess
  else .negated

/-! ## 原文及模型期望 -/
@[law_binding] def departmentalHeadsBinding : CnLaw.LegalModel.ScopeBinding Personnel.Office :=
  .ofSource departmentalHeadsBindingSource ([StateCouncil.Body.ministry,.commission].map StateCouncil.responsibleOffice)

/-- 配套立法法的主体范围较广，此绑定仅针对两法重合的部门规章制定。 -/
@[law_binding] def departmentIssuingBinding : CnLaw.LegalModel.ValueBinding (StateCouncil.Body → CouncilAdministration.Instrument → FactStatus → FactStatus → FactStatus) :=
  .ofSources departmentIssuingSource [departmentRuleCompanion] issue


/-! ## 法源与实质模型绑定 -/

@[law_binding] def departmentMeetingsModelBinding :=
  CnLaw.LegalModel.ValueBinding.ofSource departmentalHeadsBindingSource (departmentMeeting)

@[law_binding] def auditObjectsModelBinding :=
  CnLaw.LegalModel.ValueBinding.ofSource source2018Art91p1 ((auditFounder, auditedAccounts))

@[law_binding] def auditIndependenceModelBinding :=
  CnLaw.LegalModel.ValueBinding.ofSource source2018Art91p2 ((auditLeader, independentExercise, protectedFrom))

@[law_binding] def councilReportingModelBinding :=
  CnLaw.LegalModel.ValueBinding.ofSource source2018Art92p1 (owes)

end CnLaw.Semantics.Constitution.DepartmentalWork
