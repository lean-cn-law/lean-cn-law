import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.StateCouncil.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.StateCouncil.CouncilAdministration

/-!
# 国务院部门工作、审计与负责关系（第90—92条）

第90条部门主管、会议及发文依据；第91条审计对象、领导与依法独立；第92条相对机关及闭会条件。
现行2018年法源与配套立法法的重合范围分别声明，不推定具体授权或个案事实。
-/

namespace CnLaw.Semantics.Constitution.DepartmentalWork

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 第90条第1款：部门负责与会议 -/

@[legal_model] inductive DepartmentMeeting where | ministry | commission | commissionAffairs deriving DecidableEq

/-- 第90条第一款。部长或主任召集并主持所属部门的相应会议，讨论决定本部门工作的重大问题。 -/
@[legal_model] def departmentMeeting (body : StateCouncil.Body) (head : Personnel.Office) (meeting : DepartmentMeeting)
    (majorMatterOfDepartment : FactStatus) :=
  let matchesBody := match body, meeting with
    | .ministry, .ministry | .commission, .commission | .commission, .commissionAffairs => true
    | _, _ => false
  (FactStatus.ofBool (matchesBody && head == StateCouncil.responsibleOffice body)).and majorMatterOfDepartment

@[legal_source] def departmentalHeadsBindingSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨90,0⟩,"1"⟩
  quotation := "国务院各部部长、各委员会主任负责本部门的工作；召集和主持部务会议或者委员会会议、委务会议，讨论决定本部门工作的重大问题。"

@[legal_model] def departmentalHeadsBinding : CnLaw.LegalModel (List Personnel.Office) :=
  ⟨{ source := departmentalHeadsBindingSource, methods := [.literal]
     conclusion := "各部部长与各委员会主任负责本部门工作。"
     scopeNote := "仅两类主管职务，不推定个案负责者。" },
   [StateCouncil.Body.ministry,.commission].map StateCouncil.responsibleOffice⟩

@[legal_model] def departmentMeetingsModelBinding : CnLaw.LegalModel (StateCouncil.Body → Personnel.Office → DepartmentMeeting → FactStatus → FactStatus) :=
  ⟨{ source := departmentalHeadsBindingSource, methods := [.literal]
     conclusion := "部长或主任主持对应会议，讨论决定本部门工作重大问题。"
     scopeNote := "会议种类、负责人与本部门事项须分别对应。" },
   departmentMeeting⟩

/-! ## 第90条第2款：部门发文权限与依据 -/

/-- 第90条第二款。依据指适用于本次发文的法律或国务院行政法规、决定、命令；职权范围须另核。 -/
@[legal_model] def issue (body : StateCouncil.Body) (document : CouncilAdministration.Instrument)
    (applicableBasis withinDepartment : FactStatus) :=
  FactStatus.all [.ofBool (body != .council && document != .decision),applicableBasis,withinDepartment]

@[legal_source] def departmentIssuingSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨90,0⟩,"2"⟩
  quotation := "各部、各委员会根据法律和国务院的行政法规、决定、命令，在本部门的权限内，发布命令、指示和规章。"

@[legal_source] def departmentRuleCompanion : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_02_035","2023-03-13",⟨91,0⟩,"1"⟩
  quotation := "国务院各部、委员会、中国人民银行、审计署和具有行政管理职能的直属机构以及法律规定的机构，可以根据法律和国务院的行政法规、决定、命令，在本部门的权限范围内，制定规章。"

@[legal_model] def departmentIssuingBinding : CnLaw.LegalModel (StateCouncil.Body → CouncilAdministration.Instrument → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := departmentIssuingSource, methods := [.literal]
     conclusion := "各部委在本部门权限内依适用法律或国务院文件发布命令、指示与规章。"
     scopeNote := "配套立法法主体更广；只比较重合的部委规章权限。"
     supporting := [⟨departmentRuleCompanion,.relatedProvision,"2023年立法法第91条第1款的规章依据。"⟩] },
   issue⟩

/-! ## 第91条第1款：设立审计机关及审计对象 -/

@[legal_model] inductive AuditSubject where | councilDepartment | localGovernment | stateFinancialInstitution | enterpriseOrInstitution
  deriving DecidableEq

/-- 第91条第1款区分财政收支与财务收支，须针对实际审计对象分类。 -/
@[legal_model] inductive Accounts where | budgetary | financial deriving DecidableEq

/-- 第91条第一款按对象分别列举财政收支、财务收支。个案对象性质由调用者核定。 -/
@[legal_model] def auditedAccounts : AuditSubject → Accounts
  | .councilDepartment | .localGovernment => .budgetary
  | .stateFinancialInstitution | .enterpriseOrInstitution => .financial

/-- 国务院设立审计机关；总理领导与依法独立行使审计监督权同时成立。 -/
@[legal_model] def auditFounder := stateCouncilOrgId

@[legal_source] def source2018Art91p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨91,0⟩,"1"⟩
  quotation := "国务院设立审计机关，对国务院各部门和地方各级政府的财政收支，对国家的财政金融机构和企业事业组织的财务收支，进行审计监督。"

@[legal_model] def auditObjectsModelBinding : CnLaw.LegalModel (OrgId × (AuditSubject → Accounts)) :=
  ⟨{ source := source2018Art91p1, methods := [.literal]
     conclusion := "国务院设立审计机关，财政收支与财务收支对应不同审计对象。"
     scopeNote := "个案对象所属类别须核实，不以称谓自动认定。" },
   (auditFounder, auditedAccounts)⟩

/-! ## 第91条第2款：领导、依法独立与免受干涉 -/

@[legal_model] def auditLeader : Personnel.Office := .premier

/-- 第91条第2款在总理领导下依法独立行使审计监督权，具体依法依据须另核。 -/
@[legal_model] def independentExercise (actor : OrgId) (lawfulBasis : FactStatus) :=
  (FactStatus.ofBool (actor == naoOrgId)).and lawfulBasis

/-- 第91条第2款明确免受干涉的主体种类，与法定领导关系不同。 -/
@[legal_model] inductive Interferer where | otherAdministrativeOrgan | socialGroup | person deriving DecidableEq

/-- 本款的完整明列干涉主体清单，不推定实际已有干涉。 -/
@[legal_model] def protectedFrom : List Interferer := [.otherAdministrativeOrgan,.socialGroup,.person]

@[legal_source] def source2018Art91p2 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨91,0⟩,"2"⟩
  quotation := "审计机关在国务院总理领导下，依照法律规定独立行使审计监督权，不受其他行政机关、社会团体和个人的干涉。"

@[legal_model] def auditIndependenceModelBinding : CnLaw.LegalModel (Personnel.Office × (OrgId → FactStatus → FactStatus) × List Interferer) :=
  ⟨{ source := source2018Art91p2, methods := [.literal]
     conclusion := "总理领导与审计机关依法独立行使审计监督权并存，不受三类主体干涉。"
     scopeNote := "领导不是具体外部干涉权限；依法行使的依据须核实。" },
   (auditLeader, independentExercise, protectedFrom)⟩

/-! ## 第92条：负责及报告工作 -/

@[legal_model] inductive Accountability where | beResponsible | reportWork deriving DecidableEq

/-- 第92条首句对全国人大的义务未附闭会条件；后句向常委会负责并报告工作以闭会为条件。 -/
@[legal_model] def owes (actor recipient : OrgId) (_ : Accountability) (recess : FactStatus) : FactStatus :=
  if actor != stateCouncilOrgId then .negated
  else if recipient == npcOrgId then .established
  else if recipient == npcscOrgId then recess
  else .negated

@[legal_source] def source2018Art92p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨92,0⟩,"1"⟩
  quotation := "国务院对全国人民代表大会负责并报告工作；在全国人民代表大会闭会期间，对全国人民代表大会常务委员会负责并报告工作。"

@[legal_model] def councilReportingModelBinding : CnLaw.LegalModel (OrgId → OrgId → Accountability → FactStatus → FactStatus) :=
  ⟨{ source := source2018Art92p1, methods := [.literal]
     conclusion := "国务院向人大负责并报告工作；向常委会两项义务均以闭会期间为条件。"
     scopeNote := "闭会是后句条件，不扩至首句。" },
   owes⟩

end CnLaw.Semantics.Constitution.DepartmentalWork
