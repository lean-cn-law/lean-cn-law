import CnLawNormVerify.Adapter
import CnLaw.Semantics.Constitution.StateInstitutions.StateCouncil.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.StateCouncil.CouncilAdministration

/-! 宪法第90至92条。主管机关、发文依据、审计对象及负责与报告的相对机关分别判断。 -/
namespace CnLaw.Semantics.Constitution.DepartmentalWork
open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 形式化模型 -/

inductive DepartmentMeeting where | ministry | commission | commissionAffairs deriving DecidableEq

/-- 第90条第一款。部长或主任召集并主持所属部门的相应会议，讨论决定本部门工作的重大问题。 -/
def departmentMeeting (body : StateCouncil.Body) (head : Personnel.Office) (meeting : DepartmentMeeting)
    (majorMatterOfDepartment : FactStatus) :=
  let matchesBody := match body, meeting with
    | .ministry, .ministry | .commission, .commission | .commission, .commissionAffairs => true
    | _, _ => false
  (FactStatus.ofBool (matchesBody && head == StateCouncil.responsibleOffice body)).and majorMatterOfDepartment

/-- 第90条第二款。依据指适用于本次发文的法律或国务院行政法规、决定、命令；职权范围须另核。 -/
def issue (body : StateCouncil.Body) (document : CouncilAdministration.Instrument)
    (applicableBasis withinDepartment : FactStatus) :=
  FactStatus.all [.ofBool (body != .council && document != .decision),applicableBasis,withinDepartment]

inductive AuditSubject where | councilDepartment | localGovernment | stateFinancialInstitution | enterpriseOrInstitution
  deriving DecidableEq
inductive Accounts where | budgetary | financial deriving DecidableEq

/-- 第91条第一款按对象分别列举财政收支、财务收支。个案对象性质由调用者核定。 -/
def auditedAccounts : AuditSubject → Accounts
  | .councilDepartment | .localGovernment => .budgetary
  | .stateFinancialInstitution | .enterpriseOrInstitution => .financial

/-- 国务院设立审计机关；总理领导与依法独立行使审计监督权同时成立。 -/
def auditFounder := stateCouncilOrgId
def auditLeader : Personnel.Office := .premier
def independentExercise (actor : OrgId) (lawfulBasis : FactStatus) :=
  (FactStatus.ofBool (actor == naoOrgId)).and lawfulBasis

inductive Interferer where | otherAdministrativeOrgan | socialGroup | person deriving DecidableEq
def protectedFrom : List Interferer := [.otherAdministrativeOrgan,.socialGroup,.person]

inductive Accountability where | beResponsible | reportWork deriving DecidableEq

/-- 第92条首句对全国人大的义务未附闭会条件；后句向常委会负责并报告工作以闭会为条件。 -/
def owes (actor recipient : OrgId) (_ : Accountability) (recess : FactStatus) : FactStatus :=
  if actor != stateCouncilOrgId then .negated
  else if recipient == npcOrgId then .established
  else if recipient == npcscOrgId then recess
  else .negated

/-! ## 原文及模型期望 -/
def departmentalHeadsBinding : CnLawNormVerify.ScopeBinding Personnel.Office where
  provision := ⟨"cn_01_001","2018-03-11",⟨90,0⟩,"1"⟩
  quotation := "国务院各部部长、各委员会主任负责本部门的工作；召集和主持部务会议或者委员会会议、委务会议，讨论决定本部门工作的重大问题。"
  expected := [StateCouncil.Body.ministry,.commission].map StateCouncil.responsibleOffice

end CnLaw.Semantics.Constitution.DepartmentalWork
