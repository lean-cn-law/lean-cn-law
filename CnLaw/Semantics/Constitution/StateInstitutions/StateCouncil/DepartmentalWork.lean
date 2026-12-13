import CnLawNormVerify.Comparison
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

/-! ## 真实抽取回归（参数化） -/
open CnLaw CnLaw.Semantics.OrganizationAuthority CnLaw.Semantics.Constitution
open DepartmentalWork
open NormSemanticsPilot (lookup)
-- 2023年立法法第91条列有更多制定规章的主体。仅就各部、委员会和两项限制交叉核对。

def departmentalWorkNormRegressions (constitution legislation2023 : CnLawNormVerify.Snapshot)
    (edition_1982 edition_2004 edition_2018 : String) : List Bool :=
  let row (a : Nat) (p : String) : Option Norm := do
    let [r] ← (lookup ⟨constitution.law,constitution.edition,⟨a,0⟩,p⟩ constitution).decode some | none
    return r
  let anchored (text sep : String) := Id.run do
    let mut expected := []
    for (a,p,h) in [(90,"1","第九十条"),(90,"2",""),(91,"1","第九十一条"),(91,"2",""),(92,"1","第九十二条")] do
      let some r := row a p | return false
      expected := expected ++ [(if h.isEmpty then "" else h ++ sep) ++ r.quote]
    return ((text.splitOn "\n").dropWhile (!·.startsWith "第九十条")).take 5 == expected
  let basis := "根据法律和国务院的行政法规、决定、命令"
  let within := "在本部门的权限内"
  let issuing (edit : Norm → Norm) : Option Bool := do
    let base ← row 90 "2"
    let r := edit base
    guard (r == {base with cond := r.cond} && r.kind == .power && r.who == "各部、各委员会" &&
      r.what == basis ++ "，" ++ within ++ "，发布命令、指示和规章")
    guard (decide (r.cond.Perm [basis,within]) || r.cond == [basis] || r.cond == [within])
    return [true,false].all fun b => [true,false].all fun w =>
      issue .ministry .rule (.ofBool b) (.ofBool w) == .ofBool ((!r.cond.contains basis || b) && (!r.cond.contains within || w))
  let auditing (edit : Norm → Norm) : Option Bool := do
    let base ← row 91 "2"
    let r := edit base
    guard (r == {base with what := r.what} && r.kind == .power && r.who == "审计机关" &&
      decide (r.cond.Perm ["在国务院总理领导下","依照法律规定"]))
    let independent ← match r.what with
      | "在国务院总理领导下，依照法律规定独立行使审计监督权，不受其他行政机关、社会团体和个人的干涉" => some true
      | "在国务院总理领导下，依照法律规定经总理逐案批准行使审计监督权，不受其他行政机关、社会团体和个人的干涉" => some false
      | _ => none
    return auditLeader == .premier && independentExercise naoOrgId .established == .ofBool independent
  let accounts (edit : Norm → Norm) : Option Bool := do
    let base ← row 91 "1"
    let r := edit base
    guard (r == {base with what := r.what} && r.kind == .power && r.who == "国务院审计机关")
    let [first, second, act] := r.what.splitOn "，" | none
    guard (act == "进行审计监督")
    let decode (clause subject : String) : Option Accounts :=
      if clause == subject ++ "的财政收支" then some .budgetary
      else if clause == subject ++ "的财务收支" then some .financial else none
    let publicAccounts ← decode first "对国务院各部门和地方各级政府"
    let institutionalAccounts ← decode second "对国家的财政金融机构和企业事业组织"
    return [AuditSubject.councilDepartment,.localGovernment].all (fun s => auditedAccounts s == publicAccounts) &&
      [AuditSubject.stateFinancialInstitution,.enterpriseOrInstitution].all (fun s => auditedAccounts s == institutionalAccounts)
  let heads (edit : Norm → Norm) : Option Bool := do
    let base ← row 90 "1"
    let r := edit base
    guard (r == {base with who := r.who} && r.kind == .duty &&
      r.what == "负责本部门的工作；召集和主持部务会议或者委员会会议、委务会议，讨论决定本部门工作的重大问题")
    let decode : String → Option Personnel.Office
      | "国务院各部部长" => some .minister
      | "各委员会主任" => some .commissionDirector
      | _ => none
    CnLawNormVerify.compareEnumeration (r.who.splitOn "、") decode
      ([StateCouncil.Body.ministry,.commission].map StateCouncil.responsibleOffice)
  let recessText := "全国人民代表大会闭会期间"
  let reporting (edit : Norm → Norm) : Option Bool := do
    let base ← row 92 "1"
    let r := edit base
    guard (r == {base with what := r.what} && r.kind == .duty && r.who == "国务院" && r.when == recessText)
    let qualifier := "在" ++ recessText ++ "，"
    let first := "对全国人民代表大会负责并报告工作"
    let second := "对全国人民代表大会常务委员会负责并报告工作"
    let appliesToFirst ← if r.what == first ++ "；" ++ qualifier ++ second then some false
      else if r.what == qualifier ++ first ++ "；" ++ second then some true else none
    return [Accountability.beResponsible,.reportWork].all fun duty => [true,false].all fun recess =>
      owes stateCouncilOrgId npcOrgId duty (.ofBool recess) == .ofBool (!appliesToFirst || recess) &&
      owes stateCouncilOrgId npcscOrgId duty (.ofBool recess) == .ofBool (appliesToFirst || recess)
  let companion (edition : String) : Option Bool := do
    let [r] ← (lookup ⟨legislation2023.law,edition,⟨91,0⟩,"1"⟩ legislation2023).decode some | none
    return r.kind == .power && r.what == "制定规章" && r.who.startsWith "国务院各部、委员会、" &&
      r.scope == "本部门权限范围内" && decide (r.cond.Perm [basis,"在本部门的权限范围内"]) && issuing id == some true
  [anchored edition_1982 "　",
   anchored edition_2004 " ",
   anchored edition_2018 "　",
   issuing id == some true,
   issuing (fun r => {r with cond := r.cond.reverse}) == some true,
   issuing (fun r => {r with cond := [basis]}) == some false,
   issuing (fun r => {r with cond := []}) == none,
   issue .commission .order .established .undetermined == .undetermined,
   issue .council .rule .established .established == .negated,
   departmentMeeting .ministry .minister .ministry .established == .established,
   departmentMeeting .commission .minister .commission .established == .negated,
   auditing id == some true,
   auditing (fun r => {r with what := r.what.replace "独立" "经总理逐案批准"}) == some false,
   auditing (fun r => {r with what := ""}) == none,
   independentExercise naoOrgId .undetermined == .undetermined,
   auditedAccounts .localGovernment == .budgetary && auditedAccounts .stateFinancialInstitution == .financial,
   accounts id == some true,
   accounts (fun r => {r with what := r.what.replace "财政收支" "财务收支"}) == some false,
   accounts (fun r => {r with what := ""}) == none,
   heads id == some true,
   heads (fun r => {r with who := "国务院各部部长"}) == some false,
   reporting id == some true,
   reporting (fun r => {r with what := "在全国人民代表大会闭会期间，对全国人民代表大会负责并报告工作；对全国人民代表大会常务委员会负责并报告工作"}) == some false,
   owes stateCouncilOrgId npcscOrgId .reportWork .undetermined == .undetermined,
   companion "2023-03-13" == some true,
   companion "2023-03-15" == none,
   companion "2004-03-14" == none]

end CnLaw.Semantics.Constitution.DepartmentalWork
