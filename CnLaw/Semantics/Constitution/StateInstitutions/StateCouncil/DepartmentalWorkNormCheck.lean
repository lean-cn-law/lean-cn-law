-- @norm-verify-advisory
import CnLaw.Semantics.Constitution.NormSource2018
import CnLaw.Semantics.Constitutional.Legislation.NormSource2023
import CnLaw.Semantics.Constitution.StateInstitutions.StateCouncil.DepartmentalWork

/-! 第90至92条的版本引句、结构化条件及个案事实分开核验。 -/
namespace NormSemanticsPilot.DepartmentalWorkFixtures
open CnLaw CnLaw.Semantics.OrganizationAuthority CnLaw.Semantics.Constitution
open DepartmentalWork

private def row (a : Nat) (p : String) : Option Norm := do
  let [r] ← (lookup ⟨constitution.law,constitution.edition,⟨a,0⟩,p⟩ constitution).decode some | none
  return r

private def anchored (text sep : String) := Id.run do
  let mut expected := []
  for (a,p,h) in [(90,"1","第九十条"),(90,"2",""),(91,"1","第九十一条"),(91,"2",""),(92,"1","第九十二条")] do
    let some r := row a p | return false
    expected := expected ++ [(if h.isEmpty then "" else h ++ sep) ++ r.quote]
  return ((text.splitOn "\n").dropWhile (!·.startsWith "第九十条")).take 5 == expected
#guard anchored (include_str "../../../../../corpus/constitution-history/edition-1982.txt") "　"
#guard anchored (include_str "../../../../../corpus/constitution-history/edition-2004.txt") " "
#guard anchored (include_str "../../../../../corpus/constitution-history/edition-2018.txt") "　"

private def basis := "根据法律和国务院的行政法规、决定、命令"
private def within := "在本部门的权限内"
private def issuing (edit : Norm → Norm) : Option Bool := do
  let base ← row 90 "2"
  let r := edit base
  guard (r == {base with cond := r.cond} && r.kind == .power && r.who == "各部、各委员会" &&
    r.what == basis ++ "，" ++ within ++ "，发布命令、指示和规章")
  guard (decide (r.cond.Perm [basis,within]) || r.cond == [basis] || r.cond == [within])
  return [true,false].all fun b => [true,false].all fun w =>
    issue .ministry .rule (.ofBool b) (.ofBool w) == .ofBool ((!r.cond.contains basis || b) && (!r.cond.contains within || w))
#guard issuing id == some true
#guard issuing (fun r => {r with cond := r.cond.reverse}) == some true
#guard issuing (fun r => {r with cond := [basis]}) == some false
#guard issuing (fun r => {r with cond := []}) == none
#guard issue .commission .order .established .undetermined == .undetermined
#guard issue .council .rule .established .established == .negated
#guard departmentMeeting .ministry .minister .ministry .established == .established
#guard departmentMeeting .commission .minister .commission .established == .negated

private def auditing (edit : Norm → Norm) : Option Bool := do
  let base ← row 91 "2"
  let r := edit base
  guard (r == {base with what := r.what} && r.kind == .power && r.who == "审计机关" &&
    decide (r.cond.Perm ["在国务院总理领导下","依照法律规定"]))
  let independent ← match r.what with
    | "在国务院总理领导下，依照法律规定独立行使审计监督权，不受其他行政机关、社会团体和个人的干涉" => some true
    | "在国务院总理领导下，依照法律规定经总理逐案批准行使审计监督权，不受其他行政机关、社会团体和个人的干涉" => some false
    | _ => none
  return auditLeader == .premier && independentExercise naoOrgId .established == .ofBool independent
#guard auditing id == some true
#guard auditing (fun r => {r with what := r.what.replace "独立" "经总理逐案批准"}) == some false
#guard auditing (fun r => {r with what := ""}) == none
#guard independentExercise naoOrgId .undetermined == .undetermined
#guard auditedAccounts .localGovernment == .budgetary && auditedAccounts .stateFinancialInstitution == .financial

private def accounts (edit : Norm → Norm) : Option Bool := do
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
#guard accounts id == some true
#guard accounts (fun r => {r with what := r.what.replace "财政收支" "财务收支"}) == some false
#guard accounts (fun r => {r with what := ""}) == none

private def heads (edit : Norm → Norm) : Option Bool := do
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
#guard heads id == some true
#guard heads (fun r => {r with who := "国务院各部部长"}) == some false

private def recessText := "全国人民代表大会闭会期间"
private def reporting (edit : Norm → Norm) : Option Bool := do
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
#guard reporting id == some true
#guard reporting (fun r => {r with what := "在全国人民代表大会闭会期间，对全国人民代表大会负责并报告工作；对全国人民代表大会常务委员会负责并报告工作"}) == some false
#guard owes stateCouncilOrgId npcscOrgId .reportWork .undetermined == .undetermined

/-- 2023年立法法第91条列有更多制定规章的主体。仅就各部、委员会和两项限制交叉核对。 -/

private def companion (edition : String) : Option Bool := do
  let [r] ← (lookup ⟨legislation2023.law,edition,⟨91,0⟩,"1"⟩ legislation2023).decode some | none
  return r.kind == .power && r.what == "制定规章" && r.who.startsWith "国务院各部、委员会、" &&
    r.scope == "本部门权限范围内" && decide (r.cond.Perm [basis,"在本部门的权限范围内"]) && issuing id == some true
#guard companion "2023-03-13" == some true
#guard companion "2023-03-15" == none
#guard companion "2004-03-14" == none
end NormSemanticsPilot.DepartmentalWorkFixtures
