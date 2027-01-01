import CnLawNormVerify.Adapter
import CnLaw.Semantics.Constitutional.Organization.Authority
import CnLaw.Semantics.Constitution.StateInstitutions.StateCouncil.DepartmentalWork
import CnLaw.Semantics.Constitution.StateInstitutions.StateCouncil.CouncilFunctions
import CnLaw.Semantics.Constitution.StateInstitutions.StateCouncil.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Congress

/-! 宪法（2018年3月11日修正）第90至92条国务院各部委职权、国务院设立审计机关与审计监督对象及负责报告义务的独立核验回归。
第91条第1款同时核对结构化抽取的国务院设立审计机关条款与国务院审计机关对两类收支进行审计监督的对象划分。 -/
namespace CnLaw.Semantics.Constitution.DepartmentalWork

open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.DepartmentalWork
open NormSemanticsPilot (lookup)
-- 2023年立法法第91条列有更多制定规章的主体。仅就各部、委员会和两项限制交叉核对。

/-- 两法的重合范围，而非把立法法所有规章主体归入宪法明列的部门。 -/
def departmentIssuingBindingReview
    (binding : CnLaw.LegalModel (StateCouncil.Body → CouncilAdministration.Instrument → FactStatus → FactStatus → FactStatus))
    (constitution legislation2023 : CnLawNormVerify.Snapshot) : List Bool :=
  let basis := "根据法律和国务院的行政法规、决定、命令"
  let within := "在本部门的权限内"
  let issuing (edit : Norm → Norm) : Option Bool := do
    let [base] ← (lookup binding.provision constitution).decode some | none
    let r := edit base
    guard (r == { base with cond := r.cond } && r.quote == binding.quotation && r.kind == .power && r.who == "各部、各委员会" &&
      r.what == basis ++ "，" ++ within ++ "，发布命令、指示和规章")
    guard (decide (r.cond.Perm [basis, within]) || r.cond == [basis] || r.cond == [within])
    return [true, false].all fun b => [true, false].all fun w =>
      binding.expected .ministry .rule (.ofBool b) (.ofBool w) == .ofBool ((!r.cond.contains basis || b) && (!r.cond.contains within || w))
  let companion (snapshot : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Bool := do
    let [support] := binding.supporting | none
    let [base] ← (lookup support.provision snapshot).decode some | none
    let r := edit base
    guard (r.quote == support.quotation && r.kind == .power && r.exc.isEmpty && r.refs.isEmpty &&
      r.when.isEmpty && r.amt.isEmpty && r.scope == "本部门权限范围内")
    let rest := "中国人民银行、审计署和具有行政管理职能的直属机构以及法律规定的机构"
    let overlap ← if r.who == "国务院各部、委员会、" ++ rest || r.who == "国务院委员会、各部、" ++ rest then some true
      else if r.who == "国务院" then some false else none
    let rule ← if r.what == "制定规章" then some true else if r.what == "制定行政法规" then some false else none
    guard (decide (r.cond.Perm [basis, "在本部门的权限范围内"]))
    return overlap && rule && (issuing id == some true) &&
      [StateCouncil.Body.ministry, .commission].all fun body =>
        [true, false].all fun b => [true, false].all fun w =>
          binding.expected body .rule (.ofBool b) (.ofBool w) == .ofBool (b && w)
  [issuing id == some true,
   issuing (fun r => { r with cond := r.cond.reverse }) == some true,
   issuing (fun r => { r with cond := [basis] }) == some false,
   issuing (fun r => { r with cond := [] }) == none,
   binding.expected .commission .order .established .undetermined == .undetermined,
   binding.expected .council .rule .established .established == .negated,
   companion legislation2023 id == some true,
   companion { legislation2023 with edition := "2023-03-15" } id == none,
   companion { legislation2023 with edition := "2004-03-14" } id == none,
   companion legislation2023 (fun r => { r with who := r.who.replace "各部、委员会" "委员会、各部" }) == some true,
   companion legislation2023 (fun r => { r with who := "国务院" }) == some false,
   companion legislation2023 (fun r => { r with what := "制定行政法规" }) == some false,
   companion legislation2023 (fun r => { r with scope := "" }) == none,
   companion legislation2023 (fun r => { r with quote := "" }) == none,
   companion { legislation2023 with items := [] } id == none]

def departmentalWorkNormRegressions (constitution _legislation2023 : CnLawNormVerify.Snapshot)
    (edition_1982 edition_2004 edition_2018 : String) : List Bool :=
  let row (a : Nat) (p : String) : Option Norm := do
    let [r] ← (lookup ⟨.registered constitution.law, constitution.edition, ArticleId.ordinary a, p⟩ constitution).decode some | none
    return r
  let anchored (text sep : String) := Id.run do
    let mut expected := []
    for (a, p, h) in [(90, "1", "第九十条"), (90, "2", ""), (91, "1", "第九十一条"), (91, "2", ""), (92, "1", "第九十二条")] do
      let some r := row a p | return false
      expected := expected ++ [(if h.isEmpty then "" else h ++ sep) ++ r.quote]
    return ((text.splitOn "\n").dropWhile (!·.startsWith "第九十条")).take 5 == expected
  let auditing (edit : Norm → Norm) : Option Bool := do
    let base ← row 91 "2"
    let r := edit base
    guard (r == { base with what := r.what } && r.kind == .power && r.who == "审计机关" &&
      decide (r.cond.Perm ["在国务院总理领导下", "依照法律规定"]))
    let independent ← match r.what with
      | "在国务院总理领导下，依照法律规定独立行使审计监督权，不受其他行政机关、社会团体和个人的干涉" => some true
      | "在国务院总理领导下，依照法律规定经总理逐案批准行使审计监督权，不受其他行政机关、社会团体和个人的干涉" => some false
      | _ => none
    return auditLeader == .premier && independentExercise naoOrgId .established == .ofBool independent
  let accounts (edit : Norm → Norm) : Option Bool := do
    let base ← row 91 "1"
    let r := edit base
    guard (r == { base with who := r.who, what := r.what } && r.kind == .power)
    let [establisher, auditor] := r.who.splitOn "；" | none
    let [establish, first, second, act] := r.what.splitOn "，" | none
    guard (establisher == "国务院" && establish == "国务院设立审计机关" &&
      auditor == "国务院审计机关" && act == "进行审计监督")
    let decode (clause subject : String) : Option Accounts :=
      if clause == subject ++ "的财政收支" then some .budgetary
      else if clause == subject ++ "的财务收支" then some .financial else none
    let publicAccounts ← decode first "对国务院各部门和地方各级政府"
    let institutionalAccounts ← decode second "对国家的财政金融机构和企业事业组织"
    return [AuditSubject.councilDepartment, .localGovernment].all (fun s => auditedAccounts s == publicAccounts) &&
      [AuditSubject.stateFinancialInstitution, .enterpriseOrInstitution].all (fun s => auditedAccounts s == institutionalAccounts)
  let heads (edit : Norm → Norm) : Option Bool := do
    let base ← row 90 "1"
    let r := edit base
    guard (r == { base with who := r.who } && r.quote == departmentalHeadsBinding.quotation && r.kind == .duty &&
      r.what == "负责本部门的工作；召集和主持部务会议或者委员会会议、委务会议，讨论决定本部门工作的重大问题")
    let decode : String → Option Personnel.Office
      | "国务院各部部长" => some .minister
      | "各委员会主任" => some .commissionDirector
      | _ => none
    CnLawNormVerify.compareEnumeration (r.who.splitOn "、") decode
      departmentalHeadsBinding.expected
  let recessText := "全国人民代表大会闭会期间"
  let reporting (edit : Norm → Norm) : Option Bool := do
    let base ← row 92 "1"
    let r := edit base
    guard (r == { base with what := r.what } && r.kind == .duty && r.who == "国务院" && r.when == recessText)
    let qualifier := "在" ++ recessText ++ "，"
    let first := "对全国人民代表大会负责并报告工作"
    let second := "对全国人民代表大会常务委员会负责并报告工作"
    let appliesToFirst ← if r.what == first ++ "；" ++ qualifier ++ second then some false
      else if r.what == qualifier ++ first ++ "；" ++ second then some true else none
    return [Accountability.beResponsible, .reportWork].all fun duty => [true, false].all fun recess =>
      owes stateCouncilOrgId npcOrgId duty (.ofBool recess) == .ofBool (!appliesToFirst || recess) &&
      owes stateCouncilOrgId npcscOrgId duty (.ofBool recess) == .ofBool (appliesToFirst || recess)
  [anchored edition_1982 "　",
   anchored edition_2004 " ",
   anchored edition_2018 "　",
   departmentMeeting .ministry .minister .ministry .established == .established,
   departmentMeeting .commission .minister .commission .established == .negated,
   auditing id == some true,
   auditing (fun r => { r with what := r.what.replace "独立" "经总理逐案批准" }) == some false,
   auditing (fun r => { r with what := "" }) == none,
   independentExercise naoOrgId .undetermined == .undetermined,
   auditedAccounts .localGovernment == .budgetary && auditedAccounts .stateFinancialInstitution == .financial,
   accounts id == some true,
   accounts (fun r => { r with what := r.what.replace "财政收支" "财务收支" }) == some false,
   accounts (fun r => { r with what := "" }) == none,
   accounts (fun r => { r with who := "国务院审计机关", what := "对国务院各部门和地方各级政府的财政收支，对国家的财政金融机构和企业事业组织的财务收支，进行审计监督" }) == none,
   heads id == some true,
   heads (fun r => { r with who := "国务院各部部长" }) == some false,
   reporting id == some true,
   reporting (fun r => { r with what := "在全国人民代表大会闭会期间，对全国人民代表大会负责并报告工作；对全国人民代表大会常务委员会负责并报告工作" }) == some false,
   owes stateCouncilOrgId npcscOrgId .reportWork .undetermined == .undetermined]

end CnLaw.Semantics.Constitution.DepartmentalWork
