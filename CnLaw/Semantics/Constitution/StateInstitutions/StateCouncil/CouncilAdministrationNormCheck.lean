-- @norm-verify-advisory
import CnLaw.Semantics.Constitution.NormSource2018
import CnLaw.Semantics.Constitution.StateInstitutions.StateCouncil.CouncilAdministration

/-! 宪法第89条第13至17项：按版本、条、款和项的原文选取2018年真实 Norm。 -/
namespace NormSemanticsPilot.CouncilAdministrationFixtures
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.CouncilAdministration

private def lines89 (text : String) :=
  (((text.splitOn "\n").dropWhile (!·.startsWith "第八十九条")).drop 13).take 5
private def current := lines89 (include_str "../../../../../corpus/constitution-history/edition-2018.txt")
private def old := "（十六）决定省、自治区、直辖市的范围内部分地区的戒严"
private def modern := "（十六）依照法律规定决定省、自治区、直辖市的范围内部分地区进入紧急状态"
#guard current[3]? == some (modern ++ "；")
#guard lines89 (include_str "../../../../../corpus/constitution-history/edition-2004.txt") == current
#guard lines89 (include_str "../../../../../corpus/constitution-history/edition-1982.txt") == current.set 3 (old ++ "；")
#guard (include_str "../../../../../corpus/constitution-history/amendment-2004.txt").contains
  ("第十六项\"" ++ old ++ "\"修改为\"" ++ modern ++ "\"")
#guard namedRegime .enacted1982 == .martialLaw && namedRegime .amended2004 == .emergency

private def row (i : Nat) (edit : Norm → Norm) : Option Norm := do
  let quote ← current[i]?
  let rs ← (lookup ⟨constitution.law,constitution.edition,⟨89,0⟩,"1"⟩ constitution).decode some
  let [base] := rs.filter (·.quote == quote) | none
  let r := edit base
  guard (r == {base with what := r.what, cond := r.cond} && r.kind == .power && r.who == "国务院")
  return r

private def oversight (localOrg : Bool) (edit : Norm → Norm) : Option Bool := do
  let r ← row (if localOrg then 1 else 0) edit
  guard r.cond.isEmpty
  let prefixText := if localOrg then "改变或者撤销地方各级国家行政机关的不适当的" else "改变或者撤销各部、各委员会发布的不适当的"
  guard (r.what.startsWith prefixText)
  let docs ← match (r.what.drop prefixText.length).toString with
    | "命令、指示和规章" => some [Instrument.order,.instruction,.rule]
    | "决定和命令" | "命令和决定" => some [.decision,.order]
    | _ => none
  let issuers := if localOrg then [Issuer.localAdministrativeOrgan] else [.ministry,.commission]
  return issuers.all fun issuer => [ReviewAction.alter,.revoke].all fun a =>
    [Instrument.order,.instruction,.rule,.decision].all fun doc =>
      review stateCouncilOrgId a issuer doc .established == .ofBool (docs.contains doc)
#guard oversight false id == some true && oversight true id == some true
#guard oversight true (fun r => {r with what := r.what.replace "决定和命令" "命令和决定"}) == some true
#guard oversight false (fun r => {r with what := r.what.replace "命令、指示和规章" "决定和命令"}) == some false
#guard review stateCouncilOrgId .revoke .commission .rule .undetermined == .undetermined

private def division (edit : Norm → Norm) : Option Bool := do
  let r ← row 2 edit
  guard r.cond.isEmpty
  let [upper,lower] := r.what.splitOn "，" | none
  guard (lower == "批准自治州、县、自治县、市的建置和区域划分")
  let establish ← if upper == "批准省、自治区、直辖市的区域划分" then some false else
    if upper == "批准省、自治区、直辖市的建置和区域划分" then some true else none
  return [Division.province,.autonomousRegion,.municipality].all (fun u =>
    approves stateCouncilOrgId .establishment u == establish && approves stateCouncilOrgId .territorialDivision u) &&
    [Division.autonomousPrefecture,.county,.autonomousCounty,.city].all (fun u =>
      approves stateCouncilOrgId .establishment u && approves stateCouncilOrgId .territorialDivision u)
#guard division id == some true
#guard division (fun r => {r with what := r.what.replace "直辖市的区域" "直辖市的建置和区域"}) == some false

private def emergencyArea (edit : Norm → Norm) : Option Bool := do
  let r ← row 3 edit
  guard (r.cond == ["依照法律规定"])
  let area ← match r.what with
    | "依照法律规定决定省、自治区、直辖市的范围内部分地区进入紧急状态" => some CommitteeDecisions.Area.subprovincial
    | "依照法律规定决定全国进入紧急状态" => some .nationwide
    | _ => none
  return emergency stateCouncilOrgId (some area) .established == .established &&
    CommitteeDecisions.authority npcscOrgId (.emergency area) .undetermined .undetermined .undetermined == .negated
#guard emergencyArea id == some true
#guard emergencyArea (fun r => {r with what := "依照法律规定决定全国进入紧急状态"}) == some false
#guard emergencyArea (fun r => {r with cond := []}) == none
#guard emergency stateCouncilOrgId (some .subprovincial) .undetermined == .undetermined
#guard emergency stateCouncilOrgId none .established == .undetermined
#guard emergency stateCouncilOrgId (some .individualProvince) .established == .negated
#guard CommitteeDecisions.authority npcscOrgId (.emergency .individualProvince) .undetermined .undetermined .undetermined == .established

private def personnelScope (edit : Norm → Norm) : Option Bool := do
  let r ← row 4 edit
  guard (r.cond.isEmpty || r.cond == ["依照法律规定"])
  let [staff,people] := r.what.splitOn "，" | none
  guard (staff == "审定行政机构的编制")
  let qualified ← match people with
    | "依照法律规定任免、培训、考核和奖惩行政人员" => some true
    | "无需法律依据即可任免、培训、考核和奖惩行政人员" => some false
    | _ => none
  guard (r.cond == (if qualified then ["依照法律规定"] else []))
  return approvesStaffing stateCouncilOrgId .established == .established &&
    [PersonnelAction.appoint,.remove,.train,.assess,.reward,.discipline].all fun a =>
      personnel stateCouncilOrgId a .established (fun _ => .undetermined) ==
        (if qualified then .undetermined else .established)
#guard personnelScope id == some true
#guard personnelScope (fun r => {r with what := r.what.replace "依照法律规定" ""}) == none
#guard personnelScope (fun r => {r with what := r.what.replace "依照法律规定" "无需法律依据即可", cond := []}) == some false
#guard personnelScope (fun r => {r with cond := []}) == none
#guard personnel stateCouncilOrgId .assess .established (fun a => if a == .train then .established else .undetermined) == .undetermined

end NormSemanticsPilot.CouncilAdministrationFixtures
