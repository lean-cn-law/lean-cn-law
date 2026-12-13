-- @norm-verify-advisory
import CnLaw.Semantics.Constitution.NormSource2018
import CnLaw.Semantics.Constitution.StateInstitutions.StateCouncil.CouncilFunctions
import CnLaw.Semantics.Constitutional.Legislation.NormSource2023

namespace NormSemanticsPilot.CouncilFunctionFixtures
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.CouncilFunctions

private def art := lookup ⟨constitution.law,constitution.edition,⟨89,0⟩,"1"⟩ constitution
private def lines89 (text : String) :=
  (((text.splitOn "\n").dropWhile (!·.startsWith "第八十九条")).drop 1).take 12
private def current := lines89 (include_str "../../../../../corpus/constitution-history/edition-2018.txt")
private def history (text : String) :=
  (lines89 text).take 6 == current.take 5 ++ ["（六）领导和管理经济工作和城乡建设；"]
#guard history (include_str "../../../../../corpus/constitution-history/edition-1982.txt")
#guard history (include_str "../../../../../corpus/constitution-history/edition-2004.txt")
#guard current[5]? == some "（六）领导和管理经济工作和城乡建设、生态文明建设；"
#guard (include_str "../../../../../corpus/constitution-history/amendment-2018.txt").contains
  "中第六项“（六）领导和管理经济工作和城乡建设”修改为“（六）领导和管理经济工作和城乡建设、生态文明建设”"

private def oldMiddle (text : String) :=
  (lines89 text).drop 6 == (current.drop 6).set 1 "（八）领导和管理民政、公安、司法行政和监察等工作；"
#guard oldMiddle (include_str "../../../../../corpus/constitution-history/edition-1982.txt")
#guard oldMiddle (include_str "../../../../../corpus/constitution-history/edition-2004.txt")
#guard (include_str "../../../../../corpus/constitution-history/amendment-2018.txt").contains
  "第八项“（八）领导和管理民政、公安、司法行政和监察等工作”修改为“（八）领导和管理民政、公安、司法行政等工作”"

private def selected (i : Nat) : Option Norm := do
  let q ← current[i]?
  let [r] ← art.decode (fun rs => some (rs.filter (·.quote == q))) | none
  return r

private def comparison (i : Nat) (edit : Norm → Norm) : Option Bool := do
  let base ← selected i
  compareExtracted .amended2018 i base (edit base)

#guard (List.range 12).all (fun i => comparison i id == some true)
#guard comparison 1 (fun r => {r with what := "向全国人民代表大会常务委员会或者全国人民代表大会提出议案"}) == some true
#guard comparison 1 (fun r => {r with what := "最终制定法律"}) == some false
#guard comparison 1 (fun r => {r with who := "中华人民共和国主席"}) == some false
#guard comparison 0 (fun r => {r with who := "全国人民代表大会"}) == some false
#guard comparison 3 (fun r => {r with what := "统一领导全国地方各级国家行政机关的工作"}) == some false
#guard comparison 5 (fun r => {r with what := "领导和管理经济工作和城乡建设"}) == some false
#guard comparison 0 (fun r => {r with cond := ["未经核验的依据"]}) == none
#guard comparison 1 (fun r => {r with who := ""}) == none
#guard item .amended2004 stateCouncilOrgId .leadAndManageEcologicalCivilization == none
#guard item .amended2018 npcOrgId .makeAdministrativeRegulations == none
#guard item .amended2018 stateCouncilOrgId (.submitBill stateCouncilOrgId) == none
#guard firstItemBasis stateCouncilOrgId .makeAdministrativeRegulations .undetermined == .undetermined

#guard comparison 7 (fun r => {r with what := r.what.replace "司法行政等" "司法行政和监察等"}) == some false
#guard comparison 8 (fun r => {r with what := "同外国缔结条约和协定，管理对外事务"}) == some true
#guard comparison 8 (fun r => {r with what := "管理对外事务，批准同外国缔结的条约和重要协定"}) == some false
#guard comparison 9 (fun r => {r with what := "领导全国武装力量"}) == some false
#guard comparison 11 (fun r => {r with what := r.what.replace "归侨和侨眷" "归侨"}) == some false
#guard comparison 7 (fun r => {r with what := "领导和管理其他工作"}) == none
#guard eighthItemScope .amended2004 .leadManageSupervision (fun _ _ => .undetermined) == .established
#guard eighthItemScope .amended2018 .leadManageSupervision (fun _ _ => .undetermined) == .undetermined
#guard eighthItemScope .amended2018 .leadManageEducation (fun _ _ => .undetermined) == .undetermined
#guard lookup ⟨constitution.law,"2004-03-14",⟨89,0⟩,"1"⟩ constitution == .unavailableEdition

private def corroborates (edition : String) : Option Bool := do
  let [r] ← (lookup ⟨legislation2023.law,edition,⟨72,0⟩,"1"⟩ legislation2023).decode some | none
  return r.kind == .power && r.who == "国务院" && r.what == "根据宪法和法律，制定行政法规" &&
    r.quote == "国务院根据宪法和法律，制定行政法规。" && comparison 0 id == some true
#guard corroborates "2023-03-13" == some true
#guard corroborates "2023-03-15" == none
#guard corroborates "2004-03-14" == none
end NormSemanticsPilot.CouncilFunctionFixtures
