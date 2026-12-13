-- @norm-verify-advisory
import CnLaw.Semantics.Constitution.NormSource2018
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.MotionsAndQuestions

namespace NormSemanticsPilot.MotionsAndQuestionsFixtures
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.MotionsAndQuestions

private def motion := "全国人民代表大会代表和全国人民代表大会常务委员会组成人员，有权依照法律规定的程序分别提出属于全国人民代表大会和全国人民代表大会常务委员会职权范围内的议案。"
private def question := "全国人民代表大会代表在全国人民代表大会开会期间，全国人民代表大会常务委员会组成人员在常务委员会开会期间，有权依照法律规定的程序提出对国务院或者国务院各部、各委员会的质询案。"
private def reply := "受质询的机关必须负责答复。"
private def anchored (text : String) (sep : String) :=
  let ls := text.splitOn "\n"
  ls.contains ("第七十二条" ++ sep ++ motion) && ls.contains ("第七十三条" ++ sep ++ question ++ reply)
#guard anchored (include_str "../../../../../corpus/constitution-history/edition-2004.txt") " "
#guard anchored (include_str "../../../../../corpus/constitution-history/edition-2018.txt") "　"

private def row (article : Nat) (q : String) (edit : Norm → Norm) : Option Norm := do
  let rs ← (lookup ⟨constitution.law,constitution.edition,⟨article,0⟩,"1"⟩ constitution).decode some
  let [n] := rs.filter (·.quote == q) | none
  let r := edit n
  guard (r.quote == q && r.exc.isEmpty && r.scope.isEmpty && r.when.isEmpty && r.amt.isEmpty && r.refs.isEmpty)
  return r

private def proposal (edit : Norm → Norm) : Option Bool := do
  let r ← row 72 motion edit
  guard (r.kind == .right && r.who == "全国人民代表大会代表和全国人民代表大会常务委员会组成人员" && r.cond.isEmpty)
  let respective ← match r.what with
    | "有权依照法律规定的程序分别提出属于全国人民代表大会和全国人民代表大会常务委员会职权范围内的议案" => some true
    | "有权依照法律规定的程序向任一机关提出属于全国人民代表大会和全国人民代表大会常务委员会职权范围内的议案" => some false
    | _ => none
  return [(Capacity.deputy,npcOrgId),(.committeeMember,npcscOrgId)].all fun (role, own) =>
    [npcOrgId,npcscOrgId].all fun body =>
      mayPropose role body .established .established == .ofBool (!respective || own == body)

private def interpellation (edit : Norm → Norm) : Option Bool := do
  let r ← row 73 question edit
  guard (r.kind == .right && r.who == "全国人民代表大会代表、全国人民代表大会常务委员会组成人员")
  let terms := ["在全国人民代表大会开会期间（代表）","在常务委员会开会期间（组成人员）"]
  guard (decide (terms.Perm r.cond))
  let allOrgans ← match r.what with
    | "依照法律规定的程序提出对国务院或者国务院各部、各委员会的质询案" => some false
    | "依照法律规定的程序提出对所有国家机关的质询案" => some true
    | _ => none
  return [false,true].all fun n => [false,true].all fun c =>
    [(Capacity.deputy,n),(.committeeMember,c)].all fun (role,inSession) =>
      [Respondent.stateCouncil,.councilMinistry,.councilCommission,.other].all fun target =>
        let sitting := fun body => FactStatus.ofBool (if body == npcOrgId then n else c)
        mayInterpellate role sitting target .established ==
          .ofBool (inSession && (allOrgans || target != .other))

private def answer (edit : Norm → Norm) : Option Bool := do
  let r ← row 73 reply edit
  guard (r.kind == .duty && r.what == "负责答复" && r.cond == ["收到质询案"])
  let anyone ← match r.who with
    | "受质询的机关" => some false
    | "任何机关" => some true
    | _ => none
  return [npcOrgId,stateCouncilOrgId].all fun body =>
    mustAnswer stateCouncilOrgId body .established == .ofBool (anyone || body == stateCouncilOrgId)

#guard proposal id == some true
#guard proposal (fun r => {r with what := r.what.replace "分别提出" "向任一机关提出"}) == some false
#guard proposal (fun r => {r with what := r.what.replace "依照法律规定的程序" ""}) == none
#guard interpellation id == some true
#guard interpellation (fun r => {r with cond := r.cond.reverse}) == some true
#guard interpellation (fun r => {r with cond := r.cond.take 1}) == none
#guard interpellation (fun r => {r with what := r.what.replace "国务院或者国务院各部、各委员会" "所有国家机关"}) == some false
#guard answer id == some true
#guard answer (fun r => {r with who := "任何机关"}) == some false
#guard mayPropose .deputy npcOrgId .undetermined .established == .undetermined
#guard mayInterpellate .deputy (fun _ => .established) .councilMinistry .undetermined == .undetermined
#guard mustAnswer stateCouncilOrgId stateCouncilOrgId .undetermined == .undetermined
#guard interpellation (fun r => {r with what := r.what.replace "依照法律规定的程序" ""}) == none
#guard answer (fun r => {r with cond := []}) == none
#guard mayPropose .committeeMember npcscOrgId .established .negated == .negated
#guard mayInterpellate .committeeMember
  (fun body => if body == npcOrgId then .established else .negated)
  .councilMinistry .established == .negated
end NormSemanticsPilot.MotionsAndQuestionsFixtures
