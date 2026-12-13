import CnLawNormVerify.Comparison
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers

/-! 2004及2018年宪法第72、73条。质询指法定质询案；判断须区分行为人提出议案或质询案时的身份。 -/
namespace CnLaw.Semantics.Constitution.MotionsAndQuestions
open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 形式化模型 -/

inductive Capacity where | deputy | committeeMember deriving DecidableEq, Repr

def Capacity.body : Capacity → OrgId
  | .deputy => npcOrgId
  | .committeeMember => npcscOrgId

/-- 本议案是否属于相应机关职权范围、是否符合法定程序，由调用方核验。 -/
def mayPropose (capacity : Capacity) (body : OrgId) (withinCompetence procedure : FactStatus) :=
  FactStatus.all [.ofBool (capacity.body == body), withinCompetence, procedure]

inductive Respondent where
  | stateCouncil | councilMinistry | councilCommission | other
  deriving DecidableEq, Repr

def mayInterpellate (capacity : Capacity) (sitting : OrgId → FactStatus) (target : Respondent)
    (procedure : FactStatus) :=
  FactStatus.all [sitting capacity.body, .ofBool (target != .other), procedure]

/-- 受质询机关负有答复义务。须查明该机关身份以及本质询案实际向其提出的事实。 -/
def mustAnswer (queried respondent : OrgId) (addressed : FactStatus) :=
  (FactStatus.ofBool (queried == respondent)).and addressed


/-! ## 真实抽取回归（参数化） -/
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.MotionsAndQuestions
open NormSemanticsPilot (lookup)


def motionsAndQuestionsNormRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_2004 edition_2018 : String) : List Bool :=
  let motion := "全国人民代表大会代表和全国人民代表大会常务委员会组成人员，有权依照法律规定的程序分别提出属于全国人民代表大会和全国人民代表大会常务委员会职权范围内的议案。"
  let question := "全国人民代表大会代表在全国人民代表大会开会期间，全国人民代表大会常务委员会组成人员在常务委员会开会期间，有权依照法律规定的程序提出对国务院或者国务院各部、各委员会的质询案。"
  let reply := "受质询的机关必须负责答复。"
  let anchored (text : String) (sep : String) :=
    let ls := text.splitOn "\n"
    ls.contains ("第七十二条" ++ sep ++ motion) && ls.contains ("第七十三条" ++ sep ++ question ++ reply)
  let row (article : Nat) (q : String) (edit : Norm → Norm) : Option Norm := do
    let rs ← (lookup ⟨constitution.law,constitution.edition,⟨article,0⟩,"1"⟩ constitution).decode some
    let [n] := rs.filter (·.quote == q) | none
    let r := edit n
    guard (r.quote == q && r.exc.isEmpty && r.scope.isEmpty && r.when.isEmpty && r.amt.isEmpty && r.refs.isEmpty)
    return r
  let proposal (edit : Norm → Norm) : Option Bool := do
    let r ← row 72 motion edit
    guard (r.kind == .right && r.who == "全国人民代表大会代表和全国人民代表大会常务委员会组成人员" && r.cond.isEmpty)
    let respective ← match r.what with
      | "有权依照法律规定的程序分别提出属于全国人民代表大会和全国人民代表大会常务委员会职权范围内的议案" => some true
      | "有权依照法律规定的程序向任一机关提出属于全国人民代表大会和全国人民代表大会常务委员会职权范围内的议案" => some false
      | _ => none
    return [(Capacity.deputy,npcOrgId),(.committeeMember,npcscOrgId)].all fun (role, own) =>
      [npcOrgId,npcscOrgId].all fun body =>
        mayPropose role body .established .established == .ofBool (!respective || own == body)
  let interpellation (edit : Norm → Norm) : Option Bool := do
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
  let answer (edit : Norm → Norm) : Option Bool := do
    let r ← row 73 reply edit
    guard (r.kind == .duty && r.what == "负责答复" && r.cond == ["收到质询案"])
    let anyone ← match r.who with
      | "受质询的机关" => some false
      | "任何机关" => some true
      | _ => none
    return [npcOrgId,stateCouncilOrgId].all fun body =>
      mustAnswer stateCouncilOrgId body .established == .ofBool (anyone || body == stateCouncilOrgId)
  [anchored edition_2004 " ",
   anchored edition_2018 "　",
   proposal id == some true,
   proposal (fun r => {r with what := r.what.replace "分别提出" "向任一机关提出"}) == some false,
   proposal (fun r => {r with what := r.what.replace "依照法律规定的程序" ""}) == none,
   interpellation id == some true,
   interpellation (fun r => {r with cond := r.cond.reverse}) == some true,
   interpellation (fun r => {r with cond := r.cond.take 1}) == none,
   interpellation (fun r => {r with what := r.what.replace "国务院或者国务院各部、各委员会" "所有国家机关"}) == some false,
   answer id == some true,
   answer (fun r => {r with who := "任何机关"}) == some false,
   mayPropose .deputy npcOrgId .undetermined .established == .undetermined,
   mayInterpellate .deputy (fun _ => .established) .councilMinistry .undetermined == .undetermined,
   mustAnswer stateCouncilOrgId stateCouncilOrgId .undetermined == .undetermined,
   interpellation (fun r => {r with what := r.what.replace "依照法律规定的程序" ""}) == none,
   answer (fun r => {r with cond := []}) == none,
   mayPropose .committeeMember npcscOrgId .established .negated == .negated,
   mayInterpellate .committeeMember (fun body => if body == npcOrgId then .established else .negated) .councilMinistry .established == .negated]

end CnLaw.Semantics.Constitution.MotionsAndQuestions
