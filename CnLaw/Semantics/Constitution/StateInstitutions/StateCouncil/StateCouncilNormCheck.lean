-- @norm-verify-advisory
import CnLaw.Semantics.Constitution.NormSource2018
import CnLaw.Semantics.Constitution.StateInstitutions.StateCouncil.OrganicLawNormSource2024
import CnLaw.Semantics.Constitution.StateInstitutions.StateCouncil.Organization

namespace NormSemanticsPilot.StateCouncilFixtures
open CnLaw CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.StateCouncil

private def rows (a : Nat) (p : String) :=
  lookup ⟨constitution.law, constitution.edition, ⟨a,0⟩, p⟩ constitution

private def one (a : Nat) (p : String) : Option Norm := do
  let [r] ← (rows a p).decode some | none
  return r

private def unchangedQuote (text sep : String) := Id.run do
  let mut expected := []
  for (a,h,count) in [(85,"第八十五条",1),(86,"第八十六条",10),(87,"第八十七条",2),(88,"第八十八条",3)] do
    for i in List.range count do
      let some q := (rows a (toString (i+1))).decode (fun rs => some (String.join (rs.map Norm.quote))) | return false
      expected := expected ++ [(if i == 0 then h ++ sep else "") ++ q]
  return ((text.splitOn "\n").dropWhile (!·.startsWith "第八十五条")).take expected.length == expected

#guard unchangedQuote (include_str "../../../../../corpus/constitution-history/edition-1982.txt") "　"
#guard unchangedQuote (include_str "../../../../../corpus/constitution-history/edition-2004.txt") " "
#guard unchangedQuote (include_str "../../../../../corpus/constitution-history/edition-2018.txt") "　"
#guard lookup ⟨constitution.law,"2004-03-14",⟨86,0⟩,"9"⟩ constitution == .unavailableEdition

/-- 真实版本数据注入；名单数量和身份比较由公开模型提供。 -/
private def members (executive : Bool) (edit : Norm → Norm) : Option Bool := do
  let original ← if executive then one 88 "2" else one 86 "1"
  compareMembers executive original (edit original)
#guard members false id == some true && members true id == some true
#guard members true (fun r => {r with what := "由秘书长、国务委员、副总理、总理组成"}) == some true
#guard members false (fun r => {r with what := r.what.replace "审计长、" ""}) == some false
#guard members true (fun r => {r with what := r.what.replace "秘书长" "审计长"}) == some false
#guard members true (fun r => {r with scope := "国务院全体会议"}) == none

private def responsibility (edit : Norm → Norm) : Option Bool := do
  let base ← one 86 "9"
  compareResponsibility base (edit base)
#guard responsibility id == some true
#guard responsibility (fun r => {r with kind := .power}) == some false
#guard responsibility (fun r => {r with what := r.what.replace "部长、主任" "主任、部长"}) == some false
#guard responsibility (fun r => {r with what := ""}) == none

private def termCheck (edit : Norm → Norm) : Option Bool := do
  let t ← one 87 "1"
  let base ← one 87 "2"
  compareTerm t base (edit base)
#guard termCheck id == some true
#guard termCheck (fun r => {r with who := "国务委员、总理、副总理"}) == some true
#guard termCheck (fun r => {r with who := "总理、副总理"}) == some false
#guard termCheck (fun r => {r with who := "总理、副总理、副总理"}) == some false
#guard termCheck (fun r => {r with who := "待核身份"}) == none

private def meetingCheck (edit : Norm → Norm) : Option Bool := do
  let [leader,base] ← (rows 88 "1").decode some | none
  let meeting ← one 88 "3"
  compareMeeting leader base (edit base) meeting
#guard meetingCheck id == some true
#guard meetingCheck (fun r => {r with who := "国务委员、副总理"}) == some true
#guard meetingCheck (fun r => {r with who := "国务委员"}) == some false
#guard meetingCheck (fun r => {r with who := "国务委员、国务委员"}) == some false
#guard meetingCheck (fun r => {r with who := "待核身份"}) == none

/-- Art. 86 refers to legislation. The separate 2024 statute supplies the
plenary membership rule only for its own edition. -/

private def plenary (edition : String) : Option Bool := do
  let r ← one 86 "10"
  guard (r.who == "国务院" && r.what == "组织由法律规定")
  let [s] ← (lookup ⟨organic.law,edition,⟨7,0⟩,"1"⟩ organic).decode some | none
  return (s.quote.splitOn "。").contains "国务院全体会议由国务院全体成员组成" &&
    (s.what.splitOn "。").contains "国务院全体会议由国务院全体成员组成"
#guard plenary "2024-03-11" == some true
#guard plenary "2004-03-14" == none
end NormSemanticsPilot.StateCouncilFixtures
