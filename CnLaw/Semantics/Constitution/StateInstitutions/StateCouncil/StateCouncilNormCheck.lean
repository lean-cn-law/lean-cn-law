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

private def office : String → Option Personnel.Office
  | "总理" => some .premier
  | "副总理" | "副总理若干人" => some .vicePremier
  | "国务委员" | "国务委员若干人" => some .stateCouncillor
  | "各部部长" => some .minister
  | "各委员会主任" => some .commissionDirector
  | "审计长" => some .auditorGeneral
  | "秘书长" => some .secretaryGeneral
  | _ => none

/-- Compare office identity and multiplicity only; headcounts are a separate aspect. -/
private def members (executive : Bool) (edit : Norm → Norm) : Option Bool := do
  let original ← if executive then one 88 "2" else one 86 "1"
  let r := edit original
  guard (r == {original with what := r.what} && r.kind == .definition &&
    r.who == (if executive then "国务院常务会议" else "国务院") &&
    r.what.startsWith "由" && r.what.endsWith "组成")
  let names := (((r.what.drop 1).dropEnd 2).toString).splitOn "、"
  CnLawNormVerify.compareEnumeration names office (if executive then executiveMeetingOffices else councilOffices)

#guard members false id == some true && members true id == some true
#guard members true (fun r => {r with what := "由秘书长、国务委员、副总理、总理组成"}) == some true
#guard members false (fun r => {r with what := r.what.replace "审计长、" ""}) == some false
#guard members true (fun r => {r with what := r.what.replace "秘书长" "审计长"}) == some false
#guard members true (fun r => {r with scope := "国务院全体会议"}) == none

private def responsibility (edit : Norm → Norm) : Option Bool := do
  let base ← one 86 "9"
  let r := edit base
  guard (r == {base with what := r.what, kind := r.kind} && r.who == "国务院")
  let (ministry, commission) ← match r.what with
    | "实行总理负责制；各部、各委员会实行部长、主任负责制" =>
      some (Personnel.Office.minister, Personnel.Office.commissionDirector)
    | "实行总理负责制；各部、各委员会实行主任、部长负责制" =>
      some (Personnel.Office.commissionDirector, Personnel.Office.minister)
    | _ => none
  match r.kind with
  | .other => return responsibleOffice .council == .premier && responsibleOffice .ministry == ministry &&
      responsibleOffice .commission == commission
  | .power => return false
  | _ => none
#guard responsibility id == some true
#guard responsibility (fun r => {r with kind := .power}) == some false
#guard responsibility (fun r => {r with what := r.what.replace "部长、主任" "主任、部长"}) == some false
#guard responsibility (fun r => {r with what := ""}) == none

private def termCheck (edit : Norm → Norm) : Option Bool := do
  let t ← one 87 "1"
  let base ← one 87 "2"
  let r := edit base
  guard (r == {base with who := r.who})
  guard (t.who == "国务院" && t.what == "每届任期同全国人民代表大会每届任期相同" &&
    r.kind == .prohibition && r.what == "连续任职不得超过两届" && r.when == "连续任职" && r.amt == "两届")
  let offices ← (r.who.splitOn "、").mapM office
  return decide (offices.Perm termLimitedOffices) && sameTerm 5 5 && !sameTerm 5 4 && offices.all (fun o =>
    consecutiveTermsAllowed o 2 == some true && consecutiveTermsAllowed o 3 == some false) &&
    consecutiveTermsAllowed .minister 3 == none
#guard termCheck id == some true
#guard termCheck (fun r => {r with who := "国务委员、总理、副总理"}) == some true
#guard termCheck (fun r => {r with who := "总理、副总理"}) == some false
#guard termCheck (fun r => {r with who := "总理、副总理、副总理"}) == some false
#guard termCheck (fun r => {r with who := "待核身份"}) == none

private def meetingCheck (edit : Norm → Norm) : Option Bool := do
  let [leader,base] ← (rows 88 "1").decode some | none
  let helpers := edit base
  guard (helpers == {base with who := helpers.who})
  let meeting ← one 88 "3"
  let actors ← (helpers.who.splitOn "、").mapM office
  return leader.kind == .power && leader.who == "总理" && leader.what == "领导国务院的工作" &&
    helpers.kind == .duty && helpers.what == "协助总理工作" && decide (actors.Perm assistingOffices) && actors.all assistsPremier &&
    meeting.kind == .power && meeting.what == "召集和主持国务院常务会议和国务院全体会议" &&
    office meeting.who == some (convenesAndPresides .executive) &&
    office meeting.who == some (convenesAndPresides .plenary)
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
