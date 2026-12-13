import CnLawNormVerify.Adapter
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Personnel
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.StandingCommitteeTerm

/-! 宪法第85至88条（1982、2004及2018年正文）。组成按职务列举；具体任职以及副总理、国务委员的人数另查。 -/
namespace CnLaw.Semantics.Constitution.StateCouncil
open Personnel (Office)
open CnLaw CnLaw.Semantics.OrganizationAuthority

/-! ## 形式化模型 -/

/-- 第85条规定，中华人民共和国国务院即中央人民政府。 -/
def centralPeoplesGovernment := stateCouncilOrgId

inductive Body where | council | ministry | commission deriving DecidableEq, Repr

/-- 第86条列举组成后，分别规定国务院、各部、各委员会的负责制。 -/
def responsibleOffice : Body → Office
  | .council => .premier
  | .ministry => .minister
  | .commission => .commissionDirector

def councilOffices : List Office :=
  [.premier, .vicePremier, .stateCouncillor, .minister, .commissionDirector, .auditorGeneral, .secretaryGeneral]

def executiveMeetingOffices : List Office :=
  [.premier, .vicePremier, .stateCouncillor, .secretaryGeneral]

abbrev sameTerm := StandingCommitteeTerm.sameTerm

/-- 第87条第二款对三类职务规定连续任职上限，其他职务超出本条判断范围。 -/
def termLimitedOffices : List Office := [.premier, .vicePremier, .stateCouncillor]

def consecutiveTermsAllowed (office : Office) (count : Nat) : Option Bool :=
  if termLimitedOffices.contains office then some (decide (count ≤ 2))
  else none

inductive Meeting where | executive | plenary deriving DecidableEq, Repr

/-- 第88条第三款规定，总理召集和主持国务院常务会议和全体会议。 -/
def convenesAndPresides (_ : Meeting) : Office := .premier

def assistingOffices : List Office := [.vicePremier, .stateCouncillor]

def assistsPremier (office : Office) := assistingOffices.contains office

/-! ## 原文术语映射 -/

def officeFromText : String → Option Personnel.Office
  | "总理" => some .premier
  | "副总理" | "副总理若干人" => some .vicePremier
  | "国务委员" | "国务委员若干人" => some .stateCouncillor
  | "各部部长" => some .minister
  | "各委员会主任" => some .commissionDirector
  | "审计长" => some .auditorGeneral
  | "秘书长" => some .secretaryGeneral
  | _ => none

/-! ## Norm–Semantics 对照接口
输入为调用方定位的记录。人数和实际任职另查。 -/

def compareMembers (executive : Bool) (original r : Norm) : Option Bool := do
  guard (r == {original with what := r.what} && r.kind == .definition &&
    r.who == (if executive then "国务院常务会议" else "国务院") &&
    r.what.startsWith "由" && r.what.endsWith "组成")
  let names := (((r.what.drop 1).dropEnd 2).toString).splitOn "、"
  CnLawNormVerify.compareEnumeration names officeFromText (if executive then executiveMeetingOffices else councilOffices)


def compareResponsibility (base r : Norm) : Option Bool := do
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

def compareTerm (t base r : Norm) : Option Bool := do
  guard (r == {base with who := r.who})
  guard (t.who == "国务院" && t.what == "每届任期同全国人民代表大会每届任期相同" &&
    r.kind == .prohibition && r.what == "连续任职不得超过两届" && r.when == "连续任职" && r.amt == "两届")
  let offices ← (r.who.splitOn "、").mapM officeFromText
  return decide (offices.Perm termLimitedOffices) && sameTerm 5 5 && !sameTerm 5 4 && offices.all (fun o =>
    consecutiveTermsAllowed o 2 == some true && consecutiveTermsAllowed o 3 == some false) &&
    consecutiveTermsAllowed .minister 3 == none

def compareMeeting (leader base helpers meeting : Norm) : Option Bool := do
  guard (helpers == {base with who := helpers.who})
  let actors ← (helpers.who.splitOn "、").mapM officeFromText
  return leader.kind == .power && leader.who == "总理" && leader.what == "领导国务院的工作" &&
    helpers.kind == .duty && helpers.what == "协助总理工作" && decide (actors.Perm assistingOffices) && actors.all assistsPremier &&
    meeting.kind == .power && meeting.what == "召集和主持国务院常务会议和国务院全体会议" &&
    officeFromText meeting.who == some (convenesAndPresides .executive) &&
    officeFromText meeting.who == some (convenesAndPresides .plenary)
/-! ## 模型回归 -/
example : consecutiveTermsAllowed .premier 3 = some false := by decide
example : consecutiveTermsAllowed .minister 3 = none := by decide
example : assistsPremier .vicePremier = true := by decide

/-! ## 真实抽取回归（参数化） -/
open NormSemanticsPilot (lookup)

private def rows (constitution : CnLawNormVerify.Snapshot) (a : Nat) (p : String) :=
  lookup ⟨constitution.law, constitution.edition, ⟨a,0⟩, p⟩ constitution

private def one (constitution : CnLawNormVerify.Snapshot) (a : Nat) (p : String) : Option Norm := do
  let [r] ← (rows constitution a p).decode some | none
  return r

private def unchangedQuote (constitution : CnLawNormVerify.Snapshot) (text sep : String) := Id.run do
  let mut expected := []
  for (a,h,count) in [(85,"第八十五条",1),(86,"第八十六条",10),(87,"第八十七条",2),(88,"第八十八条",3)] do
    for i in List.range count do
      let some q := (rows constitution a (toString (i+1))).decode (fun rs => some (String.join (rs.map Norm.quote))) | return false
      expected := expected ++ [(if i == 0 then h ++ sep else "") ++ q]
  return ((text.splitOn "\n").dropWhile (!·.startsWith "第八十五条")).take expected.length == expected


/-- 真实版本数据注入；名单数量和身份比较由公开模型提供。 -/
private def members (constitution : CnLawNormVerify.Snapshot) (executive : Bool) (edit : Norm → Norm) : Option Bool := do
  let original ← if executive then one constitution 88 "2" else one constitution 86 "1"
  compareMembers executive original (edit original)

private def responsibility (constitution : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Bool := do
  let base ← one constitution 86 "9"
  compareResponsibility base (edit base)

private def termCheck (constitution : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Bool := do
  let t ← one constitution 87 "1"
  let base ← one constitution 87 "2"
  compareTerm t base (edit base)

private def meetingCheck (constitution : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Bool := do
  let [leader,base] ← (rows constitution 88 "1").decode some | none
  let meeting ← one constitution 88 "3"
  compareMeeting leader base (edit base) meeting

/-- 第86条援引法律；2024年组织法的全体会议规则须按版别核验。 -/

private def plenary (constitution : CnLawNormVerify.Snapshot) (organic : CnLawNormVerify.Snapshot) (edition : String) : Option Bool := do
  let r ← one constitution 86 "10"
  guard (r.who == "国务院" && r.what == "组织由法律规定")
  let [s] ← (lookup ⟨organic.law,edition,⟨7,0⟩,"1"⟩ organic).decode some | none
  return (s.quote.splitOn "。").contains "国务院全体会议由国务院全体成员组成" &&
    (s.what.splitOn "。").contains "国务院全体会议由国务院全体成员组成"
/-- 每项返回独立的布尔结果；统一核验入口传入真实快照与版本正文。 -/
def organizationNormRegressions (constitution organic : CnLawNormVerify.Snapshot)
    (text1982 text2004 text2018 : String) : List Bool :=
  [unchangedQuote constitution text1982 "　",
   unchangedQuote constitution text2004 " ",
   unchangedQuote constitution text2018 "　",
   lookup ⟨constitution.law,"2004-03-14",⟨86,0⟩,"9"⟩ constitution == .unavailableEdition,
   members constitution false id == some true && members constitution true id == some true,
   members constitution true (fun r => {r with what := "由秘书长、国务委员、副总理、总理组成"}) == some true,
   members constitution false (fun r => {r with what := r.what.replace "审计长、" ""}) == some false,
   members constitution true (fun r => {r with what := r.what.replace "秘书长" "审计长"}) == some false,
   members constitution true (fun r => {r with scope := "国务院全体会议"}) == none,
   responsibility constitution id == some true,
   responsibility constitution (fun r => {r with kind := .power}) == some false,
   responsibility constitution (fun r => {r with what := r.what.replace "部长、主任" "主任、部长"}) == some false,
   responsibility constitution (fun r => {r with what := ""}) == none,
   termCheck constitution id == some true,
   termCheck constitution (fun r => {r with who := "国务委员、总理、副总理"}) == some true,
   termCheck constitution (fun r => {r with who := "总理、副总理"}) == some false,
   termCheck constitution (fun r => {r with who := "总理、副总理、副总理"}) == some false,
   termCheck constitution (fun r => {r with who := "待核身份"}) == none,
   meetingCheck constitution id == some true,
   meetingCheck constitution (fun r => {r with who := "国务委员、副总理"}) == some true,
   meetingCheck constitution (fun r => {r with who := "国务委员"}) == some false,
   meetingCheck constitution (fun r => {r with who := "国务委员、国务委员"}) == some false,
   meetingCheck constitution (fun r => {r with who := "待核身份"}) == none,
   plenary constitution organic "2024-03-11" == some true,
   plenary constitution organic "2004-03-14" == none]

end CnLaw.Semantics.Constitution.StateCouncil
