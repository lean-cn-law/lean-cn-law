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

end CnLaw.Semantics.Constitution.StateCouncil
