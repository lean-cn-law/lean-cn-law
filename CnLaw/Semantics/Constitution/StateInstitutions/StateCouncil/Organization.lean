import CnLaw.Kernel.LawSource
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

/-! ## 原文及模型期望 -/

def councilCompositionBinding : CnLaw.LawSource.ScopeBinding Office where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨86,0⟩,"1"⟩
  quotation := "国务院由下列人员组成："
  expected := councilOffices

def executiveCompositionBinding : CnLaw.LawSource.ScopeBinding Office where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨88,0⟩,"2"⟩
  quotation := "总理、副总理、国务委员、秘书长组成国务院常务会议。"
  expected := executiveMeetingOffices

def consecutiveLimitBinding : CnLaw.LawSource.ScopeBinding Office where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨87,0⟩,"2"⟩
  quotation := "总理、副总理、国务委员连续任职不得超过两届。"
  expected := termLimitedOffices

def assistanceBinding : CnLaw.LawSource.ScopeBinding Office where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨88,0⟩,"1"⟩
  quotation := "副总理、国务委员协助总理工作。"
  expected := assistingOffices

/-! ## 模型回归 -/
example : consecutiveTermsAllowed .premier 3 = some false := by decide
example : consecutiveTermsAllowed .minister 3 = none := by decide
example : assistsPremier .vicePremier = true := by decide

end CnLaw.Semantics.Constitution.StateCouncil
