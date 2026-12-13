import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Personnel
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.StandingCommitteeTerm

/-! 宪法第85至88条（1982、2004及2018年正文）。组成按职务列举；具体任职以及副总理、国务委员的人数另查。 -/
namespace CnLaw.Semantics.Constitution.StateCouncil
open Personnel (Office)
open CnLaw.Semantics.OrganizationAuthority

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

end CnLaw.Semantics.Constitution.StateCouncil
