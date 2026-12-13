import CnLaw.Semantics.Constitutional.Constitution.Personnel
import CnLaw.Semantics.Constitutional.Constitution.StandingCommitteeTerm

/-! State Council, Constitution arts. 85–88 (1982, 2004 and 2018 texts).
Membership describes offices, leaving individual appointments and the number of
vice-premiers and state councillors to separate evidence. -/
namespace CnLaw.Semantics.Constitution.StateCouncil
open Personnel (Office)
open CnLaw.Semantics.OrganizationAuthority

/-- Article 85 identifies the Central People's Government with the State Council. -/
def centralPeoplesGovernment := stateCouncilOrgId

inductive Body where | council | ministry | commission deriving DecidableEq, Repr

/-- Art. 86(9). The office bearing responsibility in each body. -/
def responsibleOffice : Body → Office
  | .council => .premier
  | .ministry => .minister
  | .commission => .commissionDirector

def councilOffices : List Office :=
  [.premier, .vicePremier, .stateCouncillor, .minister, .commissionDirector, .auditorGeneral, .secretaryGeneral]

def executiveMeetingOffices : List Office :=
  [.premier, .vicePremier, .stateCouncillor, .secretaryGeneral]

abbrev sameTerm := StandingCommitteeTerm.sameTerm

/-- Art. 87(2) states a ceiling for three offices. Other offices are outside this test. -/
def consecutiveTermsAllowed (office : Office) (count : Nat) : Option Bool :=
  if [Office.premier, .vicePremier, .stateCouncillor].contains office then some (decide (count ≤ 2))
  else none

inductive Meeting where | executive | plenary deriving DecidableEq, Repr

/-- Art. 88(3) assigns both meetings to the premier for convening and presiding. -/
def convenesAndPresides (_ : Meeting) : Office := .premier

def assistsPremier (office : Office) := [Office.vicePremier, .stateCouncillor].contains office

end CnLaw.Semantics.Constitution.StateCouncil
