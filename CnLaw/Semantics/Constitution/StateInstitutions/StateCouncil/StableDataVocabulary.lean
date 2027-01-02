import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.OfficeVocabulary
import CnLaw.Kernel.Metadata.Declarations

namespace CnLaw.Semantics.Constitution.StateCouncil
open CnLaw.Semantics.Constitution.Personnel (Office)

@[legal_model, legal_non_action] inductive Meeting where
  | executive | plenary
  deriving DecidableEq, Repr

/-- Retired typed vocabularies retain exact printed names and the actual
source-selected role, without becoming a second legal enumeration. -/
structure OfficeMember where
  spelling : String
  office : Office
  deriving DecidableEq, Repr

structure MeetingMember where
  spelling : String
  meeting : Meeting
  deriving DecidableEq, Repr

end CnLaw.Semantics.Constitution.StateCouncil
