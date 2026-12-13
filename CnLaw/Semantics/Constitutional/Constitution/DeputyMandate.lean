import CnLaw.Semantics.Constitutional.Constitution.InstitutionalPowers

/-! Constitution, Arts. 75–78. These predicates concern the scope of each
express provision. Personal status, events and applicable statutory procedures
are external findings. -/
namespace CnLaw.Semantics.Constitution.DeputyMandate
open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

inductive Conduct where | speech | vote | other deriving DecidableEq, Repr
def meetingProtection (deputy atNpcMeeting : FactStatus) (act : Conduct) :=
  FactStatus.all [deputy, atNpcMeeting, .ofBool (act != .other)]

inductive Duty where
  | observeConstitutionAndLaw | preserveStateSecrets | assistImplementation
  | contactElectingUnit | contactPeople | hearViewsAndRequests | conveyViewsAndRequests | striveToServe
  deriving DecidableEq, Repr

/-- Art. 76's activity qualifier attaches to assistance with implementation. -/
def dutyApplies (d : Duty) (deputy inOwnProductionWorkOrSocialActivity : FactStatus) :=
  if d == .assistImplementation then deputy.and inOwnProductionWorkOrSocialActivity else deputy

def supervision (isDeputy electedByThisUnit : FactStatus) := isDeputy.and electedByThisUnit
def mayRecall (isDeputy electedByThisUnit applicableProcedureSatisfied : FactStatus) :=
  (supervision isDeputy electedByThisUnit).and applicableProcedureSatisfied

inductive StatutorySubject where | organization | workingProcedure | other deriving DecidableEq, Repr
/-- Art. 78 refers to legislation. Evidence must concern an applicable statutory
provision governing the particular institutional arrangement or procedure. -/
def statutoryBasis (organ : OrgId) (s : StatutorySubject) (applicableLaw : FactStatus) :=
  (FactStatus.ofBool ((organ == npcOrgId || organ == npcscOrgId) && s != .other)).and applicableLaw

end CnLaw.Semantics.Constitution.DeputyMandate
