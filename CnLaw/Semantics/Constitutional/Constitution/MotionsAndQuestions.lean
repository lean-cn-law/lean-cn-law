import CnLaw.Semantics.Constitutional.Constitution.InstitutionalPowers

/-! Arts. 72–73 of the 2004 and 2018 texts. Questions are formal
interpellations. Each query concerns the capacity in which a person acts. -/
namespace CnLaw.Semantics.Constitution.MotionsAndQuestions
open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

inductive Capacity where | deputy | committeeMember deriving DecidableEq, Repr

def Capacity.body : Capacity → OrgId
  | .deputy => npcOrgId
  | .committeeMember => npcscOrgId

/-- The caller assesses this proposal against the identified body's competence
and the applicable statutory procedure. -/
def mayPropose (capacity : Capacity) (body : OrgId) (withinCompetence procedure : FactStatus) :=
  FactStatus.all [.ofBool (capacity.body == body), withinCompetence, procedure]

inductive Respondent where
  | stateCouncil | councilMinistry | councilCommission | other
  deriving DecidableEq, Repr

def mayInterpellate (capacity : Capacity) (sitting : OrgId → FactStatus) (target : Respondent)
    (procedure : FactStatus) :=
  FactStatus.all [sitting capacity.body, .ofBool (target != .other), procedure]

/-- The queried organ must answer. Identity and the fact of being addressed
in the particular interpellation are supplied, not inferred from organ type. -/
def mustAnswer (queried respondent : OrgId) (addressed : FactStatus) :=
  (FactStatus.ofBool (queried == respondent)).and addressed

end CnLaw.Semantics.Constitution.MotionsAndQuestions
