import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers

/-! 2004及2018年宪法第72、73条。质询指法定质询案；判断须区分行为人提出议案或质询案时的身份。 -/
namespace CnLaw.Semantics.Constitution.MotionsAndQuestions
open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

inductive Capacity where | deputy | committeeMember deriving DecidableEq, Repr

def Capacity.body : Capacity → OrgId
  | .deputy => npcOrgId
  | .committeeMember => npcscOrgId

/-- 本议案是否属于相应机关职权范围、是否符合法定程序，由调用方核验。 -/
def mayPropose (capacity : Capacity) (body : OrgId) (withinCompetence procedure : FactStatus) :=
  FactStatus.all [.ofBool (capacity.body == body), withinCompetence, procedure]

inductive Respondent where
  | stateCouncil | councilMinistry | councilCommission | other
  deriving DecidableEq, Repr

def mayInterpellate (capacity : Capacity) (sitting : OrgId → FactStatus) (target : Respondent)
    (procedure : FactStatus) :=
  FactStatus.all [sitting capacity.body, .ofBool (target != .other), procedure]

/-- 受质询机关负有答复义务。须查明该机关身份以及本质询案实际向其提出的事实。 -/
def mustAnswer (queried respondent : OrgId) (addressed : FactStatus) :=
  (FactStatus.ofBool (queried == respondent)).and addressed

end CnLaw.Semantics.Constitution.MotionsAndQuestions
