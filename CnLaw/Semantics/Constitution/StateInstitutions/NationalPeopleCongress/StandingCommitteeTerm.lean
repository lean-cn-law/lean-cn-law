import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Congress

/-! 2018年修正宪法第65、66条。 法源：https://www.cac.gov.cn/2018-03/22/c_1122572643.htm -/
namespace CnLaw.Semantics.Constitution.StandingCommitteeTerm

inductive Office where
  | chair | viceChair | secretaryGeneral | member
  deriving DecidableEq, Repr

/-- 第65条的少数民族代表名额须结合实际分配认定是否适当，条文未给出固定下限或公式。 -/
def minorityAllocationCompliance (assessment : CnLaw.Organization.FactStatus) :=
  assessment

/-- 第65条规定全国人大选举常委会组成人员并有权罢免。此处核对机关关系，投票结果另查。 -/
def electsOrMayRemoveMembers (elector target : CnLaw.Organization.OrgId) : Bool :=
  elector == CnLaw.Semantics.OrganizationAuthority.npcOrgId &&
    target == CnLaw.Semantics.OrganizationAuthority.npcscOrgId

/-- 第66条第一款以相应全国人大的届期为输入；届期可能依第60条延长。 -/
def sameTerm (committeeTerm congressTerm : Nat) : Bool := committeeTerm == congressTerm

/-- 上一届常委会行使职权至下届全国人大选出新的常委会为止；证据须对应该次选举。 -/
def outgoingContinues (nextCongressElectedNewCommittee : CnLaw.Organization.FactStatus) :=
  nextCongressElectedNewCommittee.not

/-- 第66条第二款的连续任职限制适用于委员长、副委员长。 -/
def withinConsecutiveLimit (office : Office) (terms : Nat) : Option Bool :=
  match office with
  | .chair | .viceChair => some (terms ≤ 2)
  | .secretaryGeneral | .member => none

end CnLaw.Semantics.Constitution.StandingCommitteeTerm
