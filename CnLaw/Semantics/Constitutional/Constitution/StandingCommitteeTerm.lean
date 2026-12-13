import CnLaw.Semantics.Constitutional.Constitution.Congress

/-! Arts. 65–66, 2018 edition. https://www.cac.gov.cn/2018-03/22/c_1122572643.htm -/
namespace CnLaw.Semantics.Constitution.StandingCommitteeTerm

inductive Office where
  | chair | viceChair | secretaryGeneral | member
  deriving DecidableEq, Repr

/-- Art. 65, minority representation in the Standing Committee. The input
assesses the actual allocation against the statutory appropriateness criterion.
The provision supplies neither a fixed minimum nor a formula. -/
def minorityAllocationCompliance (assessment : CnLaw.Organization.FactStatus) :=
  assessment

/-- Art. 65: NPC elects the Standing Committee's members and has the power
to remove them. Identifies the two institutions, without certifying a vote. -/
def electsOrMayRemoveMembers (elector target : CnLaw.Organization.OrgId) : Bool :=
  elector == CnLaw.Semantics.OrganizationAuthority.npcOrgId &&
    target == CnLaw.Semantics.OrganizationAuthority.npcscOrgId

/-- Art. 66(1). The congress term is a supplied fact, potentially extended under Art. 60. -/
def sameTerm (committeeTerm congressTerm : Nat) : Bool := committeeTerm == congressTerm

/-- Applies to the outgoing committee. Its authority continues until election of
the new committee by the next Congress; evidence concerns that event. -/
def outgoingContinues (nextCongressElectedNewCommittee : CnLaw.Organization.FactStatus) :=
  nextCongressElectedNewCommittee.not

/-- Only the chair and vice chairs have the Art. 66(2) consecutive-term restriction. -/
def withinConsecutiveLimit (office : Office) (terms : Nat) : Option Bool :=
  match office with
  | .chair | .viceChair => some (terms ≤ 2)
  | .secretaryGeneral | .member => none

end CnLaw.Semantics.Constitution.StandingCommitteeTerm
