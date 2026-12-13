import CnLaw.Semantics.Constitutional.Constitution.Congress

/-! Arts. 62(1–3) and 64, Constitution as amended on 2018-03-11.
https://www.cac.gov.cn/2018-03/22/c_1122572643.htm -/
namespace CnLaw.Semantics.Constitution.LegislativePowers
open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

inductive Function where
  | amendConstitution | superviseImplementation | enactBasicLaw | amendBasicLaw
  deriving DecidableEq, Repr

/-- Holder under this particular grant. Art. 67 separately grants supervision
to the Standing Committee. Classification of a bill as a basic law is external. -/
def holder (_ : Function) := orgIdOfBody .npc

/-- Art. 64: exceptional sessions and amendment proposals have the same arithmetic
but distinct events. The first input here means an actual Standing Committee proposal. -/
def amendmentProposal (committeeProposes : Bool) (deputies total : Nat) : Bool :=
  committeeProposes || (total > 0 && deputies ≤ total && 5 * deputies ≥ total)

inductive Motion where
  | constitutionalAmendment | lawOrOtherBill
  deriving DecidableEq, Repr

def adoptedByVote (motion : Motion) (actor : OrgId) (yes total : Nat) : Bool :=
  some actor == orgIdOfBody .npc && total > 0 && yes ≤ total &&
    match motion with
    | .constitutionalAmendment => 3 * yes ≥ 2 * total
    | .lawOrOtherBill => 2 * yes > total

end CnLaw.Semantics.Constitution.LegislativePowers
