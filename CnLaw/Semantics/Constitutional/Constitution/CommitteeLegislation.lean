import CnLaw.Semantics.Constitutional.Constitution.InstitutionalPowers
import CnLaw.Semantics.Constitutional.Legislation.Authority

/-! Constitution 67(2–3), retained in the 2004 and 2018 texts. Classification
of a law and compatibility with its basic principles require external evidence. -/
namespace CnLaw.Semantics.Constitution.CommitteeLegislation
open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority CnLaw.Semantics.Legislation

inductive Action where | enact | amend | supplement deriving DecidableEq, Repr

/-- Item 2: enact or amend laws outside the NPC-reserved category. -/
def otherLaw (actor : OrgId) (action : Action) (reservedToNpc : FactStatus) : FactStatus :=
  (FactStatus.ofBool (actor == npcscOrgId && action != .supplement)).and reservedToNpc.not

/-- Item 3: partial supplement or amendment of an NPC-enacted law during recess.
The opposition to basic principles is a finding, not inferred from proposal text. -/
def npcLawChange (actor : OrgId) (action : Action)
    (npcEnacted partialChange recess conflictsWithPrinciples : FactStatus) : FactStatus :=
  FactStatus.all [FactStatus.ofBool (actor == npcscOrgId && action != .enact),
    npcEnacted, partialChange, recess, conflictsWithPrinciples.not]

/-- The shared Legislation Law computation on its two known boolean inputs.
This bridge identifies a matching computation, without applying the 2023 law retroactively. -/
private theorem known_partial_bridge (r conflict : Bool) :
    npcLawChange npcscOrgId .amend .established .established (.ofBool r) (.ofBool conflict) =
      .ofBool (art10Authority .standingCommittee (.partialNpcAmendment r (!conflict))) := by
  cases r <;> cases conflict <;> rfl

end CnLaw.Semantics.Constitution.CommitteeLegislation
