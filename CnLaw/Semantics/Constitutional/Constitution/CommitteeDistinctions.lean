import CnLaw.Semantics.Constitutional.Constitution.InstitutionalPowers

/-! Constitution Art. 67(14–17) in 2018, corresponding to 67(13–16) in 2004.
These powers concern decisions and systems; no individual award or appointment
is inferred. Classifications are supplied for the particular matter. -/
namespace CnLaw.Semantics.Constitution.CommitteeDistinctions
open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

inductive Action where
  | decideAppointment | decideRemoval | decideRatification | decideAbrogation
  | prescribeSystem | prescribeAward | decideAward
  deriving DecidableEq, Repr

inductive Subject where
  | representativeAbroad | treaty | agreement | militaryRanks | diplomaticRanks | otherSpecialRanks
  | nationalMedal | nationalHonor
  deriving DecidableEq, Repr

/-- Inputs are findings about the same proposed exercise. Only relevant
qualifiers are consulted. No rule here decides which agreements are important. -/
structure Evidence where
  plenipotentiary : FactStatus := .undetermined
  concludedWithForeignState : FactStatus := .undetermined
  importantAgreement : FactStatus := .undetermined
  specialRankSystem : FactStatus := .undetermined

def authority (actor : OrgId) (action : Action) (subject : Subject) (e : Evidence) : FactStatus :=
  if actor != npcscOrgId then .negated else
  match subject, action with
  | .representativeAbroad, .decideAppointment | .representativeAbroad, .decideRemoval => e.plenipotentiary
  | .treaty, .decideRatification | .treaty, .decideAbrogation => e.concludedWithForeignState
  | .agreement, .decideRatification | .agreement, .decideAbrogation =>
    e.concludedWithForeignState.and e.importantAgreement
  | .militaryRanks, .prescribeSystem | .diplomaticRanks, .prescribeSystem => .established
  | .otherSpecialRanks, .prescribeSystem => e.specialRankSystem
  | .nationalMedal, .prescribeAward | .nationalMedal, .decideAward
  | .nationalHonor, .prescribeAward | .nationalHonor, .decideAward => .established
  | _, _ => .negated

end CnLaw.Semantics.Constitution.CommitteeDistinctions
