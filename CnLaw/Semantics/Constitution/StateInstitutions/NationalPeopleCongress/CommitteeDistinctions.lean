import CnLaw.Kernel.LawSource
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers

/-! 2018年第67条第14至17项对应2004年第13至16项。此处建模作出决定、规定制度的职权，具体授勋或任命及事项分类另需证据。 -/
namespace CnLaw.Semantics.Constitution.CommitteeDistinctions
open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 形式化模型 -/

inductive Action where
  | decideAppointment | decideRemoval | decideRatification | decideAbrogation
  | prescribeSystem | prescribeAward | decideAward
  deriving DecidableEq, Repr

inductive Subject where
  | representativeAbroad | treaty | agreement | militaryRanks | diplomaticRanks | otherSpecialRanks
  | nationalMedal | nationalHonor
  deriving DecidableEq, Repr

/-- 各事实须指向同一拟议行为；仅核验该行为所需条件。协定是否重要由外部认定。 -/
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

/-! ## 原文及模型期望 -/

def representativeBinding : CnLaw.LawSource.ValueBinding (OrgId → Action → Subject → Evidence → FactStatus) where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（十四）决定驻外全权代表的任免；"
  expected := authority

end CnLaw.Semantics.Constitution.CommitteeDistinctions
