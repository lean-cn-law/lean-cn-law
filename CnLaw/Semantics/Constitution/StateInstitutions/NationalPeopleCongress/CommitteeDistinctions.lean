import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers

/-! 2018年第67条第14至17项对应2004年第13至16项。此处建模作出决定、规定制度的职权，具体授勋或任命及事项分类另需证据。 -/
namespace CnLaw.Semantics.Constitution.CommitteeDistinctions

/-! ## 已核对法源 -/

@[legal_source] def representativeBindingSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（十四）决定驻外全权代表的任免；"

@[legal_source] def source2018Art67p1Item15 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（十五）决定同外国缔结的条约和重要协定的批准和废除；"

@[legal_source] def source2018Art67p1Item16 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（十六）规定军人和外交人员的衔级制度和其他专门衔级制度；"

@[legal_source] def source2018Art67p1Item17 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（十七）规定和决定授予国家的勋章和荣誉称号；"

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 形式化模型 -/

@[legal_model] inductive Action where
  | decideAppointment | decideRemoval | decideRatification | decideAbrogation
  | prescribeSystem | prescribeAward | decideAward
  deriving DecidableEq, Repr

@[legal_model] inductive Subject where
  | representativeAbroad | treaty | agreement | militaryRanks | diplomaticRanks | otherSpecialRanks
  | nationalMedal | nationalHonor
  deriving DecidableEq, Repr

/-- 各事实须指向同一拟议行为；仅核验该行为所需条件。协定是否重要由外部认定。 -/
@[legal_model] structure Evidence where
  plenipotentiary : FactStatus := .undetermined
  concludedWithForeignState : FactStatus := .undetermined
  importantAgreement : FactStatus := .undetermined
  specialRankSystem : FactStatus := .undetermined

@[legal_model] def authority (actor : OrgId) (action : Action) (subject : Subject) (e : Evidence) : FactStatus :=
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

@[law_binding] def representativeBinding : CnLaw.LegalModel.ValueBinding (OrgId → Action → Subject → Evidence → FactStatus) :=
  .ofSource representativeBindingSource (authority)


/-! ## 法源与实质模型绑定 -/

@[law_binding] def otherCommitteeDistinctionsModelBinding :=
  CnLaw.LegalModel.ValueBinding.ofSources source2018Art67p1Item15 [source2018Art67p1Item16, source2018Art67p1Item17] (authority)

end CnLaw.Semantics.Constitution.CommitteeDistinctions
