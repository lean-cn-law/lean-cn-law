import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers

/-! 宪法第75至78条。各谓词核对明文规定的范围；个人身份、实际事件及适用的法定程序须有外部认定。 -/
namespace CnLaw.Semantics.Constitution.DeputyMandate

/-! ## 已核对法源 -/

@[legal_source] def speechVoteBindingSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨75,0⟩,"1"⟩
  quotation := "全国人民代表大会代表在全国人民代表大会各种会议上的发言和表决，不受法律追究。"

@[legal_source] def source2018Art76p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨76,0⟩,"1"⟩
  quotation := "全国人民代表大会代表必须模范地遵守宪法和法律，保守国家秘密，并且在自己参加的生产、工作和社会活动中，协助宪法和法律的实施。"

@[legal_source] def source2018Art76p2 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨76,0⟩,"2"⟩
  quotation := "全国人民代表大会代表应当同原选举单位和人民保持密切的联系，听取和反映人民的意见和要求，努力为人民服务。"

@[legal_source] def source2018Art77p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨77,0⟩,"1"⟩
  quotation := "全国人民代表大会代表受原选举单位的监督。原选举单位有权依照法律规定的程序罢免本单位选出的代表。"

@[legal_source] def source2018Art78p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨78,0⟩,"1"⟩
  quotation := "全国人民代表大会和全国人民代表大会常务委员会的组织和工作程序由法律规定。"

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 形式化模型 -/

@[legal_model] inductive Conduct where | speech | vote | other deriving DecidableEq, Repr
@[legal_model] def meetingProtection (deputy atNpcMeeting : FactStatus) (act : Conduct) :=
  FactStatus.all [deputy, atNpcMeeting, .ofBool (act != .other)]

@[legal_model] inductive Duty where
  | observeConstitutionAndLaw | preserveStateSecrets | assistImplementation
  | contactElectingUnit | contactPeople | hearViewsAndRequests | conveyViewsAndRequests | striveToServe
  deriving DecidableEq, Repr

/-- 第76条“在生产、工作和社会活动中”的限定对应协助宪法和法律实施。 -/
@[legal_model] def dutyApplies (d : Duty) (deputy inOwnProductionWorkOrSocialActivity : FactStatus) :=
  if d == .assistImplementation then deputy.and inOwnProductionWorkOrSocialActivity else deputy

@[legal_model] def supervision (isDeputy electedByThisUnit : FactStatus) := isDeputy.and electedByThisUnit
@[legal_model] def mayRecall (isDeputy electedByThisUnit applicableProcedureSatisfied : FactStatus) :=
  (supervision isDeputy electedByThisUnit).and applicableProcedureSatisfied

@[legal_model] inductive StatutorySubject where | organization | workingProcedure | other deriving DecidableEq, Repr
/-- 第78条指向法律规定，须核对适用于具体组织安排或工作程序的法律条款。 -/
@[legal_model] def statutoryBasis (organ : OrgId) (s : StatutorySubject) (applicableLaw : FactStatus) :=
  (FactStatus.ofBool ((organ == npcOrgId || organ == npcscOrgId) && s != .other)).and applicableLaw

/-! ## 原文及模型期望 -/

@[law_binding] def speechVoteBinding : CnLaw.LegalModel.ValueBinding (FactStatus → FactStatus → Conduct → FactStatus) :=
  .ofSource speechVoteBindingSource (meetingProtection)


/-! ## 法源与实质模型绑定 -/

@[law_binding] def deputyDutiesModelBinding :=
  CnLaw.LegalModel.ValueBinding.ofSources source2018Art76p1 [source2018Art76p2] (dutyApplies)

@[law_binding] def deputySupervisionModelBinding :=
  CnLaw.LegalModel.ValueBinding.ofSource source2018Art77p1 ((supervision, mayRecall))

@[law_binding] def statutoryOrganizationModelBinding :=
  CnLaw.LegalModel.ValueBinding.ofSource source2018Art78p1 (statutoryBasis)

end CnLaw.Semantics.Constitution.DeputyMandate
