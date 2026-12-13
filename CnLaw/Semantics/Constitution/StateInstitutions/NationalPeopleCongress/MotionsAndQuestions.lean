import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers

/-! 2004及2018年宪法第72、73条。质询指法定质询案；判断须区分行为人提出议案或质询案时的身份。 -/
namespace CnLaw.Semantics.Constitution.MotionsAndQuestions

/-! ## 已核对法源 -/

@[legal_source] def proposalBindingSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨72,0⟩,"1"⟩
  quotation := "全国人民代表大会代表和全国人民代表大会常务委员会组成人员，有权依照法律规定的程序分别提出属于全国人民代表大会和全国人民代表大会常务委员会职权范围内的议案。"

@[legal_source] def source2018Art73p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨73,0⟩,"1"⟩
  quotation := "全国人民代表大会代表在全国人民代表大会开会期间，全国人民代表大会常务委员会组成人员在常务委员会开会期间，有权依照法律规定的程序提出对国务院或者国务院各部、各委员会的质询案。受质询的机关必须负责答复。"

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 形式化模型 -/

@[legal_model] inductive Capacity where | deputy | committeeMember deriving DecidableEq, Repr

def Capacity.body : Capacity → OrgId
  | .deputy => npcOrgId
  | .committeeMember => npcscOrgId

/-- 本议案是否属于相应机关职权范围、是否符合法定程序，由调用方核验。 -/
@[legal_model] def mayPropose (capacity : Capacity) (body : OrgId) (withinCompetence procedure : FactStatus) :=
  FactStatus.all [.ofBool (capacity.body == body), withinCompetence, procedure]

@[legal_model] inductive Respondent where
  | stateCouncil | councilMinistry | councilCommission | other
  deriving DecidableEq, Repr

@[legal_model] def mayInterpellate (capacity : Capacity) (sitting : OrgId → FactStatus) (target : Respondent)
    (procedure : FactStatus) :=
  FactStatus.all [sitting capacity.body, .ofBool (target != .other), procedure]

/-- 受质询机关负有答复义务。须查明该机关身份以及本质询案实际向其提出的事实。 -/
@[legal_model] def mustAnswer (queried respondent : OrgId) (addressed : FactStatus) :=
  (FactStatus.ofBool (queried == respondent)).and addressed

/-! ## 原文及模型期望 -/

@[law_binding] def proposalBinding : CnLaw.LegalModel.ValueBinding (Capacity → OrgId → FactStatus → FactStatus → FactStatus) :=
  .ofSource proposalBindingSource (mayPropose)


/-! ## 法源与实质模型绑定 -/

@[law_binding] def interpellationModelBinding :=
  CnLaw.LegalModel.ValueBinding.ofSource source2018Art73p1 ((mayInterpellate, mustAnswer))

end CnLaw.Semantics.Constitution.MotionsAndQuestions
