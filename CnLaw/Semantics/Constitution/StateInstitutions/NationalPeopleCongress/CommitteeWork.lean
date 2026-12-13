import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.StandingCommitteeTerm
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeLists

/-! 2004及2018年宪法第68至71条，各项证据分别对应特定议案、调查、报告或材料。 -/
namespace CnLaw.Semantics.Constitution.CommitteeWork

/-! ## 已核对法源 -/

@[legal_source] def chairMeetingBindingSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨68,0⟩,"2"⟩
  quotation := "委员长、副委员长、秘书长组成委员长会议，处理全国人民代表大会常务委员会的重要日常工作。"

@[legal_source] def source2018Art68p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨68,0⟩,"1"⟩
  quotation := "全国人民代表大会常务委员会委员长主持全国人民代表大会常务委员会的工作，召集全国人民代表大会常务委员会会议。副委员长、秘书长协助委员长工作。"

@[legal_source] def source2018Art69p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨69,0⟩,"1"⟩
  quotation := "全国人民代表大会常务委员会对全国人民代表大会负责并报告工作。"

@[legal_source] def source2018Art70p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨70,0⟩,"1"⟩
  quotation := "全国人民代表大会设立民族委员会、宪法和法律委员会、财政经济委员会、教育科学文化卫生委员会、外事委员会、华侨委员会和其他需要设立的专门委员会。在全国人民代表大会闭会期间，各专门委员会受全国人民代表大会常务委员会的领导。"

@[legal_source] def source2018Art70p2 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨70,0⟩,"2"⟩
  quotation := "各专门委员会在全国人民代表大会和全国人民代表大会常务委员会领导下，研究、审议和拟订有关议案。"

@[legal_source] def source2018Art71p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨71,0⟩,"1"⟩
  quotation := "全国人民代表大会和全国人民代表大会常务委员会认为必要的时候，可以组织关于特定问题的调查委员会，并且根据调查委员会的报告，作出相应的决议。"

@[legal_source] def source2018Art71p2 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨71,0⟩,"2"⟩
  quotation := "调查委员会进行调查的时候，一切有关的国家机关、社会团体和公民都有义务向它提供必要的材料。"

@[legal_source] def source2004Art70p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2004-03-14",⟨70,0⟩,"1"⟩
  quotation := "全国人民代表大会设立民族委员会、法律委员会、财政经济委员会、教育科学文化卫生委员会、外事委员会、华侨委员会和其他需要设立的专门委员会。在全国人民代表大会闭会期间，各专门委员会受全国人民代表大会常务委员会的领导。"

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority StandingCommitteeTerm

/-! ## 形式化模型 -/

@[legal_model] inductive OfficerTask where | preside | convene | assist deriving DecidableEq, Repr
@[legal_model] def officerTask (o : Office) : OfficerTask → Bool
  | .preside | .convene => o == .chair
  | .assist => o == .viceChair || o == .secretaryGeneral

@[legal_model] def chairMeetingOffices : List Office := [.chair,.viceChair,.secretaryGeneral]
@[legal_model] def chairMeetingWork (important daily : FactStatus) := important.and daily

/-- 第69条规定常委会向全国人大负责并报告工作，两项义务的相对机关相同。 -/
@[legal_model] inductive Accountability where | beResponsible | reportWork deriving DecidableEq, Repr
@[legal_model] def owes (actor recipient : OrgId) (_ : Accountability) :=
  actor == npcscOrgId && recipient == npcOrgId

@[legal_model] inductive Specialty where
  | ethnic | law | constitutionAndLaw | finance | educationScienceCultureHealth | foreignAffairs | overseasChinese | other
  deriving DecidableEq, Repr
@[legal_model] def establish (edition : CommitteeLists.Edition) (actor : OrgId) (s : Specialty)
    (needed : FactStatus) : FactStatus :=
  if actor != npcOrgId then .negated else
  match s with
  | .other => needed
  | .law => .ofBool (edition == .amended2004)
  | .constitutionAndLaw => .ofBool (edition == .amended2018)
  | _ => .established

@[legal_model] def recessLeadership (leader : OrgId) (recess : FactStatus) :=
  (FactStatus.ofBool (leader == npcscOrgId)).and recess

@[legal_model] inductive ProposalTask where | research | deliberate | draft deriving DecidableEq, Repr
/-- underLeadership 表示第70条所定全国人大及其常委会的领导关系，不能据此推定需要两份签署。 -/
@[legal_model] def committeeProposalTask (_ : ProposalTask) (related underLeadership : FactStatus) :=
  related.and underLeadership

@[legal_model] def mayOrganizeInquiry (actor : OrgId) (deemsNecessary specificQuestion : FactStatus) :=
  FactStatus.all [.ofBool (actor == npcOrgId || actor == npcscOrgId), deemsNecessary, specificQuestion]

@[legal_model] def inquiryResolution (actor : OrgId) (onThisCommissionReport corresponding : FactStatus) :=
  FactStatus.all [.ofBool (actor == npcOrgId || actor == npcscOrgId), onThisCommissionReport, corresponding]

@[legal_model] inductive Supplier where | stateOrgan | socialGroup | citizen | other deriving DecidableEq, Repr
@[legal_model] def owesMaterial (supplier : Supplier) (investigating related necessary forThisCommission : FactStatus) :=
  FactStatus.all [.ofBool (supplier != .other), investigating, related, necessary, forThisCommission]

/-! ## 原文及模型期望 -/

@[law_binding] def chairMeetingBinding : CnLaw.LegalModel.ScopeBinding (Office) :=
  .ofSource chairMeetingBindingSource (chairMeetingOffices)


/-! ## 法源与实质模型绑定 -/

@[law_binding] def committeeOfficersModelBinding :=
  CnLaw.LegalModel.ValueBinding.ofSource source2018Art68p1 (officerTask)

@[law_binding] def chairMeetingWorkModelBinding :=
  CnLaw.LegalModel.ValueBinding.ofSource chairMeetingBindingSource (chairMeetingWork)

@[law_binding] def committeeAccountabilityModelBinding :=
  CnLaw.LegalModel.ValueBinding.ofSource source2018Art69p1 (owes)

@[law_binding] def specialCommitteeEstablishmentModelBinding :=
  CnLaw.LegalModel.ValueBinding.ofSource source2018Art70p1 ((establish, recessLeadership))

@[law_binding] def committeeProposalModelBinding :=
  CnLaw.LegalModel.ValueBinding.ofSource source2018Art70p2 (committeeProposalTask)

@[law_binding] def inquiryModelBinding :=
  CnLaw.LegalModel.ValueBinding.ofSource source2018Art71p1 ((mayOrganizeInquiry, inquiryResolution))

@[law_binding] def inquiryMaterialsModelBinding :=
  CnLaw.LegalModel.ValueBinding.ofSource source2018Art71p2 (owesMaterial)

@[law_binding] def historicSpecialCommitteeBinding :=
  CnLaw.LegalModel.ValueBinding.ofSource source2004Art70p1 (establish .amended2004)

end CnLaw.Semantics.Constitution.CommitteeWork
