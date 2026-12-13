import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeLists
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Personnel
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.StandingCommitteeTerm

/-! 宪法第93、94条的机关定位、组成、任期及负责关系。1982、2004和2018年正文相同。 -/
namespace CnLaw.Semantics.Constitution.CentralMilitaryCommission

/-! ## 已核对法源 -/

@[legal_source] def compositionBindingSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨93,0⟩,"2"⟩
  quotation := "中央军事委员会由下列人员组成："

@[legal_source] def responsibilityBindingSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨94,0⟩,"1"⟩
  quotation := "中央军事委员会主席对全国人民代表大会和全国人民代表大会常务委员会负责。"

@[legal_source] def source2018Art93p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨93,0⟩,"1"⟩
  quotation := "中华人民共和国中央军事委员会领导全国武装力量。"

@[legal_source] def source2018Art93p6 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨93,0⟩,"6"⟩
  quotation := "中央军事委员会实行主席负责制。"

@[legal_source] def source2018Art93p7 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨93,0⟩,"7"⟩
  quotation := "中央军事委员会每届任期同全国人民代表大会每届任期相同。"

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 形式化模型 -/

@[legal_model] def leadershipHolder : CommitteeLists.OversightTarget := .militaryCommission

@[legal_model] inductive Seat where | chair | viceChair | member deriving DecidableEq
@[legal_model] inductive NumberSpecified where | one | several deriving DecidableEq

@[legal_model] def composition : List (Seat × NumberSpecified) :=
  [(.chair,.one),(.viceChair,.several),(.member,.several)]

@[legal_model] def responsibleOffice : Personnel.Office := .militaryChair
abbrev sameTerm := StandingCommitteeTerm.sameTerm

/-- 第94条明列两个负责对象；本条未规定报告工作的义务，其他法源另查。 -/
@[legal_model] def answerableTo (office : Personnel.Office) : List OrgId :=
  if office == responsibleOffice then [npcOrgId,npcscOrgId] else []
@[legal_model] inductive Duty where | responsibility | reporting deriving DecidableEq

/-- 限定为第94条明文的义务类型。其他法源中的义务另行核对。 -/
@[legal_model] def expressDuties (office : Personnel.Office) (recipient : OrgId) : List Duty :=
  if (answerableTo office).contains recipient then [.responsibility] else []

/-! ## 原文及模型期望 -/

@[law_binding] def compositionBinding : CnLaw.LegalModel.ScopeBinding (Seat × NumberSpecified) :=
  .ofSource compositionBindingSource (composition)

@[law_binding] def responsibilityBinding : CnLaw.LegalModel.ScopeBinding OrgId :=
  .ofSource responsibilityBindingSource (answerableTo responsibleOffice)

/-! ## 模型回归 -/
example : expressDuties .militaryChair npcOrgId = [.responsibility] := by decide
example : expressDuties .premier npcOrgId = [] := by decide


/-! ## 法源与实质模型绑定 -/

@[law_binding] def militaryLeadershipModelBinding :=
  CnLaw.LegalModel.ValueBinding.ofSource source2018Art93p1 (leadershipHolder)

@[law_binding] def militaryChairResponsibilityModelBinding :=
  CnLaw.LegalModel.ValueBinding.ofSource source2018Art93p6 (responsibleOffice)

@[law_binding] def militaryTermModelBinding :=
  CnLaw.LegalModel.ValueBinding.ofSource source2018Art93p7 (StandingCommitteeTerm.sameTerm)

@[law_binding] def militaryAccountabilityModelBinding :=
  CnLaw.LegalModel.ValueBinding.ofSource responsibilityBindingSource (expressDuties)

end CnLaw.Semantics.Constitution.CentralMilitaryCommission
