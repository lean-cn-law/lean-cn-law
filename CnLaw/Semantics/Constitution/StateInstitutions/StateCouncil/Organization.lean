import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Personnel
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.StandingCommitteeTerm

/-! 宪法第85至88条（1982、2004及2018年正文）。组成按职务列举；具体任职以及副总理、国务委员的人数另查。 -/
namespace CnLaw.Semantics.Constitution.StateCouncil

/-! ## 已核对法源 -/

@[legal_source] def councilCompositionBindingSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨86,0⟩,"1"⟩
  quotation := "国务院由下列人员组成："

@[legal_source] def executiveCompositionBindingSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨88,0⟩,"2"⟩
  quotation := "总理、副总理、国务委员、秘书长组成国务院常务会议。"

@[legal_source] def consecutiveLimitBindingSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨87,0⟩,"2"⟩
  quotation := "总理、副总理、国务委员连续任职不得超过两届。"

@[legal_source] def assistanceBindingSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨88,0⟩,"1"⟩
  quotation := "副总理、国务委员协助总理工作。"

@[legal_source] def source2018Art85p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨85,0⟩,"1"⟩
  quotation := "中华人民共和国国务院，即中央人民政府，是最高国家权力机关的执行机关，是最高国家行政机关。"

@[legal_source] def source2018Art86p9 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨86,0⟩,"9"⟩
  quotation := "国务院实行总理负责制。各部、各委员会实行部长、主任负责制。"

@[legal_source] def source2018Art87p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨87,0⟩,"1"⟩
  quotation := "国务院每届任期同全国人民代表大会每届任期相同。"

@[legal_source] def source2018Art88p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨88,0⟩,"1"⟩
  quotation := "总理领导国务院的工作。副总理、国务委员协助总理工作。"

@[legal_source] def source2018Art88p3 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨88,0⟩,"3"⟩
  quotation := "总理召集和主持国务院常务会议和国务院全体会议。"

open Personnel (Office)
open CnLaw CnLaw.Semantics.OrganizationAuthority

/-! ## 形式化模型 -/

/-- 第85条规定，中华人民共和国国务院即中央人民政府。 -/
@[legal_model] def centralPeoplesGovernment := stateCouncilOrgId

@[legal_model] inductive Body where | council | ministry | commission deriving DecidableEq, Repr

/-- 第86条列举组成后，分别规定国务院、各部、各委员会的负责制。 -/
@[legal_model] def responsibleOffice : Body → Office
  | .council => .premier
  | .ministry => .minister
  | .commission => .commissionDirector

@[legal_model] def councilOffices : List Office :=
  [.premier, .vicePremier, .stateCouncillor, .minister, .commissionDirector, .auditorGeneral, .secretaryGeneral]

@[legal_model] def executiveMeetingOffices : List Office :=
  [.premier, .vicePremier, .stateCouncillor, .secretaryGeneral]

abbrev sameTerm := StandingCommitteeTerm.sameTerm

/-- 第87条第二款对三类职务规定连续任职上限，其他职务超出本条判断范围。 -/
@[legal_model] def termLimitedOffices : List Office := [.premier, .vicePremier, .stateCouncillor]

@[legal_model] def consecutiveTermsAllowed (office : Office) (count : Nat) : Option Bool :=
  if termLimitedOffices.contains office then some (decide (count ≤ 2))
  else none

@[legal_model] inductive Meeting where | executive | plenary deriving DecidableEq, Repr

/-- 第88条第三款规定，总理召集和主持国务院常务会议和全体会议。 -/
@[legal_model] def convenesAndPresides (_ : Meeting) : Office := .premier

@[legal_model] def assistingOffices : List Office := [.vicePremier, .stateCouncillor]

@[legal_model] def assistsPremier (office : Office) := assistingOffices.contains office

/-! ## 原文及模型期望 -/

@[law_binding] def councilCompositionBinding : CnLaw.LegalModel.ScopeBinding Office :=
  .ofSource councilCompositionBindingSource (councilOffices)

@[law_binding] def executiveCompositionBinding : CnLaw.LegalModel.ScopeBinding Office :=
  .ofSource executiveCompositionBindingSource (executiveMeetingOffices)

@[law_binding] def consecutiveLimitBinding : CnLaw.LegalModel.ScopeBinding Office :=
  .ofSource consecutiveLimitBindingSource (termLimitedOffices)

@[law_binding] def assistanceBinding : CnLaw.LegalModel.ScopeBinding Office :=
  .ofSource assistanceBindingSource (assistingOffices)

/-! ## 模型回归 -/
example : consecutiveTermsAllowed .premier 3 = some false := by decide
example : consecutiveTermsAllowed .minister 3 = none := by decide
example : assistsPremier .vicePremier = true := by decide


/-! ## 法源与实质模型绑定 -/

@[law_binding] def councilIdentityModelBinding :=
  CnLaw.LegalModel.ValueBinding.ofSource source2018Art85p1 (centralPeoplesGovernment)

@[law_binding] def councilResponsibilityModelBinding :=
  CnLaw.LegalModel.ValueBinding.ofSource source2018Art86p9 (responsibleOffice)

@[law_binding] def councilTermModelBinding :=
  CnLaw.LegalModel.ValueBinding.ofSource source2018Art87p1 (StandingCommitteeTerm.sameTerm)

@[law_binding] def councilTermCeilingModelBinding :=
  CnLaw.LegalModel.ValueBinding.ofSource consecutiveLimitBindingSource (consecutiveTermsAllowed)

@[law_binding] def premierAssistanceModelBinding :=
  CnLaw.LegalModel.ValueBinding.ofSource source2018Art88p1 (assistsPremier)

@[law_binding] def premierPresidingModelBinding :=
  CnLaw.LegalModel.ValueBinding.ofSource source2018Art88p3 (convenesAndPresides)

end CnLaw.Semantics.Constitution.StateCouncil
