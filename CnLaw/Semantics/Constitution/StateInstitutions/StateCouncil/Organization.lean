import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Personnel
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.StandingCommitteeTerm

/-!
# 形式化范围：中华人民共和国宪法第85—88条（1982、2004、2018年正文核对）
- 第85条国务院身份；第86条组成及负责制。
- 第87条届期与连续任职限制；第88条协助、常务会议构成及总理召集主持。
2018年各模型绑定独立法源；历史正文回归不代替相应版本Norm。具体任职、人数和会议事实另核。
-/
namespace CnLaw.Semantics.Constitution.StateCouncil

open Personnel (Office)
open CnLaw CnLaw.Semantics.OrganizationAuthority

/-! ## 第85条：国务院与中央人民政府 -/


/-- 第85条规定，中华人民共和国国务院即中央人民政府。 -/
@[legal_model] def centralPeoplesGovernment := stateCouncilOrgId

@[legal_source] def source2018Art85p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨85,0⟩,"1"⟩
  quotation := "中华人民共和国国务院，即中央人民政府，是最高国家权力机关的执行机关，是最高国家行政机关。"

@[legal_model] def councilIdentityModelBinding : LegalModel CnLaw.Organization.OrgId :=
  ⟨{ source := source2018Art85p1, methods := [.literal]
     conclusion := "国务院即中央人民政府，两个称谓指同一机关。"
     scopeNote := "仅机关身份，不由此推出具体职权。" }, centralPeoplesGovernment⟩

example : centralPeoplesGovernment = stateCouncilOrgId := rfl

/-! ## 第86条第一至八款：国务院组成 -/


@[legal_model] def councilOffices : List Office :=
  [.premier, .vicePremier, .stateCouncillor, .minister, .commissionDirector, .auditorGeneral, .secretaryGeneral]

@[legal_source] def councilCompositionBindingSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨86,0⟩,"1"⟩
  quotation := "国务院由下列人员组成："

/-- 此处七段原文只用于本项；在同一解释中声明，不另建七个顶层名字。 -/
@[legal_model] def councilCompositionBinding : LegalModel (List Office) :=
  ⟨{ source := councilCompositionBindingSource, methods := [.literal]
     conclusion := "国务院组成由七类明列职务构成；若干人不指定人数。"
     scopeNote := "Office 是跨机关职务的建模全集，本条只限定国务院七类。"
     supporting := [
       ⟨⟨⟨.registered "cn_01_001","2018-03-11",⟨86,0⟩,"2"⟩,"总理，"⟩,.relatedProvision,"总理。"⟩,
       ⟨⟨⟨.registered "cn_01_001","2018-03-11",⟨86,0⟩,"3"⟩,"副总理若干人，"⟩,.relatedProvision,"副总理。"⟩,
       ⟨⟨⟨.registered "cn_01_001","2018-03-11",⟨86,0⟩,"4"⟩,"国务委员若干人，"⟩,.relatedProvision,"国务委员。"⟩,
       ⟨⟨⟨.registered "cn_01_001","2018-03-11",⟨86,0⟩,"5"⟩,"各部部长，"⟩,.relatedProvision,"各部部长。"⟩,
       ⟨⟨⟨.registered "cn_01_001","2018-03-11",⟨86,0⟩,"6"⟩,"各委员会主任，"⟩,.relatedProvision,"各委员会主任。"⟩,
       ⟨⟨⟨.registered "cn_01_001","2018-03-11",⟨86,0⟩,"7"⟩,"审计长，"⟩,.relatedProvision,"审计长。"⟩,
       ⟨⟨⟨.registered "cn_01_001","2018-03-11",⟨86,0⟩,"8"⟩,"秘书长。"⟩,.relatedProvision,"秘书长。"⟩]
     externalFacts := ["具体人选是否任职及人数。"] }, councilOffices⟩

example : councilOffices.contains .auditorGeneral = true := by decide
example : councilOffices.contains .president = false := by decide

/-! ## 第86条第九款：各类机关负责制 -/


@[legal_model] inductive Body where | council | ministry | commission deriving DecidableEq, Repr

/-- 第86条列举组成后，分别规定国务院、各部、各委员会的负责制。 -/
@[legal_model] def responsibleOffice : Body → Office
  | .council => .premier
  | .ministry => .minister
  | .commission => .commissionDirector

@[legal_source] def source2018Art86p9 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨86,0⟩,"9"⟩
  quotation := "国务院实行总理负责制。各部、各委员会实行部长、主任负责制。"

@[legal_model] def councilResponsibilityModelBinding : LegalModel (Body → Office) :=
  ⟨{ source := source2018Art86p9, methods := [.literal]
     conclusion := "国务院、各部、各委员会分别实行总理、部长、主任负责制。"
     scopeNote := "区分机关类别及对应职务；负责制不是一项任意授权。" }, responsibleOffice⟩

example : responsibleOffice .ministry = .minister := rfl
example : responsibleOffice .commission = .commissionDirector := rfl

/-! ## 第87条第一款：国务院届期 -/


abbrev sameTerm := StandingCommitteeTerm.sameTerm

@[legal_source] def source2018Art87p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨87,0⟩,"1"⟩
  quotation := "国务院每届任期同全国人民代表大会每届任期相同。"

@[legal_model] def councilTermModelBinding : LegalModel (Nat → Nat → Bool) :=
  ⟨{ source := source2018Art87p1, methods := [.literal,.systematic]
     conclusion := "国务院每届任期同对应全国人大每届任期相等，不先假定一律实际五年。"
     scopeNote := "届期关系；全国人大通常届期和非常情况延任据第60条另核。"
     supporting := [⟨Congress.source2018Art60p1,.relatedProvision,"全国人大通常届期。"⟩,
       ⟨Congress.source2018Art60p2,.relatedProvision,"非常情况延任条件。"⟩]
     externalFacts := ["对应两机关实际届期。"] }, StandingCommitteeTerm.sameTerm⟩

example : sameTerm 6 6 = true := rfl
example : sameTerm 5 6 = false := rfl

/-! ## 第87条第二款：连续任职限制 -/


/-- 第87条第二款对三类职务规定连续任职上限，其他职务超出本条判断范围。 -/
@[legal_model] def termLimitedOffices : List Office := [.premier, .vicePremier, .stateCouncillor]

/-- 第87条仅总理、副总理、国务委员有本条明示连续两届限制，其他职务不得据此自动加限。 -/
@[legal_model] def consecutiveTermsAllowed (office : Office) (count : Nat) : Option Bool :=
  if termLimitedOffices.contains office then some (decide (count ≤ 2))
  else none

@[legal_source] def consecutiveLimitBindingSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨87,0⟩,"2"⟩
  quotation := "总理、副总理、国务委员连续任职不得超过两届。"

def consecutiveLimitReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := consecutiveLimitBindingSource
  methods := [.literal]
  conclusion := "总理、副总理、国务委员连续任职至多两届，含第二届。"
  scopeNote := "仅三类明列职务；其他职务未由本款确定，不代表无限制。"
  externalFacts := ["具体职务及实际连续任职届数。"]

@[legal_model] def consecutiveLimitBinding : LegalModel (List Office) :=
  ⟨consecutiveLimitReading, termLimitedOffices⟩

@[legal_model] def councilTermCeilingModelBinding : LegalModel (Office → Nat → Option Bool) :=
  ⟨consecutiveLimitReading, consecutiveTermsAllowed⟩

example : consecutiveTermsAllowed .premier 3 = some false := by decide
example : consecutiveTermsAllowed .minister 3 = none := by decide

/-! ## 第88条第一款：协助总理工作 -/


@[legal_model] def assistingOffices : List Office := [.vicePremier, .stateCouncillor]

/-- 第88条明确副总理和国务委员协助总理工作；协助不等于取得总理全部职权。 -/
@[legal_model] def assistsPremier (office : Office) := assistingOffices.contains office

@[legal_source] def source2018Art88p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨88,0⟩,"1"⟩
  quotation := "总理领导国务院的工作。副总理、国务委员协助总理工作。"

@[legal_source] def assistanceBindingSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨88,0⟩,"1"⟩
  quotation := "副总理、国务委员协助总理工作。"

def premierAssistanceReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := assistanceBindingSource
  methods := [.literal]
  conclusion := "副总理、国务委员协助总理工作；并非全部国务院职务均为本款明列协助者。"
  scopeNote := "第88条第一款明列的协助角色，不把协助当作独立授权。"
  supporting := [⟨source2018Art88p1,.relatedProvision,"总理领导国务院工作的完整上下文。"⟩]

@[legal_model] def assistanceBinding : LegalModel (List Office) :=
  ⟨premierAssistanceReading, assistingOffices⟩

@[legal_model] def premierAssistanceModelBinding : LegalModel (Office → Bool) :=
  ⟨premierAssistanceReading, assistsPremier⟩

example : assistsPremier .vicePremier = true := by decide
example : assistsPremier .minister = false := by decide

/-! ## 第88条第二款：国务院常务会议组成 -/


@[legal_model] def executiveMeetingOffices : List Office :=
  [.premier, .vicePremier, .stateCouncillor, .secretaryGeneral]

@[legal_source] def executiveCompositionBindingSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨88,0⟩,"2"⟩
  quotation := "总理、副总理、国务委员、秘书长组成国务院常务会议。"

@[legal_model] def executiveCompositionBinding : LegalModel (List Office) :=
  ⟨{ source := executiveCompositionBindingSource, methods := [.literal]
     conclusion := "常务会议由总理、副总理、国务委员和秘书长组成。"
     scopeNote := "常务会议的四类职务，不等同国务院全体成员；不推出会议已经举行。" }, executiveMeetingOffices⟩

example : executiveMeetingOffices.contains .auditorGeneral = false := by decide

/-! ## 第88条第三款：召集和主持会议 -/


@[legal_model] inductive Meeting where | executive | plenary deriving DecidableEq, Repr

/-- 第88条第三款规定，总理召集和主持国务院常务会议和全体会议。 -/
@[legal_model] def convenesAndPresides (_ : Meeting) : Office := .premier

@[legal_source] def source2018Art88p3 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨88,0⟩,"3"⟩
  quotation := "总理召集和主持国务院常务会议和国务院全体会议。"

@[legal_model] def premierPresidingModelBinding : LegalModel (Meeting → Office) :=
  ⟨{ source := source2018Art88p3, methods := [.literal]
     conclusion := "总理召集和主持国务院常务会议及全体会议。"
     scopeNote := "Meeting 表示本款两类会议；实际召集主持情况另核。" }, convenesAndPresides⟩

example : convenesAndPresides .executive = .premier := rfl
example : convenesAndPresides .plenary = .premier := rfl

end CnLaw.Semantics.Constitution.StateCouncil
