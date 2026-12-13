import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitutional.Organization.Authority

/-!
# 形式化范围：中华人民共和国宪法第65条末款、第67条第6项（2004、2018年文本）
- 第65条末款：常委会成员兼职限制。
- 第67条第6项：监督工作的具体机关；2018年两处均增列监察机关，但类别与具体组织不同。
只核验各版明列范围，不认定外部任职事实或具体监督行为。
-/
namespace CnLaw.Semantics.Constitution.CommitteeLists

open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.LawSource (SourceText)

/-! ## 共用类型 -/

@[legal_model] inductive Edition where | amended2004 | amended2018 deriving DecidableEq, Repr

/-- 第65条末款的机关职务类别；跨版全集包含后版新增监察机关，具体版别另行筛选。 -/
@[legal_model] inductive OfficeClass where
  | administration | supervision | adjudication | prosecution
  deriving DecidableEq, Repr

/-- 第67条第6项逐版列举的监督机关，不将机关职务类别当作具体监督对象。 -/
@[legal_model] inductive OversightTarget where
  | stateCouncil | militaryCommission | supervisionCommission | supremeCourt | supremeProcuratorate
  deriving DecidableEq, Repr

/-! ## 第65条末款：常委会成员兼职限制（各版共用模型） -/


@[legal_source] def source2004Art65p8 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2004-03-14",⟨65,0⟩,"8"⟩
  quotation := "全国人民代表大会常务委员会的组成人员不得担任国家行政机关、审判机关和检察机关的职务。"

@[legal_source] def incompatibilitySource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨65,0⟩,"8"⟩
  quotation := "全国人民代表大会常务委员会的组成人员不得担任国家行政机关、监察机关、审判机关和检察机关的职务。"

def incompatibilityReading (edition : Edition) : CnLaw.Interpretation.Reading SourceText :=
  { source := match edition with
      | .amended2004 => source2004Art65p8
      | .amended2018 => incompatibilitySource
    methods := [.literal,.historical]

    conclusion := match edition with
      | .amended2004 => "常委会组成人员不得担任行政、审判、检察机关职务。"
      | .amended2018 => "常委会组成人员不得担任行政、监察、审判、检察机关职务。"
    scopeNote := "仅各版第65条明列的兼职限制，不把没有明列解释为其他法律允许兼职。"
    assumptions := ["OfficeClass 表示2004和2018所列机关类别的并集；构造子存在不代表某版已明列。"]
    externalFacts := ["同一人在同一期间的常委会成员身份、实际任职及机关类别。"] }

/-- 按版本给出兼职禁止的完整明列范围。 -/
@[legal_model] def incompatibleOffices : Edition → List OfficeClass
  | .amended2004 => [.administration, .adjudication, .prosecution]
  | .amended2018 => [.administration, .supervision, .adjudication, .prosecution]

/-- 常委会成员身份和在相应机关任职须属于同一人在同一时间的事实；此处仅核验第65条明文规定的兼职限制。 -/
@[legal_model] def expressIncompatibility (edition : Edition) (office : Option OfficeClass)
    (member holdsOffice : FactStatus) : FactStatus :=
  let listed := match office with
    | none => FactStatus.undetermined
    | some k => FactStatus.ofBool ((incompatibleOffices edition).contains k)
  member.and (holdsOffice.and listed)

@[legal_model] def incompatibilityBinding : CnLaw.LegalModel (List OfficeClass) :=
  ⟨incompatibilityReading .amended2018, incompatibleOffices .amended2018⟩

@[legal_model] def incompatibilityConditionsModelBinding : CnLaw.LegalModel
    (Option OfficeClass → FactStatus → FactStatus → FactStatus) :=
  ⟨incompatibilityReading .amended2018, expressIncompatibility .amended2018⟩

@[legal_model] def historicIncompatibilityBinding : CnLaw.LegalModel (List OfficeClass) :=
  ⟨incompatibilityReading .amended2004, incompatibleOffices .amended2004⟩

@[legal_model] def historicIncompatibilityConditionsModelBinding : CnLaw.LegalModel
    (Option OfficeClass → FactStatus → FactStatus → FactStatus) :=
  ⟨incompatibilityReading .amended2004, expressIncompatibility .amended2004⟩

/-! ### 模型回归 -/
example : expressIncompatibility .amended2018 (some .supervision) .established .undetermined = .undetermined := by decide
example : expressIncompatibility .amended2004 (some .supervision) .established .established = .negated := by decide

/-! ## 第67条第6项：明列受监督机关（各版共用模型） -/


@[legal_source] def source2004Art67p1Item6 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2004-03-14",⟨67,0⟩,"1"⟩
  quotation := "（六）监督国务院、中央军事委员会、最高人民法院和最高人民检察院的工作；"

@[legal_source] def oversightSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（六）监督国务院、中央军事委员会、国家监察委员会、最高人民法院和最高人民检察院的工作；"

def oversightReading (edition : Edition) : CnLaw.Interpretation.Reading SourceText :=
  { source := match edition with
      | .amended2004 => source2004Art67p1Item6
      | .amended2018 => oversightSource
    methods := [.literal,.historical]

    conclusion := match edition with
      | .amended2004 => "常委会监督国务院、中央军委、最高法、最高检的工作。"
      | .amended2018 => "常委会监督国务院、中央军委、国家监察委、最高法、最高检的工作。"
    scopeNote := "本项明列机关与监督工作的职权，不推定其他授权或已经监督。"
    assumptions := ["OversightTarget 表示两版具体受监督机关的并集，不等同于第65条的机关类别。"]
    externalFacts := ["实际行为机关及受监督机关身份。"] }

/-- 按版本给出监督机关名单，2004年不含2018年新增的监察机关。 -/
@[legal_model] def oversightTargets : Edition → List OversightTarget
  | .amended2004 => [.stateCouncil, .militaryCommission, .supremeCourt, .supremeProcuratorate]
  | .amended2018 => [.stateCouncil, .militaryCommission, .supervisionCommission, .supremeCourt,
      .supremeProcuratorate]

/-- 核验该机关是否属于本项明列的监督对象，并非个案监督行为授权。 -/
@[legal_model] def hasListedOversight (edition : Edition) (actor : OrgId) (target : OversightTarget) : Bool :=
  actor == npcscOrgId && (oversightTargets edition).contains target

@[legal_model] def oversightBinding : CnLaw.LegalModel (List OversightTarget) :=
  ⟨oversightReading .amended2018, oversightTargets .amended2018⟩

@[legal_model] def oversightActorModelBinding : CnLaw.LegalModel (OrgId → OversightTarget → Bool) :=
  ⟨oversightReading .amended2018, hasListedOversight .amended2018⟩

@[legal_model] def historicOversightBinding : CnLaw.LegalModel (List OversightTarget) :=
  ⟨oversightReading .amended2004, oversightTargets .amended2004⟩

@[legal_model] def historicOversightActorModelBinding : CnLaw.LegalModel (OrgId → OversightTarget → Bool) :=
  ⟨oversightReading .amended2004, hasListedOversight .amended2004⟩

/-! ### 模型回归 -/
example : hasListedOversight .amended2018 npcscOrgId .supervisionCommission = true := by decide
example : hasListedOversight .amended2004 npcscOrgId .supervisionCommission = false := by decide
example : hasListedOversight .amended2018 npcOrgId .supervisionCommission = false := by decide

end CnLaw.Semantics.Constitution.CommitteeLists
