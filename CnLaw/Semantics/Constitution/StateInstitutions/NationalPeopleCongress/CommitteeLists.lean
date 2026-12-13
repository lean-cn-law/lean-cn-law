import CnLaw.Kernel.LawSource.Attributes
import CnLaw.Semantics.Constitutional.Organization.Authority

/-! 2004及2018年宪法第65条末款与第67条第6项。前者列举机关类别，后者列举受监督的具体机关，两处范围不同。 -/
namespace CnLaw.Semantics.Constitution.CommitteeLists

/-! ## 已核对法源 -/

@[legal_source] def source2004Art65p8 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2004-03-14",⟨65,0⟩,"8"⟩
  quotation := "全国人民代表大会常务委员会的组成人员不得担任国家行政机关、审判机关和检察机关的职务。"

@[legal_source] def source2004Art67p1Item6 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2004-03-14",⟨67,0⟩,"1"⟩
  quotation := "（六）监督国务院、中央军事委员会、最高人民法院和最高人民检察院的工作；"


open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 法源声明 -/

@[legal_source] def incompatibilitySource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨65,0⟩,"8"⟩
  quotation := "全国人民代表大会常务委员会的组成人员不得担任国家行政机关、监察机关、审判机关和检察机关的职务。"

@[legal_source] def oversightSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（六）监督国务院、中央军事委员会、国家监察委员会、最高人民法院和最高人民检察院的工作；"

/-! ## 形式化模型 -/

inductive Edition where | amended2004 | amended2018 deriving DecidableEq, Repr
inductive OfficeClass where
  | administration | supervision | adjudication | prosecution
  deriving DecidableEq, Repr
inductive OversightTarget where
  | stateCouncil | militaryCommission | supervisionCommission | supremeCourt | supremeProcuratorate
  deriving DecidableEq, Repr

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

@[legal_model] def oversightTargets : Edition → List OversightTarget
  | .amended2004 => [.stateCouncil, .militaryCommission, .supremeCourt, .supremeProcuratorate]
  | .amended2018 => [.stateCouncil, .militaryCommission, .supervisionCommission, .supremeCourt,
      .supremeProcuratorate]

@[legal_model] def hasListedOversight (edition : Edition) (actor : OrgId) (target : OversightTarget) : Bool :=
  actor == npcscOrgId && (oversightTargets edition).contains target

/-! ## 原文及模型期望 -/

@[law_binding] def incompatibilityBinding : CnLaw.LawSource.ScopeBinding (OfficeClass) :=
  .ofSource incompatibilitySource (incompatibleOffices .amended2018)

@[law_binding] def oversightBinding : CnLaw.LawSource.ScopeBinding (OversightTarget) :=
  .ofSource oversightSource (oversightTargets .amended2018)


/-! ## 法源与实质模型绑定 -/

@[law_binding] def incompatibilityConditionsModelBinding :=
  CnLaw.LawSource.ValueBinding.ofSource incompatibilitySource (expressIncompatibility)

@[law_binding] def oversightActorModelBinding :=
  CnLaw.LawSource.ValueBinding.ofSource oversightSource (hasListedOversight)

@[law_binding] def historicIncompatibilityBinding :=
  CnLaw.LawSource.ValueBinding.ofSource source2004Art65p8 (incompatibleOffices .amended2004)

@[law_binding] def historicOversightBinding :=
  CnLaw.LawSource.ValueBinding.ofSource source2004Art67p1Item6 (oversightTargets .amended2004)

end CnLaw.Semantics.Constitution.CommitteeLists
