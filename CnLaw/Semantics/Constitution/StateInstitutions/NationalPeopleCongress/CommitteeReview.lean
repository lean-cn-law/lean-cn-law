import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.ListedPowers
import CnLaw.Semantics.Constitutional.Legislation.Conflict

/-! 第67条第5、7、8项在2004及2018年修正文本中保留。 -/
namespace CnLaw.Semantics.Constitution.CommitteeReview
open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.ListedPowers CnLaw.Semantics.Legislation

/-! ## 法源声明 -/

@[legal_source] def adjustmentSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（五）在全国人民代表大会闭会期间，审查和批准国民经济和社会发展计划、国家预算在执行过程中所必须作的部分调整方案；"

@[legal_source] def councilRevocationSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（七）撤销国务院制定的同宪法、法律相抵触的行政法规、决定和命令；"

@[legal_source] def provincialRevocationSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（八）撤销省、自治区、直辖市国家权力机关制定的同宪法、法律和行政法规相抵触的地方性法规和决议；"

/-! ## 形式化模型 -/

/-- 各项事实须对应同一份计划或预算调整方案。实际审查、批准及其法律效果另行核验。 -/
@[legal_model] def adjustment (actor : OrgId) (action : Action) (subject : Subject)
    (recess duringExecution necessary partialChange : FactStatus) : FactStatus :=
  FactStatus.all [.ofBool (actor == npcscOrgId && (action == .examine || action == .approve) &&
    (subject == .developmentPlan || subject == .stateBudget)), recess, duringExecution, necessary, partialChange]

@[legal_model] inductive Issuer where
  | stateCouncil | provincialLevelStatePowerOrgan | other
  deriving DecidableEq, Repr

@[legal_model] inductive Instrument where
  | regulation (kind : Kind) | decision | order | resolution
  deriving DecidableEq, Repr

/-- 第67条第7、8项分别限定制定机关与文件类型。省级国家权力机关包括省、自治区、直辖市的国家权力机关。 -/
@[legal_model] def grounds : Issuer → Instrument → List Kind
  | .stateCouncil, .regulation .administrativeRegulation
  | .stateCouncil, .decision | .stateCouncil, .order => [.constitution,.law]
  | .provincialLevelStatePowerOrgan, .regulation .localRegulation
  | .provincialLevelStatePowerOrgan, .resolution => [.constitution,.law,.administrativeRegulation]
  | _, _ => []

/-- 抵触证据须关联同一文件与相应类别的适用上位法；任一项抵触成立即可满足该项事由。 -/
@[legal_model] def revocation (actor : OrgId) (issuer : Issuer) (instrument : Instrument)
    (conflict : Kind → FactStatus) : FactStatus :=
  (FactStatus.ofBool (actor == npcscOrgId)).and
    ((grounds issuer instrument).foldl (fun found k => found.or (conflict k)) .negated)

/-! ## 原文及模型期望 -/

@[law_binding] def adjustmentBinding : CnLaw.LegalModel.ValueBinding (OrgId → Action → Subject → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  .ofSource adjustmentSource adjustment

@[law_binding] def councilRevocationBinding : CnLaw.LegalModel.ValueBinding (OrgId → Issuer → Instrument → (Kind → FactStatus) → FactStatus) :=
  .ofSource councilRevocationSource revocation

@[law_binding] def provincialRevocationBinding : CnLaw.LegalModel.ValueBinding (OrgId → Issuer → Instrument → (Kind → FactStatus) → FactStatus) :=
  .ofSource provincialRevocationSource revocation

@[law_binding] def revocationGroundsBinding :=
  CnLaw.LegalModel.ValueBinding.ofSources councilRevocationSource [provincialRevocationSource] grounds

end CnLaw.Semantics.Constitution.CommitteeReview
