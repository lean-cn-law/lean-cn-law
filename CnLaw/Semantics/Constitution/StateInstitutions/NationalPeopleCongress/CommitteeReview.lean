import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.ListedPowers
import CnLaw.Semantics.Constitutional.Legislation.Conflict

/-!
# 形式化范围：宪法第67条第5、7、8项（2018年文本及2004年正文核对），计划预算调整与规范性文件撤销的各自条件。
-/
namespace CnLaw.Semantics.Constitution.CommitteeReview

open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.ListedPowers CnLaw.Semantics.Legislation

/-! ## 第5项：执行中必要的调整方案 -/


/-- 各项事实须对应同一份计划或预算调整方案。实际审查、批准及其法律效果另行核验。 -/
@[legal_model] def adjustment (actor : OrgId) (action : Action) (subject : Subject)
    (recess duringExecution necessary partialChange : FactStatus) : FactStatus :=
  FactStatus.all [.ofBool (actor == npcscOrgId && (action == .examine || action == .approve) &&
    (subject == .developmentPlan || subject == .stateBudget)), recess, duringExecution, necessary, partialChange]

@[legal_source] def adjustmentSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（五）在全国人民代表大会闭会期间，审查和批准国民经济和社会发展计划、国家预算在执行过程中所必须作的部分调整方案；"

@[legal_model] def adjustmentBinding : LegalModel (OrgId → Action → Subject → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := adjustmentSource, methods := [.literal]
     conclusion := "闭会期间，审查和批准执行中必须进行的部分计划或预算调整。"
     scopeNote := "仅明列计划及预算，四项事实不可省略。"
     externalFacts := ["闭会、执行中、必要性与部分调整。"] }, adjustment⟩

example : adjustment npcscOrgId .approve .stateBudget .established .established .undetermined .established = .undetermined := by decide

/-! ## 第7、8项：撤销权（共用模型、分别限定制定机关和上位法） -/


@[legal_model] inductive Issuer where
  | stateCouncil | provincialLevelStatePowerOrgan | other
  deriving DecidableEq, Repr

/-- 第67条第7、8项不同制定机关的规范性文件类型；是否抵触上位法另有事实依据。 -/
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

@[legal_source] def councilRevocationSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（七）撤销国务院制定的同宪法、法律相抵触的行政法规、决定和命令；"

@[legal_model] def councilRevocationBinding : LegalModel (OrgId → Issuer → Instrument → (Kind → FactStatus) → FactStatus) :=
  ⟨{ source := councilRevocationSource, methods := [.literal]
     conclusion := "国务院的行政法规、决定、命令同宪法或法律抵触时，属于本项撤销事由。"
     scopeNote := "仅国务院文种；不混入第八项地方性法规或决议。"
     externalFacts := ["同一文件及适用宪法、法律的抵触认定。"] }, revocation⟩

@[legal_source] def provincialRevocationSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（八）撤销省、自治区、直辖市国家权力机关制定的同宪法、法律和行政法规相抵触的地方性法规和决议；"

@[legal_model] def provincialRevocationBinding : LegalModel (OrgId → Issuer → Instrument → (Kind → FactStatus) → FactStatus) :=
  ⟨{ source := provincialRevocationSource, methods := [.literal]
     conclusion := "省级国家权力机关地方性法规、决议同宪法、法律或行政法规抵触时，属于本项撤销事由。"
     scopeNote := "仅省、自治区、直辖市国家权力机关及所列文种，任一抵触成立。"
     externalFacts := ["制定机关、文件性质及适用上位法抵触认定。"] }, revocation⟩

@[legal_model] def revocationGroundsBinding : LegalModel (Issuer → Instrument → List Kind) :=
  ⟨{ source := councilRevocationSource, methods := [.literal]
     conclusion := "两项具有不同制定机关、文种及可比较的上位法集合。"
     scopeNote := "类型表达两项文种的共同建模范围，不宣称每类文件在两项均适用。"
     supporting := [⟨provincialRevocationSource,.relatedProvision,"省级国家权力机关文种及上位法。"⟩] }, grounds⟩

example : revocation npcscOrgId .stateCouncil .order (fun _ => .undetermined) = .undetermined := by decide

end CnLaw.Semantics.Constitution.CommitteeReview
