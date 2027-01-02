import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国集会游行示威法》第十九条：禁止扰乱、冲击和破坏依法举行的活动

现行《中华人民共和国集会游行示威法》（`cn_02_015`，2009-08-27 修正并施行）第十九条：

依法举行的集会、游行、示威，任何人不得以暴力、胁迫或者其他非法手段进行扰乱、冲击和破坏。

本模块核验第19条禁止性规则：依法举行集会、游行、示威 ∧ 不存在（以暴力、胁迫或者其他非法手段 ∧ 进行扰乱、冲击和破坏）→ 第19条要求成立。
上述概念的认定，均由外部事实或有权解释核定。

本模块不认定立法缺陷。
-/

namespace CnLaw.Semantics.Constitutional.Assembly.ProtectionFromDisruption

open CnLaw CnLaw.Organization

@[legal_model] structure ProtectionFromDisruptionFacts where
  /-- 依法举行的集会、游行、示威。 -/
  lawfullyHeldAssemblyProcessionDemonstration : FactStatus
  /-- 以暴力、胁迫或者其他非法手段。 -/
  usesViolenceCoercionOrOtherIllegalMeans : FactStatus
  /-- 进行扰乱、冲击和破坏。 -/
  disruptsAssaultsOrDestroys : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art19ProtectionFromDisruption :
    LegalModel (ProtectionFromDisruptionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_015", "2009-08-27"⟩ 19 "1"
       "依法举行的集会、游行、示威，任何人不得以暴力、胁迫或者其他非法手段进行扰乱、冲击和破坏。"
     methods := [.literal]
     conclusion := "依法举行集会、游行、示威 ∧ 不存在（以暴力、胁迫或者其他非法手段 ∧ 进行扰乱、冲击和破坏）的，第19条要求成立；否则不成立。"
     scopeNote := "只核第19条禁止性规则：依法举行、非法手段及扰乱冲击破坏的认定由外部事实或有权解释核定。"
     externalFacts := ["集会、游行、示威是否依法举行，任何人是否以暴力、胁迫或者其他非法手段进行扰乱、冲击和破坏。"] },
   fun f =>
     f.lawfullyHeldAssemblyProcessionDemonstration.and
       (f.usesViolenceCoercionOrOtherIllegalMeans.and
         f.disruptsAssaultsOrDestroys).not⟩

theorem art19_protection_from_disruption_iff (f : ProtectionFromDisruptionFacts) :
    art19ProtectionFromDisruption.expected f = .established ↔
      (f.lawfullyHeldAssemblyProcessionDemonstration = .established ∧
        (f.usesViolenceCoercionOrOtherIllegalMeans = .negated ∨
          f.disruptsAssaultsOrDestroys = .negated)) := by
  unfold art19ProtectionFromDisruption
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem art19_protection_from_disruption_negated_iff (f : ProtectionFromDisruptionFacts) :
    art19ProtectionFromDisruption.expected f = .negated ↔
      (f.lawfullyHeldAssemblyProcessionDemonstration = .negated ∨
        (f.usesViolenceCoercionOrOtherIllegalMeans = .established ∧
          f.disruptsAssaultsOrDestroys = .established)) := by
  unfold art19ProtectionFromDisruption
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]

theorem art19_protection_from_disruption_edges :
    art19ProtectionFromDisruption.expected ⟨.established, .negated, .established⟩ = .established ∧
    art19ProtectionFromDisruption.expected ⟨.established, .established, .negated⟩ = .established ∧
    art19ProtectionFromDisruption.expected ⟨.established, .established, .established⟩ = .negated ∧
    art19ProtectionFromDisruption.expected ⟨.negated, .negated, .negated⟩ = .negated ∧
    art19ProtectionFromDisruption.expected ⟨.established, .undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art19ProtectionFromDisruption.reading.source.provision.article.base,
        art19ProtectionFromDisruption.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(19, "1")] := rfl

end CnLaw.Semantics.Constitutional.Assembly.ProtectionFromDisruption
