import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反电信网络诈骗法》第十条：电话卡数量限制、异常办卡核查与核验机制

现行《中华人民共和国反电信网络诈骗法》（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）第十条：

办理电话卡不得超出国家有关规定限制的数量。

对经识别存在异常办卡情形的，电信业务经营者有权加强核查或者拒绝办卡。具体识别办法由国务院电信主管部门制定。

国务院电信主管部门组织建立电话用户开卡数量核验机制和风险信息共享机制，并为用户查询名下电话卡信息提供便捷渠道。

本模块核验第10条的三组要件：
数量限制：未超出国家有关规定限制的数量的，符合第10条第一款；超出的不符合；
异常办卡处理：电信业务经营者 ∧ 经识别存在异常办卡情形 ∧ 加强核查或者拒绝办卡 → 第10条第二款权限成立；
核验与共享机制：国务院电信主管部门 ∧ 组织建立电话用户开卡数量核验机制和风险信息共享机制 ∧ 为用户查询名下电话卡信息提供便捷渠道 → 第10条第三款要求成立。
“国家有关规定限制的数量”“异常办卡情形”“具体识别办法”“开卡数量核验机制和风险信息共享机制”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.AntiTelecomFraud.PhoneCardLimits

open CnLaw CnLaw.Organization

/-! ## 一、第10条第一款：办理电话卡不得超出规定数量 -/

@[legal_model] structure QuantityLimitFacts where
  /-- 超出国家有关规定限制的数量。 -/
  exceedsNationalQuantityLimit : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art10QuantityLimit :
    LegalModel (QuantityLimitFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 10 "1"
       "办理电话卡不得超出国家有关规定限制的数量。"
     methods := [.literal]
     conclusion := "未超出国家有关规定限制的数量的，符合第10条第一款数量限制；超出的不符合；是否超出的认定由外部核定。"
     scopeNote := "只核第10条第一款数量限制：“国家有关规定限制的数量”的认定由外部事实或有权解释核定。"
     externalFacts := ["办理电话卡是否超出国家有关规定限制的数量。"] },
   fun f => f.exceedsNationalQuantityLimit.not⟩

theorem art10_quantity_limit_iff (f : QuantityLimitFacts) :
    art10QuantityLimit.expected f = .established ↔
      f.exceedsNationalQuantityLimit = .negated := by
  unfold art10QuantityLimit
  simp only [FactStatus.not_eq_established_iff]

theorem art10_quantity_limit_negated_iff (f : QuantityLimitFacts) :
    art10QuantityLimit.expected f = .negated ↔
      f.exceedsNationalQuantityLimit = .established := by
  unfold art10QuantityLimit
  simp only [FactStatus.not_eq_negated_iff]

theorem art10_quantity_limit_edges :
    art10QuantityLimit.expected ⟨.negated⟩ = .established ∧
    art10QuantityLimit.expected ⟨.established⟩ = .negated ∧
    art10QuantityLimit.expected ⟨.undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第10条第二款：异常办卡情形的核查或者拒绝办卡 -/

@[legal_model] structure AbnormalCardHandlingFacts where
  /-- 电信业务经营者。 -/
  isTelecomBusinessOperator : FactStatus
  /-- 经识别存在异常办卡情形。 -/
  identifiedAbnormalCardApplication : FactStatus
  /-- 加强核查或者拒绝办卡。 -/
  strengthensVerificationOrRefusesCard : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art10AbnormalCardHandling :
    LegalModel (AbnormalCardHandlingFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 10 "2"
       "对经识别存在异常办卡情形的，电信业务经营者有权加强核查或者拒绝办卡。具体识别办法由国务院电信主管部门制定。"
     methods := [.literal]
     conclusion := "电信业务经营者 ∧ 经识别存在异常办卡情形 ∧ 加强核查或者拒绝办卡的，第10条第二款权限成立；三要件之一不成立的不成立。"
     scopeNote := "只核第10条第二款异常办卡处理的三要件：“异常办卡情形”“加强核查或者拒绝办卡”的认定由外部事实或有权解释核定；具体识别办法由国务院电信主管部门制定。"
     externalFacts := ["是否电信业务经营者，是否经识别存在异常办卡情形，是否加强核查或者拒绝办卡。"] },
   fun f =>
     (f.isTelecomBusinessOperator.and f.identifiedAbnormalCardApplication).and
       f.strengthensVerificationOrRefusesCard⟩

theorem art10_abnormal_card_handling_iff (f : AbnormalCardHandlingFacts) :
    art10AbnormalCardHandling.expected f = .established ↔
      (f.isTelecomBusinessOperator = .established ∧
        f.identifiedAbnormalCardApplication = .established ∧
        f.strengthensVerificationOrRefusesCard = .established) := by
  unfold art10AbnormalCardHandling
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art10_abnormal_card_handling_negated_iff (f : AbnormalCardHandlingFacts) :
    art10AbnormalCardHandling.expected f = .negated ↔
      (f.isTelecomBusinessOperator = .negated ∨
        f.identifiedAbnormalCardApplication = .negated ∨
        f.strengthensVerificationOrRefusesCard = .negated) := by
  unfold art10AbnormalCardHandling
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art10_abnormal_card_handling_edges :
    art10AbnormalCardHandling.expected ⟨.established, .established, .established⟩ = .established ∧
    art10AbnormalCardHandling.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art10AbnormalCardHandling.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art10AbnormalCardHandling.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art10AbnormalCardHandling.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 三、第10条第三款：开卡数量核验机制与风险信息共享机制 -/

@[legal_model] structure MechanismFacts where
  /-- 国务院电信主管部门。 -/
  isStateCouncilTelecomAuthority : FactStatus
  /-- 组织建立电话用户开卡数量核验机制和风险信息共享机制。 -/
  establishesVerificationAndRiskSharingMechanisms : FactStatus
  /-- 为用户查询名下电话卡信息提供便捷渠道。 -/
  providesConvenientQueryChannel : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art10Mechanisms :
    LegalModel (MechanismFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 10 "3"
       "国务院电信主管部门组织建立电话用户开卡数量核验机制和风险信息共享机制，并为用户查询名下电话卡信息提供便捷渠道。"
     methods := [.literal]
     conclusion := "国务院电信主管部门 ∧ 组织建立开卡数量核验机制和风险信息共享机制 ∧ 为用户查询名下电话卡信息提供便捷渠道的，第10条第三款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第10条第三款机制建设三要件：“开卡数量核验机制和风险信息共享机制”“便捷渠道”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否国务院电信主管部门，是否组织建立电话用户开卡数量核验机制和风险信息共享机制，是否为用户查询名下电话卡信息提供便捷渠道。"] },
   fun f =>
     (f.isStateCouncilTelecomAuthority.and
        f.establishesVerificationAndRiskSharingMechanisms).and
       f.providesConvenientQueryChannel⟩

theorem art10_mechanisms_iff (f : MechanismFacts) :
    art10Mechanisms.expected f = .established ↔
      (f.isStateCouncilTelecomAuthority = .established ∧
        f.establishesVerificationAndRiskSharingMechanisms = .established ∧
        f.providesConvenientQueryChannel = .established) := by
  unfold art10Mechanisms
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art10_mechanisms_negated_iff (f : MechanismFacts) :
    art10Mechanisms.expected f = .negated ↔
      (f.isStateCouncilTelecomAuthority = .negated ∨
        f.establishesVerificationAndRiskSharingMechanisms = .negated ∨
        f.providesConvenientQueryChannel = .negated) := by
  unfold art10Mechanisms
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art10_mechanisms_edges :
    art10Mechanisms.expected ⟨.established, .established, .established⟩ = .established ∧
    art10Mechanisms.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art10Mechanisms.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art10Mechanisms.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art10Mechanisms.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art10QuantityLimit.reading.source.provision.article.base,
        art10QuantityLimit.reading.source.provision.paragraph),
      (art10AbnormalCardHandling.reading.source.provision.article.base,
        art10AbnormalCardHandling.reading.source.provision.paragraph),
      (art10Mechanisms.reading.source.provision.article.base,
        art10Mechanisms.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(10, "1"), (10, "2"), (10, "3")] := rfl

end CnLaw.Semantics.AntiTelecomFraud.PhoneCardLimits
