import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反电信网络诈骗法》第三十五条：特定地区临时风险防范措施

现行《中华人民共和国反电信网络诈骗法》（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）第三十五条：

经国务院反电信网络诈骗工作机制决定或者批准，公安、金融、电信等部门对电信网络诈骗活动严重的特定地区，可以依照国家有关规定采取必要的临时风险防范措施。

本模块核验第35条：经国务院反电信网络诈骗工作机制决定或者批准 ∧ 公安、金融、电信等部门 ∧ 特定地区电信网络诈骗活动严重 ∧ 依照国家有关规定采取必要的临时风险防范措施 → 第35条要求成立。
“国务院反电信网络诈骗工作机制”“电信网络诈骗活动严重的特定地区”“临时风险防范措施”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.AntiTelecomFraud.RegionalMeasures

open CnLaw CnLaw.Organization

@[legal_model] structure RegionalMeasuresFacts where
  /-- 经国务院反电信网络诈骗工作机制决定或者批准。 -/
  decidedOrApprovedByStateCouncilMechanism : FactStatus
  /-- 公安、金融、电信等部门。 -/
  isPublicSecurityFinanceOrTelecomDepartment : FactStatus
  /-- 电信网络诈骗活动严重的特定地区。 -/
  specificRegionWithSeriousFraud : FactStatus
  /-- 依照国家有关规定采取必要的临时风险防范措施。 -/
  takesTemporaryRiskPreventionMeasures : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art35RegionalMeasures :
    LegalModel (RegionalMeasuresFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 35 "1"
       "经国务院反电信网络诈骗工作机制决定或者批准，公安、金融、电信等部门对电信网络诈骗活动严重的特定地区，可以依照国家有关规定采取必要的临时风险防范措施。"
     methods := [.literal]
     conclusion := "经国务院反电信网络诈骗工作机制决定或者批准 ∧ 公安、金融、电信等部门 ∧ 针对电信网络诈骗活动严重的特定地区 ∧ 依照国家有关规定采取必要的临时风险防范措施的，第35条要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第35条临时风险防范措施的四要件：“国务院反电信网络诈骗工作机制决定或者批准”“电信网络诈骗活动严重的特定地区”“临时风险防范措施”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否经国务院反电信网络诈骗工作机制决定或者批准，是否公安、金融、电信等部门，是否电信网络诈骗活动严重的特定地区，是否依照国家有关规定采取必要的临时风险防范措施。"] },
   fun f =>
     ((f.decidedOrApprovedByStateCouncilMechanism.and
        f.isPublicSecurityFinanceOrTelecomDepartment).and
       f.specificRegionWithSeriousFraud).and
     f.takesTemporaryRiskPreventionMeasures⟩

theorem art35_regional_measures_iff (f : RegionalMeasuresFacts) :
    art35RegionalMeasures.expected f = .established ↔
      (f.decidedOrApprovedByStateCouncilMechanism = .established ∧
        f.isPublicSecurityFinanceOrTelecomDepartment = .established ∧
        f.specificRegionWithSeriousFraud = .established ∧
        f.takesTemporaryRiskPreventionMeasures = .established) := by
  unfold art35RegionalMeasures
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art35_regional_measures_negated_iff (f : RegionalMeasuresFacts) :
    art35RegionalMeasures.expected f = .negated ↔
      (f.decidedOrApprovedByStateCouncilMechanism = .negated ∨
        f.isPublicSecurityFinanceOrTelecomDepartment = .negated ∨
        f.specificRegionWithSeriousFraud = .negated ∨
        f.takesTemporaryRiskPreventionMeasures = .negated) := by
  unfold art35RegionalMeasures
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art35_regional_measures_edges :
    art35RegionalMeasures.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art35RegionalMeasures.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art35RegionalMeasures.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art35RegionalMeasures.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art35RegionalMeasures.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art35RegionalMeasures.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art35RegionalMeasures.reading.source.provision.article.base,
        art35RegionalMeasures.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(35, "1")] := rfl

end CnLaw.Semantics.AntiTelecomFraud.RegionalMeasures
