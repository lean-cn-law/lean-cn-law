import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国黑土地保护法》第八条：黑土地保护标准的制定和完善

现行《中华人民共和国黑土地保护法》（`cn_07_021`，2022-06-24 通过，2022-08-01 施行）第八条：

国务院标准化主管部门和农业农村、自然资源、水行政等主管部门按照职责分工，制定和完善黑土地质量和其他保护标准。

本模块核验第8条三项要求：按照职责分工、制定和完善黑土地质量标准、制定和完善其他保护标准。
本模块不认定立法缺陷；职责分工、标准内容与制定完善行为，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.BlackSoil.ProtectionStandards

open CnLaw CnLaw.Organization

@[legal_model] structure Art8Facts where
  /-- 按照职责分工。 -/
  accordingToDivisionOfResponsibilities : FactStatus
  /-- 制定和完善黑土地质量标准。 -/
  formulatesAndImprovesBlackSoilQualityStandards : FactStatus
  /-- 制定和完善其他保护标准。 -/
  formulatesAndImprovesOtherProtectionStandards : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art8 :
    LegalModel (Art8Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_021", "2022-06-24"⟩ 8 "1"
       "国务院标准化主管部门和农业农村、自然资源、水行政等主管部门按照职责分工，制定和完善黑土地质量和其他保护标准。"
     methods := [.literal]
     conclusion := "按职责分工 ∧ 制定完善黑土地质量标准 ∧ 制定完善其他保护标准 三项全部成立 → 第8条要求成立。"
     scopeNote := "只核第8条三项要求：职责分工、黑土地质量标准与其他保护标准的认定由外部事实或有权解释核定；国务院标准化主管部门和农业农村、自然资源、水行政等主管部门为责任主体，不另作主体类型门控。"
     externalFacts := ["是否按照职责分工", "是否制定和完善黑土地质量标准", "是否制定和完善其他保护标准"] },
   fun f =>
     (f.accordingToDivisionOfResponsibilities.and
        f.formulatesAndImprovesBlackSoilQualityStandards).and
        f.formulatesAndImprovesOtherProtectionStandards⟩

theorem art8_iff (f : Art8Facts) :
    art8.expected f = .established ↔
      (f.accordingToDivisionOfResponsibilities = .established ∧
        f.formulatesAndImprovesBlackSoilQualityStandards = .established ∧
        f.formulatesAndImprovesOtherProtectionStandards = .established) := by
  unfold art8
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art8_negated_iff (f : Art8Facts) :
    art8.expected f = .negated ↔
      (f.accordingToDivisionOfResponsibilities = .negated ∨
        f.formulatesAndImprovesBlackSoilQualityStandards = .negated ∨
        f.formulatesAndImprovesOtherProtectionStandards = .negated) := by
  unfold art8
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art8_edges :
    art8.expected ⟨.established, .established, .established⟩ = .established ∧
    art8.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art8.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art8.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art8.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    (art8.reading.source.provision.article.base,
      art8.reading.source.provision.paragraph) = (8, "1") := rfl

end CnLaw.Semantics.BlackSoil.ProtectionStandards
