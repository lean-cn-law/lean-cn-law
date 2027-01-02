import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第七条：扶持特定地区体育事业发展

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第七条：

国家采取财政支持、帮助建设体育设施等措施，扶持革命老区、民族地区、边疆地区、经济欠发达地区体育事业的发展。

本模块核验第7条：国家采取财政支持、帮助建设体育设施等措施 ∧ 扶持革命老区、民族地区、边疆地区、经济欠发达地区体育事业的发展 → 第7条要求成立。
“财政支持、帮助建设体育设施等措施”与“革命老区、民族地区、边疆地区、经济欠发达地区”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.RegionalSupport

open CnLaw CnLaw.Organization

@[legal_model] structure RegionalSupportFacts where
  /-- 国家采取财政支持、帮助建设体育设施等措施。 -/
  adoptsSupportMeasures : FactStatus
  /-- 扶持革命老区、民族地区、边疆地区、经济欠发达地区体育事业的发展。 -/
  supportsDesignatedRegionalSportsDevelopment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art7RegionalSupport :
    LegalModel (RegionalSupportFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 7 "1"
       "国家采取财政支持、帮助建设体育设施等措施，扶持革命老区、民族地区、边疆地区、经济欠发达地区体育事业的发展。"
     methods := [.literal]
     conclusion := "国家采取财政支持、帮助建设体育设施等措施 ∧ 扶持革命老区、民族地区、边疆地区、经济欠发达地区体育事业的发展的，第7条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第7条两要件：“财政支持、帮助建设体育设施等措施”与“革命老区、民族地区、边疆地区、经济欠发达地区”的认定由外部事实或有权解释核定；“等”为开放式列举。"
     externalFacts := ["是否采取财政支持、帮助建设体育设施等措施，是否扶持革命老区、民族地区、边疆地区、经济欠发达地区体育事业的发展。"] },
   fun f =>
     f.adoptsSupportMeasures.and f.supportsDesignatedRegionalSportsDevelopment⟩

theorem art7_regional_support_iff (f : RegionalSupportFacts) :
    art7RegionalSupport.expected f = .established ↔
      (f.adoptsSupportMeasures = .established ∧
        f.supportsDesignatedRegionalSportsDevelopment = .established) := by
  unfold art7RegionalSupport
  simp only [FactStatus.and_eq_established_iff]

theorem art7_regional_support_negated_iff (f : RegionalSupportFacts) :
    art7RegionalSupport.expected f = .negated ↔
      (f.adoptsSupportMeasures = .negated ∨
        f.supportsDesignatedRegionalSportsDevelopment = .negated) := by
  unfold art7RegionalSupport
  simp only [FactStatus.and_eq_negated_iff]

theorem art7_regional_support_edges :
    art7RegionalSupport.expected ⟨.established, .established⟩ = .established ∧
    art7RegionalSupport.expected ⟨.negated, .established⟩ = .negated ∧
    art7RegionalSupport.expected ⟨.established, .negated⟩ = .negated ∧
    art7RegionalSupport.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art7RegionalSupport.reading.source.provision.article.base,
        art7RegionalSupport.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(7, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.RegionalSupport
