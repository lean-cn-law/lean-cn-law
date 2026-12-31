import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国计量法》第二条：适用范围与遵守义务

现行《中华人民共和国计量法》（`cn_05_005`，2018-10-26 第五次修正施行）第二条：

在中华人民共和国境内，建立计量基准器具、计量标准器具，进行计量检定，制造、修理、销售、使用计量器具，必须遵守本法。

本模块核验第2条：在中华人民共和国境内建立计量基准器具 ∧ 建立计量标准器具 ∧ 进行计量检定 ∧ 制造、修理、销售、使用计量器具 ∧ 必须遵守本法 → 第2条要求成立。
适用地域与各项活动的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.Metrology.ApplicationScopeAndCompliance

open CnLaw CnLaw.Organization

@[legal_model] structure ApplicationScopeAndComplianceFacts where
  /-- 在中华人民共和国境内。 -/
  withinTerritoryOfPRC : FactStatus
  /-- 建立计量基准器具。 -/
  establishesMetrologyBenchmarkInstruments : FactStatus
  /-- 建立计量标准器具。 -/
  establishesMetrologyStandardInstruments : FactStatus
  /-- 进行计量检定。 -/
  conductsMetrologyVerification : FactStatus
  /-- 制造、修理、销售、使用计量器具。 -/
  manufacturesRepairsSellsOrUsesMeasuringInstruments : FactStatus
  /-- 必须遵守本法。 -/
  mustComplyWithThisLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2ApplicationScopeAndCompliance :
    LegalModel (ApplicationScopeAndComplianceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_005", "2018-10-26"⟩ 2 "1"
       "在中华人民共和国境内，建立计量基准器具、计量标准器具，进行计量检定，制造、修理、销售、使用计量器具，必须遵守本法。"
     methods := [.literal]
     conclusion := "在境内建立基准器具 ∧ 建立标准器具 ∧ 进行检定 ∧ 制造修理销售使用器具 ∧ 遵守本法的，第2条要求成立；五要件之一不成立的不成立。"
     scopeNote := "只核第2条五要件：适用地域、各类计量活动与遵守本法义务的认定由外部事实或有权解释核定。"
     externalFacts := ["是否在中华人民共和国境内，是否建立计量基准器具，是否建立计量标准器具，是否进行计量检定，是否制造修理销售使用计量器具，是否必须遵守本法。"] },
   fun f =>
     ((((f.withinTerritoryOfPRC.and
        f.establishesMetrologyBenchmarkInstruments).and
        f.establishesMetrologyStandardInstruments).and
        f.conductsMetrologyVerification).and
        f.manufacturesRepairsSellsOrUsesMeasuringInstruments).and
        f.mustComplyWithThisLaw⟩

theorem art2_application_scope_compliance_iff (f : ApplicationScopeAndComplianceFacts) :
    art2ApplicationScopeAndCompliance.expected f = .established ↔
      (f.withinTerritoryOfPRC = .established ∧
        f.establishesMetrologyBenchmarkInstruments = .established ∧
        f.establishesMetrologyStandardInstruments = .established ∧
        f.conductsMetrologyVerification = .established ∧
        f.manufacturesRepairsSellsOrUsesMeasuringInstruments = .established ∧
        f.mustComplyWithThisLaw = .established) := by
  unfold art2ApplicationScopeAndCompliance
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art2_application_scope_compliance_negated_iff (f : ApplicationScopeAndComplianceFacts) :
    art2ApplicationScopeAndCompliance.expected f = .negated ↔
      (f.withinTerritoryOfPRC = .negated ∨
        f.establishesMetrologyBenchmarkInstruments = .negated ∨
        f.establishesMetrologyStandardInstruments = .negated ∨
        f.conductsMetrologyVerification = .negated ∨
        f.manufacturesRepairsSellsOrUsesMeasuringInstruments = .negated ∨
        f.mustComplyWithThisLaw = .negated) := by
  unfold art2ApplicationScopeAndCompliance
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art2_application_scope_compliance_edges :
    art2ApplicationScopeAndCompliance.expected ⟨.established, .established, .established, .established, .established, .established⟩ = .established ∧
    art2ApplicationScopeAndCompliance.expected ⟨.negated, .established, .established, .established, .established, .established⟩ = .negated ∧
    art2ApplicationScopeAndCompliance.expected ⟨.established, .negated, .established, .established, .established, .established⟩ = .negated ∧
    art2ApplicationScopeAndCompliance.expected ⟨.established, .established, .negated, .established, .established, .established⟩ = .negated ∧
    art2ApplicationScopeAndCompliance.expected ⟨.established, .established, .established, .negated, .established, .established⟩ = .negated ∧
    art2ApplicationScopeAndCompliance.expected ⟨.established, .established, .established, .established, .negated, .established⟩ = .negated ∧
    art2ApplicationScopeAndCompliance.expected ⟨.established, .established, .established, .established, .established, .negated⟩ = .negated ∧
    art2ApplicationScopeAndCompliance.expected ⟨.undetermined, .established, .established, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art2ApplicationScopeAndCompliance.reading.source.provision.article.base,
        art2ApplicationScopeAndCompliance.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(2, "1")] := rfl

end CnLaw.Semantics.Economic.Metrology.ApplicationScopeAndCompliance
