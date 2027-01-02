import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国计量法》第二条：适用范围与遵守义务

现行《中华人民共和国计量法》（`cn_05_005`，2018-10-26 第五次修正施行）第二条：

在中华人民共和国境内，建立计量基准器具、计量标准器具，进行计量检定，制造、修理、销售、使用计量器具，必须遵守本法。

本模块核验第二条遵守义务的触发条件。在境内从事任一类所列活动即负有遵守义务。
以地域和四类活动为五项输入，不将义务本身或履行情况作为输入。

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
  /-- 制造、修理、销售或使用计量器具，任一行为成立即成立，四者均被否定才否定。 -/
  manufacturesRepairsSellsOrUsesMeasuringInstruments : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2ApplicationScopeAndCompliance :
    LegalModel (ApplicationScopeAndComplianceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_005", "2018-10-26"⟩ 2 "1"
       "在中华人民共和国境内，建立计量基准器具、计量标准器具，进行计量检定，制造、修理、销售、使用计量器具，必须遵守本法。"
     methods := [.literal]
     conclusion := "在中华人民共和国境内从事任一列举活动，即触发第二条规定的遵守义务。地域被否定或四类活动均被否定时，本条不触发该义务。"
     scopeNote := "只判断第二条是否触发遵守义务。最后一类活动涵盖制造、修理、销售、使用计量器具中的任一行为。本模型不判断当事人是否实际遵守本法。"
     externalFacts := ["活动地点是否在境内，是否建立计量基准器具，是否建立计量标准器具，是否进行计量检定，是否制造、修理、销售或使用计量器具。"] },
   fun f =>
     f.withinTerritoryOfPRC.and
       (f.establishesMetrologyBenchmarkInstruments.or
         (f.establishesMetrologyStandardInstruments.or
           (f.conductsMetrologyVerification.or f.manufacturesRepairsSellsOrUsesMeasuringInstruments)))⟩

theorem art2_application_scope_compliance_iff (f : ApplicationScopeAndComplianceFacts) :
    art2ApplicationScopeAndCompliance.expected f = .established ↔
      f.withinTerritoryOfPRC = .established ∧
        (f.establishesMetrologyBenchmarkInstruments = .established ∨
         f.establishesMetrologyStandardInstruments = .established ∨
         f.conductsMetrologyVerification = .established ∨
         f.manufacturesRepairsSellsOrUsesMeasuringInstruments = .established) := by
  unfold art2ApplicationScopeAndCompliance
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art2_application_scope_compliance_negated_iff (f : ApplicationScopeAndComplianceFacts) :
    art2ApplicationScopeAndCompliance.expected f = .negated ↔
      f.withinTerritoryOfPRC = .negated ∨
        (f.establishesMetrologyBenchmarkInstruments = .negated ∧
         f.establishesMetrologyStandardInstruments = .negated ∧
         f.conductsMetrologyVerification = .negated ∧
         f.manufacturesRepairsSellsOrUsesMeasuringInstruments = .negated) := by
  unfold art2ApplicationScopeAndCompliance
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art2_application_scope_compliance_edges :
    art2ApplicationScopeAndCompliance.expected ⟨.established, .established, .negated, .negated, .negated⟩ = .established ∧
    art2ApplicationScopeAndCompliance.expected ⟨.established, .negated, .established, .negated, .negated⟩ = .established ∧
    art2ApplicationScopeAndCompliance.expected ⟨.established, .negated, .negated, .established, .negated⟩ = .established ∧
    art2ApplicationScopeAndCompliance.expected ⟨.established, .negated, .negated, .negated, .established⟩ = .established ∧
    art2ApplicationScopeAndCompliance.expected ⟨.established, .undetermined, .negated, .established, .negated⟩ = .established ∧
    art2ApplicationScopeAndCompliance.expected ⟨.negated, .undetermined, .established, .established, .established⟩ = .negated ∧
    art2ApplicationScopeAndCompliance.expected ⟨.undetermined, .negated, .negated, .negated, .negated⟩ = .negated ∧
    art2ApplicationScopeAndCompliance.expected ⟨.established, .negated, .negated, .negated, .negated⟩ = .negated ∧
    art2ApplicationScopeAndCompliance.expected ⟨.established, .negated, .undetermined, .negated, .negated⟩ = .undetermined ∧
    art2ApplicationScopeAndCompliance.expected ⟨.undetermined, .established, .negated, .negated, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art2ApplicationScopeAndCompliance.reading.source.provision.article.base,
        art2ApplicationScopeAndCompliance.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(2, "1")] := rfl

end CnLaw.Semantics.Economic.Metrology.ApplicationScopeAndCompliance
