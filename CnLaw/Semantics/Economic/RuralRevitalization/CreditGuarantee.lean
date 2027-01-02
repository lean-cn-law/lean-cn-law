import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国乡村振兴促进法》第六十三条：财政金融政策与农业信贷担保

现行《中华人民共和国乡村振兴促进法》（`cn_05_060`，2021-04-29 通过，2021-06-01 施行）第六十三条分两款：

第一款：国家综合运用财政、金融等政策措施，完善政府性融资担保机制，依法完善乡村资产抵押担保权能，改进、加强乡村振兴的金融支持和服务。

第二款：财政出资设立的农业信贷担保机构应当主要为从事农业生产和与农业生产直接相关的经营主体服务。

本模块按款分别建模：第1款五项任务合取；第2款两类主要服务对象合取。
本模块不认定立法缺陷；各项要求是否履行及主体范围，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.RuralRevitalization.CreditGuarantee

open CnLaw CnLaw.Organization

@[legal_model] structure Paragraph1Facts where
  /-- 综合运用财政、金融等政策措施。 -/
  comprehensivelyAppliesFiscalFinancialAndOtherPolicyMeasures : FactStatus
  /-- 完善政府性融资担保机制。 -/
  improvesGovernmentFinancingGuaranteeMechanism : FactStatus
  /-- 依法完善乡村资产抵押担保权能。 -/
  improvesRuralAssetMortgageAndGuaranteeCapacityAccordingToLaw : FactStatus
  /-- 改进乡村振兴的金融支持和服务。 -/
  improvesFinancialSupportAndServicesForRuralRevitalization : FactStatus
  /-- 加强乡村振兴的金融支持和服务。 -/
  strengthensFinancialSupportAndServicesForRuralRevitalization : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art63Paragraph1 :
    LegalModel (Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_060", "2021-04-29"⟩ 63 "1"
       "国家综合运用财政、金融等政策措施，完善政府性融资担保机制，依法完善乡村资产抵押担保权能，改进、加强乡村振兴的金融支持和服务。"
     methods := [.literal]
     conclusion := "第63条第1款五项任务全部成立的，第1款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第63条第1款五项任务：财政金融等政策措施、政府性融资担保机制、乡村资产抵押担保权能及改进加强金融支持服务的认定由外部事实或有权解释核定；“等政策措施”为不穷尽列举。"
     externalFacts := ["是否综合运用财政、金融等政策措施", "是否完善政府性融资担保机制", "是否依法完善乡村资产抵押担保权能", "是否改进乡村振兴的金融支持和服务", "是否加强乡村振兴的金融支持和服务"] },
   fun f =>
     ((f.comprehensivelyAppliesFiscalFinancialAndOtherPolicyMeasures.and
        f.improvesGovernmentFinancingGuaranteeMechanism).and
        (f.improvesRuralAssetMortgageAndGuaranteeCapacityAccordingToLaw.and
          f.improvesFinancialSupportAndServicesForRuralRevitalization)).and
        f.strengthensFinancialSupportAndServicesForRuralRevitalization⟩

theorem art63_paragraph1_iff (f : Paragraph1Facts) :
    art63Paragraph1.expected f = .established ↔
      (f.comprehensivelyAppliesFiscalFinancialAndOtherPolicyMeasures = .established ∧
        f.improvesGovernmentFinancingGuaranteeMechanism = .established ∧
        f.improvesRuralAssetMortgageAndGuaranteeCapacityAccordingToLaw = .established ∧
        f.improvesFinancialSupportAndServicesForRuralRevitalization = .established ∧
        f.strengthensFinancialSupportAndServicesForRuralRevitalization = .established) := by
  unfold art63Paragraph1
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art63_paragraph1_negated_iff (f : Paragraph1Facts) :
    art63Paragraph1.expected f = .negated ↔
      (f.comprehensivelyAppliesFiscalFinancialAndOtherPolicyMeasures = .negated ∨
        f.improvesGovernmentFinancingGuaranteeMechanism = .negated ∨
        f.improvesRuralAssetMortgageAndGuaranteeCapacityAccordingToLaw = .negated ∨
        f.improvesFinancialSupportAndServicesForRuralRevitalization = .negated ∨
        f.strengthensFinancialSupportAndServicesForRuralRevitalization = .negated) := by
  unfold art63Paragraph1
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art63_paragraph1_edges :
    art63Paragraph1.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art63Paragraph1.expected ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art63Paragraph1.expected ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art63Paragraph1.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art63Paragraph1.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art63Paragraph1.expected ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art63Paragraph1.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Paragraph2Facts where
  /-- 主要为从事农业生产的经营主体服务。 -/
  mainlyServesBusinessEntitiesEngagedInAgriculturalProduction : FactStatus
  /-- 主要为与农业生产直接相关的经营主体服务。 -/
  mainlyServesBusinessEntitiesDirectlyRelatedToAgriculturalProduction : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art63Paragraph2 :
    LegalModel (Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_060", "2021-04-29"⟩ 63 "2"
       "财政出资设立的农业信贷担保机构应当主要为从事农业生产和与农业生产直接相关的经营主体服务。"
     methods := [.literal]
     conclusion := "第63条第2款主要为从事农业生产主体服务 ∧ 主要为与农业生产直接相关主体服务 均成立 → 第2款要求成立。"
     scopeNote := "只核第63条第2款两类主要服务对象：“财政出资设立的农业信贷担保机构”“主要”“与农业生产直接相关”的认定由外部事实或有权解释核定；“主要”的比例标准待有权解释。"
     externalFacts := ["是否主要为从事农业生产的经营主体服务", "是否主要为与农业生产直接相关的经营主体服务"] },
   fun f =>
     f.mainlyServesBusinessEntitiesEngagedInAgriculturalProduction.and
       f.mainlyServesBusinessEntitiesDirectlyRelatedToAgriculturalProduction⟩

theorem art63_paragraph2_iff (f : Paragraph2Facts) :
    art63Paragraph2.expected f = .established ↔
      (f.mainlyServesBusinessEntitiesEngagedInAgriculturalProduction = .established ∧
        f.mainlyServesBusinessEntitiesDirectlyRelatedToAgriculturalProduction = .established) := by
  unfold art63Paragraph2
  simp only [FactStatus.and_eq_established_iff]

theorem art63_paragraph2_negated_iff (f : Paragraph2Facts) :
    art63Paragraph2.expected f = .negated ↔
      (f.mainlyServesBusinessEntitiesEngagedInAgriculturalProduction = .negated ∨
        f.mainlyServesBusinessEntitiesDirectlyRelatedToAgriculturalProduction = .negated) := by
  unfold art63Paragraph2
  simp only [FactStatus.and_eq_negated_iff]

theorem art63_paragraph2_edges :
    art63Paragraph2.expected ⟨.established, .established⟩ = .established ∧
    art63Paragraph2.expected ⟨.negated, .established⟩ = .negated ∧
    art63Paragraph2.expected ⟨.established, .negated⟩ = .negated ∧
    art63Paragraph2.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art63Paragraph1.reading.source.provision.article.base,
        art63Paragraph1.reading.source.provision.paragraph),
     (art63Paragraph2.reading.source.provision.article.base,
        art63Paragraph2.reading.source.provision.paragraph)] =
      [(63, "1"), (63, "2")] := rfl

end CnLaw.Semantics.Economic.RuralRevitalization.CreditGuarantee
