import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国进出口商品检验法》第六条：合格评定活动、合格评定程序与检验结果采信

现行《中华人民共和国进出口商品检验法》（`cn_05_008`，2021-04-29 修正并施行）第六条：

必须实施的进出口商品检验，是指确定列入目录的进出口商品是否符合国家技术规范的强制性要求的合格评定活动。

合格评定程序包括：抽样、检验和检查；评估、验证和合格保证；注册、认可和批准以及各项的组合。

对本条第一款规定的进出口商品检验，商检机构可以采信检验机构的检验结果；国家商检部门对前述检验机构实行目录管理。

本模块分款核验第6条：
- 第1款：进出口商品检验是确定列入目录商品是否符合国家技术规范强制性要求的合格评定活动 → 第1款定义要求成立。
- 第2款：合格评定程序包括抽样检验检查、评估验证合格保证、注册认可批准及各项组合 → 第2款要求成立。
- 第3款第一句：商检机构可以采信检验机构的检验结果 → 第1句要求成立。
- 第3款第二句：国家商检部门对前述检验机构实行目录管理 → 第2句要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.ImportExportInspection.ConformityAssessmentAndResults

open CnLaw CnLaw.Organization

@[legal_model] structure MandatoryInspectionDefinitionFacts where
  /-- 必须实施的进出口商品检验是指确定列入目录的进出口商品是否符合国家技术规范强制性要求的合格评定活动。 -/
  inspectionIsConformityAssessmentOnListedCommoditiesMeetingTechnicalRequirements : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6MandatoryInspectionDefinition :
    LegalModel (MandatoryInspectionDefinitionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_008", "2021-04-29"⟩ 6 "1"
       "必须实施的进出口商品检验，是指确定列入目录的进出口商品是否符合国家技术规范的强制性要求的合格评定活动。"
     methods := [.literal]
     conclusion := "进出口商品检验属于确定列入目录商品是否符合国家技术规范强制性要求的合格评定活动的，第6条第1款要求成立；否则不成立。"
     scopeNote := "只核第6条第1款：列入目录商品、国家技术规范强制性要求及合格评定活动的认定由外部事实或有权解释核定。"
     externalFacts := ["必须实施的进出口商品检验是否指确定列入目录的进出口商品是否符合国家技术规范的强制性要求的合格评定活动。"] },
   fun f => f.inspectionIsConformityAssessmentOnListedCommoditiesMeetingTechnicalRequirements⟩

theorem art6_mandatory_inspection_definition_iff (f : MandatoryInspectionDefinitionFacts) :
    art6MandatoryInspectionDefinition.expected f = .established ↔
      f.inspectionIsConformityAssessmentOnListedCommoditiesMeetingTechnicalRequirements = .established := by
  unfold art6MandatoryInspectionDefinition
  rfl

theorem art6_mandatory_inspection_definition_negated_iff (f : MandatoryInspectionDefinitionFacts) :
    art6MandatoryInspectionDefinition.expected f = .negated ↔
      f.inspectionIsConformityAssessmentOnListedCommoditiesMeetingTechnicalRequirements = .negated := by
  unfold art6MandatoryInspectionDefinition
  rfl

theorem art6_mandatory_inspection_definition_edges :
    art6MandatoryInspectionDefinition.expected ⟨.established⟩ = .established ∧
    art6MandatoryInspectionDefinition.expected ⟨.negated⟩ = .negated ∧
    art6MandatoryInspectionDefinition.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure ProceduresFacts where
  /-- 合格评定程序包括抽样、检验和检查；评估、验证和合格保证；注册、认可和批准以及各项的组合。 -/
  proceduresIncludeListedItemsAndCombinations : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6Procedures :
    LegalModel (ProceduresFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_008", "2021-04-29"⟩ 6 "2"
       "合格评定程序包括：抽样、检验和检查；评估、验证和合格保证；注册、认可和批准以及各项的组合。"
     methods := [.literal]
     conclusion := "合格评定程序包括第6条第2款所列各项及其组合的，第2款要求成立；否则不成立。"
     scopeNote := "只核第6条第2款：抽样检验检查、评估验证保证、注册认可批准及组合的认定由外部事实或有权解释核定。"
     externalFacts := ["合格评定程序是否包括抽样、检验和检查，评估、验证和合格保证，注册、认可和批准以及各项的组合。"] },
   fun f => f.proceduresIncludeListedItemsAndCombinations⟩

theorem art6_procedures_iff (f : ProceduresFacts) :
    art6Procedures.expected f = .established ↔
      f.proceduresIncludeListedItemsAndCombinations = .established := by
  unfold art6Procedures
  rfl

theorem art6_procedures_negated_iff (f : ProceduresFacts) :
    art6Procedures.expected f = .negated ↔
      f.proceduresIncludeListedItemsAndCombinations = .negated := by
  unfold art6Procedures
  rfl

theorem art6_procedures_edges :
    art6Procedures.expected ⟨.established⟩ = .established ∧
    art6Procedures.expected ⟨.negated⟩ = .negated ∧
    art6Procedures.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure ResultsAdoptionFacts where
  /-- 商检机构可以采信检验机构的检验结果。 -/
  commodityInspectionInstitutionMayAdoptInspectionInstitutionResults : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6ResultsAdoption :
    LegalModel (ResultsAdoptionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_008", "2021-04-29"⟩ 6 "3"
       "对本条第一款规定的进出口商品检验，商检机构可以采信检验机构的检验结果；国家商检部门对前述检验机构实行目录管理。"
     methods := [.literal]
     conclusion := "商检机构可以采信检验机构检验结果的，第6条第3款第一句要求成立；否则不成立。"
     scopeNote := "只核第6条第3款第一句：商检机构采信检验结果及检验机构的认定由外部事实或有权解释核定；“可以”为授权性规范。"
     externalFacts := ["对本条第一款规定的进出口商品检验，商检机构是否可以采信检验机构的检验结果。"] },
   fun f => f.commodityInspectionInstitutionMayAdoptInspectionInstitutionResults⟩

theorem art6_results_adoption_iff (f : ResultsAdoptionFacts) :
    art6ResultsAdoption.expected f = .established ↔
      f.commodityInspectionInstitutionMayAdoptInspectionInstitutionResults = .established := by
  unfold art6ResultsAdoption
  rfl

theorem art6_results_adoption_negated_iff (f : ResultsAdoptionFacts) :
    art6ResultsAdoption.expected f = .negated ↔
      f.commodityInspectionInstitutionMayAdoptInspectionInstitutionResults = .negated := by
  unfold art6ResultsAdoption
  rfl

theorem art6_results_adoption_edges :
    art6ResultsAdoption.expected ⟨.established⟩ = .established ∧
    art6ResultsAdoption.expected ⟨.negated⟩ = .negated ∧
    art6ResultsAdoption.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure InstitutionsCatalogueFacts where
  /-- 国家商检部门对前述检验机构实行目录管理。 -/
  nationalDepartmentAppliesCatalogueManagementToInspectionInstitutions : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6InstitutionsCatalogue :
    LegalModel (InstitutionsCatalogueFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_008", "2021-04-29"⟩ 6 "3"
       "对本条第一款规定的进出口商品检验，商检机构可以采信检验机构的检验结果；国家商检部门对前述检验机构实行目录管理。"
     methods := [.literal]
     conclusion := "国家商检部门对前述检验机构实行目录管理的，第6条第3款第二句要求成立；否则不成立。"
     scopeNote := "只核第6条第3款第二句：国家商检部门对检验机构目录管理的认定由外部事实或有权解释核定。"
     externalFacts := ["国家商检部门是否对前述检验机构实行目录管理。"] },
   fun f => f.nationalDepartmentAppliesCatalogueManagementToInspectionInstitutions⟩

theorem art6_institutions_catalogue_iff (f : InstitutionsCatalogueFacts) :
    art6InstitutionsCatalogue.expected f = .established ↔
      f.nationalDepartmentAppliesCatalogueManagementToInspectionInstitutions = .established := by
  unfold art6InstitutionsCatalogue
  rfl

theorem art6_institutions_catalogue_negated_iff (f : InstitutionsCatalogueFacts) :
    art6InstitutionsCatalogue.expected f = .negated ↔
      f.nationalDepartmentAppliesCatalogueManagementToInspectionInstitutions = .negated := by
  unfold art6InstitutionsCatalogue
  rfl

theorem art6_institutions_catalogue_edges :
    art6InstitutionsCatalogue.expected ⟨.established⟩ = .established ∧
    art6InstitutionsCatalogue.expected ⟨.negated⟩ = .negated ∧
    art6InstitutionsCatalogue.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art6MandatoryInspectionDefinition.reading.source.provision.article.base,
        art6MandatoryInspectionDefinition.reading.source.provision.paragraph),
     (art6Procedures.reading.source.provision.article.base,
        art6Procedures.reading.source.provision.paragraph),
     (art6ResultsAdoption.reading.source.provision.article.base,
        art6ResultsAdoption.reading.source.provision.paragraph),
     (art6InstitutionsCatalogue.reading.source.provision.article.base,
        art6InstitutionsCatalogue.reading.source.provision.paragraph)] =
      [(6, "1"), (6, "2"), (6, "3"), (6, "3")] := rfl

end CnLaw.Semantics.Economic.ImportExportInspection.ConformityAssessmentAndResults
