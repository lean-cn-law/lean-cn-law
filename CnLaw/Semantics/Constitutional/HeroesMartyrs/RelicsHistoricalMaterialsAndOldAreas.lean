import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国英雄烈士保护法》第十六条：遗物史料收集保护陈列与研究编纂宣传及革命老区资源

现行《中华人民共和国英雄烈士保护法》（`cn_02_045`，2018-04-27 通过，2018-05-01 施行）第十六条：

各级人民政府、军队有关部门应当加强对英雄烈士遗物、史料的收集、保护和陈列展示工作，组织开展英雄烈士史料的研究、编纂和宣传工作。

国家鼓励和支持革命老区发挥当地资源优势，开展英雄烈士事迹和精神的研究、宣传和教育工作。

本模块分款核验第16条：
- 第1款：加强遗物史料收集保护陈列展示 ∧ 组织研究编纂宣传 → 第1款要求成立。
- 第2款：鼓励支持革命老区发挥当地资源优势 ∧ 开展事迹精神研究宣传教育 → 第2款要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.HeroesMartyrs.RelicsHistoricalMaterialsAndOldAreas

open CnLaw CnLaw.Organization

@[legal_model] structure RelicsAndMaterialsFacts where
  /-- 各级人民政府、军队有关部门加强对英雄烈士遗物、史料的收集、保护和陈列展示工作。 -/
  strengthensCollectionProtectionAndDisplayOfRelicsAndHistoricalMaterials : FactStatus
  /-- 组织开展英雄烈士史料的研究、编纂和宣传工作。 -/
  organizesResearchCompilationAndPublicityOfHistoricalMaterials : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art16RelicsAndMaterials :
    LegalModel (RelicsAndMaterialsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-04-27"⟩ 16 "1"
       "各级人民政府、军队有关部门应当加强对英雄烈士遗物、史料的收集、保护和陈列展示工作，组织开展英雄烈士史料的研究、编纂和宣传工作。"
     methods := [.literal]
     conclusion := "加强遗物史料收集保护陈列展示 ∧ 组织研究编纂宣传的，第16条第1款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第16条第1款两要件：遗物史料收集保护陈列展示及研究编纂宣传的认定由外部事实或有权解释核定。"
     externalFacts := ["各级人民政府、军队有关部门是否加强对英雄烈士遗物、史料的收集、保护和陈列展示工作", "是否组织开展英雄烈士史料的研究、编纂和宣传工作"] },
   fun f =>
     f.strengthensCollectionProtectionAndDisplayOfRelicsAndHistoricalMaterials.and
       f.organizesResearchCompilationAndPublicityOfHistoricalMaterials⟩

theorem art16_relics_and_materials_iff (f : RelicsAndMaterialsFacts) :
    art16RelicsAndMaterials.expected f = .established ↔
      (f.strengthensCollectionProtectionAndDisplayOfRelicsAndHistoricalMaterials = .established ∧
        f.organizesResearchCompilationAndPublicityOfHistoricalMaterials = .established) := by
  unfold art16RelicsAndMaterials
  simp only [FactStatus.and_eq_established_iff]

theorem art16_relics_and_materials_negated_iff (f : RelicsAndMaterialsFacts) :
    art16RelicsAndMaterials.expected f = .negated ↔
      (f.strengthensCollectionProtectionAndDisplayOfRelicsAndHistoricalMaterials = .negated ∨
        f.organizesResearchCompilationAndPublicityOfHistoricalMaterials = .negated) := by
  unfold art16RelicsAndMaterials
  simp only [FactStatus.and_eq_negated_iff]

theorem art16_relics_and_materials_edges :
    art16RelicsAndMaterials.expected ⟨.established, .established⟩ = .established ∧
    art16RelicsAndMaterials.expected ⟨.negated, .established⟩ = .negated ∧
    art16RelicsAndMaterials.expected ⟨.established, .negated⟩ = .negated ∧
    art16RelicsAndMaterials.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure OldRevolutionaryAreaFacts where
  /-- 国家鼓励和支持革命老区发挥当地资源优势。 -/
  stateEncouragesOldRevolutionaryAreasToUseLocalResourceAdvantages : FactStatus
  /-- 开展英雄烈士事迹和精神的研究、宣传和教育工作。 -/
  conductsResearchPublicityAndEducationOnDeedsAndSpirit : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art16OldRevolutionaryArea :
    LegalModel (OldRevolutionaryAreaFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-04-27"⟩ 16 "2"
       "国家鼓励和支持革命老区发挥当地资源优势，开展英雄烈士事迹和精神的研究、宣传和教育工作。"
     methods := [.literal]
     conclusion := "鼓励支持老区发挥资源优势 ∧ 开展事迹精神研究宣传教育的，第16条第2款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第16条第2款两要件：鼓励支持革命老区发挥资源优势及开展研究宣传教育的认定由外部事实或有权解释核定。"
     externalFacts := ["国家是否鼓励和支持革命老区发挥当地资源优势", "是否开展英雄烈士事迹和精神的研究、宣传和教育工作"] },
   fun f =>
     f.stateEncouragesOldRevolutionaryAreasToUseLocalResourceAdvantages.and
       f.conductsResearchPublicityAndEducationOnDeedsAndSpirit⟩

theorem art16_old_revolutionary_area_iff (f : OldRevolutionaryAreaFacts) :
    art16OldRevolutionaryArea.expected f = .established ↔
      (f.stateEncouragesOldRevolutionaryAreasToUseLocalResourceAdvantages = .established ∧
        f.conductsResearchPublicityAndEducationOnDeedsAndSpirit = .established) := by
  unfold art16OldRevolutionaryArea
  simp only [FactStatus.and_eq_established_iff]

theorem art16_old_revolutionary_area_negated_iff (f : OldRevolutionaryAreaFacts) :
    art16OldRevolutionaryArea.expected f = .negated ↔
      (f.stateEncouragesOldRevolutionaryAreasToUseLocalResourceAdvantages = .negated ∨
        f.conductsResearchPublicityAndEducationOnDeedsAndSpirit = .negated) := by
  unfold art16OldRevolutionaryArea
  simp only [FactStatus.and_eq_negated_iff]

theorem art16_old_revolutionary_area_edges :
    art16OldRevolutionaryArea.expected ⟨.established, .established⟩ = .established ∧
    art16OldRevolutionaryArea.expected ⟨.negated, .established⟩ = .negated ∧
    art16OldRevolutionaryArea.expected ⟨.established, .negated⟩ = .negated ∧
    art16OldRevolutionaryArea.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art16RelicsAndMaterials.reading.source.provision.article.base,
        art16RelicsAndMaterials.reading.source.provision.paragraph),
     (art16OldRevolutionaryArea.reading.source.provision.article.base,
        art16OldRevolutionaryArea.reading.source.provision.paragraph)] =
      [(16, "1"), (16, "2")] := rfl

end CnLaw.Semantics.Constitutional.HeroesMartyrs.RelicsHistoricalMaterialsAndOldAreas
