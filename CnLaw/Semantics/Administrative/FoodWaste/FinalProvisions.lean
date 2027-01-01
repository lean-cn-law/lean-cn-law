import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国反食品浪费法》第二十四条至第二十七条、第三十一条、第三十二条：厨余垃圾减量、营养与支持、举报、地方办法与施行

现行《中华人民共和国反食品浪费法》（`cn_04_074`，2021-04-29 通过并施行）本批次覆盖：
- 第二十四条：产生厨余垃圾的单位、家庭和个人依法履行厨余垃圾源头减量义务；
- 第二十五条：国家组织营养状况监测、营养知识普及，引导科学饮食习惯，减少不健康饮食引起疾病风险；
- 第二十六条：县级以上政府支持防止食品浪费科研技术开发、政府采购有利于防止浪费、国家实行有利于防止浪费的税收政策（三款）；
- 第二十七条：任何单位和个人发现食品浪费有权举报，接到举报的部门和机关及时依法处理；
- 第三十一条：省级或设区的市、自治州制定本地方反食品浪费具体办法；
- 第三十二条：本法自公布之日起施行（公布日 2021-04-29，按 `Ymd` 精确日期刻画）。

本模块不认定立法缺陷；厨余垃圾减量、营养监测、采购税收、举报处理及地方办法的具体认定，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.FoodWaste.FinalProvisions

open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_model] structure Art24Facts where
  /-- 产生厨余垃圾的单位、家庭和个人。 -/
  generatesKitchenWaste : FactStatus
  /-- 依法履行厨余垃圾源头减量义务。 -/
  fulfillsKitchenWasteSourceReductionObligationAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art24 :
    LegalModel (Art24Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 24 "1"
       "产生厨余垃圾的单位、家庭和个人应当依法履行厨余垃圾源头减量义务。"
     methods := [.literal]
     conclusion := "产生厨余垃圾的单位、家庭和个人须依法履行厨余垃圾源头减量义务；不产生厨余垃圾视为未触发。"
     scopeNote := "只核第24条产生厨余垃圾主体的源头减量义务：产生厨余垃圾、主体范围及依法履行义务的认定由外部事实或有权解释核定。"
     externalFacts := ["是否产生厨余垃圾", "是否依法履行厨余垃圾源头减量义务"] },
   fun f =>
     f.generatesKitchenWaste.not.or
       f.fulfillsKitchenWasteSourceReductionObligationAccordingToLaw⟩

theorem art24_iff (f : Art24Facts) :
    art24.expected f = .established ↔
      (f.generatesKitchenWaste = .negated ∨
        f.fulfillsKitchenWasteSourceReductionObligationAccordingToLaw = .established) := by
  unfold art24
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art24_negated_iff (f : Art24Facts) :
    art24.expected f = .negated ↔
      (f.generatesKitchenWaste = .established ∧
        f.fulfillsKitchenWasteSourceReductionObligationAccordingToLaw = .negated) := by
  unfold art24
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art24_edges :
    art24.expected ⟨.negated, .negated⟩ = .established ∧
    art24.expected ⟨.established, .established⟩ = .established ∧
    art24.expected ⟨.established, .negated⟩ = .negated ∧
    art24.expected ⟨.undetermined, .established⟩ = .established ∧
    art24.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Art25Facts where
  organizesNutritionStatusMonitoring : FactStatus
  popularizesNutritionKnowledge : FactStatus
  guidesCitizensToFormScientificDietaryHabits : FactStatus
  reducesDiseaseRiskCausedByUnhealthyDiet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art25 :
    LegalModel (Art25Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 25 "1"
       "国家组织开展营养状况监测、营养知识普及，引导公民形成科学的饮食习惯，减少不健康饮食引起的疾病风险。"
     methods := [.literal]
     conclusion := "第25条四项任务全部成立的，第25条要求成立；任一项不成立的不成立。"
     scopeNote := "只核第25条营养监测、知识普及、科学饮食习惯及减少疾病风险：具体认定由外部事实或有权解释核定。"
     externalFacts := ["是否组织开展营养状况监测", "是否开展营养知识普及", "是否引导公民形成科学的饮食习惯", "是否减少不健康饮食引起的疾病风险"] },
   fun f =>
     (f.organizesNutritionStatusMonitoring.and
        f.popularizesNutritionKnowledge).and
        (f.guidesCitizensToFormScientificDietaryHabits.and
          f.reducesDiseaseRiskCausedByUnhealthyDiet)⟩

theorem art25_iff (f : Art25Facts) :
    art25.expected f = .established ↔
      (f.organizesNutritionStatusMonitoring = .established ∧
        f.popularizesNutritionKnowledge = .established ∧
        f.guidesCitizensToFormScientificDietaryHabits = .established ∧
        f.reducesDiseaseRiskCausedByUnhealthyDiet = .established) := by
  unfold art25
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art25_negated_iff (f : Art25Facts) :
    art25.expected f = .negated ↔
      (f.organizesNutritionStatusMonitoring = .negated ∨
        f.popularizesNutritionKnowledge = .negated ∨
        f.guidesCitizensToFormScientificDietaryHabits = .negated ∨
        f.reducesDiseaseRiskCausedByUnhealthyDiet = .negated) := by
  unfold art25
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art25_edges :
    art25.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art25.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art25.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art25.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art25.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art25.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art26SupportFacts where
  countyLevelAndAboveGovernmentsTakeMeasures : FactStatus
  supportsScientificResearchAndTechnologicalDevelopmentForPreventingFoodWaste : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art26Support :
    LegalModel (Art26SupportFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 26 "1"
       "县级以上人民政府应当采取措施，对防止食品浪费的科学研究、技术开发等活动予以支持。"
     methods := [.literal]
     conclusion := "县级以上人民政府采取措施 ∧ 对防止食品浪费科研技术开发予以支持 两项均成立 → 第26条第1款要求成立。"
     scopeNote := "只核第26条第1款县级以上政府支持防止食品浪费科研技术开发：具体认定由外部事实或有权解释核定。"
     externalFacts := ["县级以上人民政府是否采取措施", "是否对防止食品浪费的科学研究、技术开发等活动予以支持"] },
   fun f =>
     f.countyLevelAndAboveGovernmentsTakeMeasures.and
       f.supportsScientificResearchAndTechnologicalDevelopmentForPreventingFoodWaste⟩

theorem art26_support_iff (f : Art26SupportFacts) :
    art26Support.expected f = .established ↔
      (f.countyLevelAndAboveGovernmentsTakeMeasures = .established ∧
        f.supportsScientificResearchAndTechnologicalDevelopmentForPreventingFoodWaste = .established) := by
  unfold art26Support
  simp only [FactStatus.and_eq_established_iff]

theorem art26_support_negated_iff (f : Art26SupportFacts) :
    art26Support.expected f = .negated ↔
      (f.countyLevelAndAboveGovernmentsTakeMeasures = .negated ∨
        f.supportsScientificResearchAndTechnologicalDevelopmentForPreventingFoodWaste = .negated) := by
  unfold art26Support
  simp only [FactStatus.and_eq_negated_iff]

theorem art26_support_edges :
    art26Support.expected ⟨.established, .established⟩ = .established ∧
    art26Support.expected ⟨.negated, .established⟩ = .negated ∧
    art26Support.expected ⟨.established, .negated⟩ = .negated ∧
    art26Support.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art26ProcurementFacts where
  governmentProcurementOfGoodsAndServices : FactStatus
  procurementIsConduciveToPreventingFoodWaste : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art26Procurement :
    LegalModel (Art26ProcurementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 26 "2"
       "政府采购有关商品和服务，应当有利于防止食品浪费。"
     methods := [.literal]
     conclusion := "政府采购商品服务 ∧ 有利于防止食品浪费 两项均成立 → 第26条第2款要求成立。"
     scopeNote := "只核第26条第2款政府采购导向：采购商品服务及有利于防止食品浪费的认定由外部事实或有权解释核定。"
     externalFacts := ["是否政府采购有关商品和服务", "采购是否有利于防止食品浪费"] },
   fun f =>
     f.governmentProcurementOfGoodsAndServices.and
       f.procurementIsConduciveToPreventingFoodWaste⟩

theorem art26_procurement_iff (f : Art26ProcurementFacts) :
    art26Procurement.expected f = .established ↔
      (f.governmentProcurementOfGoodsAndServices = .established ∧
        f.procurementIsConduciveToPreventingFoodWaste = .established) := by
  unfold art26Procurement
  simp only [FactStatus.and_eq_established_iff]

theorem art26_procurement_negated_iff (f : Art26ProcurementFacts) :
    art26Procurement.expected f = .negated ↔
      (f.governmentProcurementOfGoodsAndServices = .negated ∨
        f.procurementIsConduciveToPreventingFoodWaste = .negated) := by
  unfold art26Procurement
  simp only [FactStatus.and_eq_negated_iff]

theorem art26_procurement_edges :
    art26Procurement.expected ⟨.established, .established⟩ = .established ∧
    art26Procurement.expected ⟨.negated, .established⟩ = .negated ∧
    art26Procurement.expected ⟨.established, .negated⟩ = .negated ∧
    art26Procurement.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art26TaxFacts where
  stateImplementsTaxPolicies : FactStatus
  taxPoliciesAreConduciveToPreventingFoodWaste : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art26Tax :
    LegalModel (Art26TaxFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 26 "3"
       "国家实行有利于防止食品浪费的税收政策。"
     methods := [.literal]
     conclusion := "国家实行税收政策 ∧ 税收政策有利于防止食品浪费 两项均成立 → 第26条第3款要求成立。"
     scopeNote := "只核第26条第3款有利于防止食品浪费的税收政策：税收政策内容及具体工具由外部事实或有权解释核定。"
     externalFacts := ["国家是否实行税收政策", "税收政策是否有利于防止食品浪费"] },
   fun f =>
     f.stateImplementsTaxPolicies.and
       f.taxPoliciesAreConduciveToPreventingFoodWaste⟩

theorem art26_tax_iff (f : Art26TaxFacts) :
    art26Tax.expected f = .established ↔
      (f.stateImplementsTaxPolicies = .established ∧
        f.taxPoliciesAreConduciveToPreventingFoodWaste = .established) := by
  unfold art26Tax
  simp only [FactStatus.and_eq_established_iff]

theorem art26_tax_negated_iff (f : Art26TaxFacts) :
    art26Tax.expected f = .negated ↔
      (f.stateImplementsTaxPolicies = .negated ∨
        f.taxPoliciesAreConduciveToPreventingFoodWaste = .negated) := by
  unfold art26Tax
  simp only [FactStatus.and_eq_negated_iff]

theorem art26_tax_edges :
    art26Tax.expected ⟨.established, .established⟩ = .established ∧
    art26Tax.expected ⟨.negated, .established⟩ = .negated ∧
    art26Tax.expected ⟨.established, .negated⟩ = .negated ∧
    art26Tax.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art27Facts where
  anyUnitOrIndividualFindingFoodWasteByFoodOperatorsHasRightToReport : FactStatus
  departmentsAndOrgansReceivingReportsTimelyHandleAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art27 :
    LegalModel (Art27Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 27 "1"
       "任何单位和个人发现食品生产经营者等有食品浪费行为的，有权向有关部门和机关举报。接到举报的部门和机关应当及时依法处理。"
     methods := [.literal]
     conclusion := "任何单位和个人发现食品浪费有权举报 ∧ 接到举报的部门和机关及时依法处理 → 第27条要求成立。"
     scopeNote := "只核第27条举报权利与举报处理：发现食品浪费、举报权利及接到举报部门及时依法处理的认定由外部事实或有权解释核定；“有关部门和机关”范围由有权解释核定。"
     externalFacts := ["是否发现食品生产经营者等有食品浪费行为", "是否及时依法处理举报"] },
   fun f =>
     f.anyUnitOrIndividualFindingFoodWasteByFoodOperatorsHasRightToReport.and
       f.departmentsAndOrgansReceivingReportsTimelyHandleAccordingToLaw⟩

theorem art27_iff (f : Art27Facts) :
    art27.expected f = .established ↔
      (f.anyUnitOrIndividualFindingFoodWasteByFoodOperatorsHasRightToReport = .established ∧
        f.departmentsAndOrgansReceivingReportsTimelyHandleAccordingToLaw = .established) := by
  unfold art27
  simp only [FactStatus.and_eq_established_iff]

theorem art27_negated_iff (f : Art27Facts) :
    art27.expected f = .negated ↔
      (f.anyUnitOrIndividualFindingFoodWasteByFoodOperatorsHasRightToReport = .negated ∨
        f.departmentsAndOrgansReceivingReportsTimelyHandleAccordingToLaw = .negated) := by
  unfold art27
  simp only [FactStatus.and_eq_negated_iff]

theorem art27_edges :
    art27.expected ⟨.established, .established⟩ = .established ∧
    art27.expected ⟨.negated, .established⟩ = .negated ∧
    art27.expected ⟨.established, .negated⟩ = .negated ∧
    art27.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art31Facts where
  basedOnSpecificCircumstancesAndActualNeeds : FactStatus
  formulatesLocalSpecificMeasuresForAntiFoodWaste : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art31 :
    LegalModel (Art31Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 31 "1"
       "省、自治区、直辖市或者设区的市、自治州根据具体情况和实际需要，制定本地方反食品浪费的具体办法。"
     methods := [.literal]
     conclusion := "根据具体情况和实际需要 ∧ 制定本地方反食品浪费具体办法 两项均成立 → 第31条要求成立。"
     scopeNote := "只核第31条地方具体办法：省/自治区/直辖市或设区的市/自治州制定权限及具体办法认定由外部事实或有权解释核定。"
     externalFacts := ["是否根据具体情况和实际需要", "是否制定本地方反食品浪费具体办法"] },
   fun f =>
     f.basedOnSpecificCircumstancesAndActualNeeds.and
       f.formulatesLocalSpecificMeasuresForAntiFoodWaste⟩

theorem art31_iff (f : Art31Facts) :
    art31.expected f = .established ↔
      (f.basedOnSpecificCircumstancesAndActualNeeds = .established ∧
        f.formulatesLocalSpecificMeasuresForAntiFoodWaste = .established) := by
  unfold art31
  simp only [FactStatus.and_eq_established_iff]

theorem art31_negated_iff (f : Art31Facts) :
    art31.expected f = .negated ↔
      (f.basedOnSpecificCircumstancesAndActualNeeds = .negated ∨
        f.formulatesLocalSpecificMeasuresForAntiFoodWaste = .negated) := by
  unfold art31
  simp only [FactStatus.and_eq_negated_iff]

theorem art31_edges :
    art31.expected ⟨.established, .established⟩ = .established ∧
    art31.expected ⟨.negated, .established⟩ = .negated ∧
    art31.expected ⟨.established, .negated⟩ = .negated ∧
    art31.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art32Facts where
  /-- 待核验的公历日期。 -/
  effectiveDate : Ymd
  deriving DecidableEq, Repr

@[legal_model] def art32 :
    LegalModel (Art32Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 32 "1"
       "本法自公布之日起施行。"
     methods := [.literal]
     conclusion := "合法公历日期达到公布日 2021-04-29（含当日）的，第32条施行事实成立；早于该日为未施行；非法日期为未定。"
     scopeNote := "只核第32条自公布之日起施行：公布日为 2021-04-29（元数据/发布信息），公历日期合法性、施行起点及个案适用由外部事实或有权解释核定。"
     externalFacts := ["待核验公历日期是否合法且是否达到公布日 2021-04-29"] },
   fun f =>
     if !f.effectiveDate.valid then .undetermined
     else FactStatus.ofBool (({ year := 2021, month := 4, day := 29 } : Ymd).le f.effectiveDate)⟩

theorem art32_iff (f : Art32Facts) :
    art32.expected f = .established ↔
      f.effectiveDate.valid = true ∧
      ({ year := 2021, month := 4, day := 29 } : Ymd).le f.effectiveDate = true := by
  rcases f with ⟨d⟩
  unfold art32
  cases hv : d.valid <;> simp [FactStatus.ofBool_eq_established_iff, hv]

theorem art32_negated_iff (f : Art32Facts) :
    art32.expected f = .negated ↔
      f.effectiveDate.valid = true ∧
      ({ year := 2021, month := 4, day := 29 } : Ymd).le f.effectiveDate = false := by
  rcases f with ⟨d⟩
  unfold art32
  cases hv : d.valid <;> simp [FactStatus.ofBool_eq_negated_iff, hv]

theorem art32_edges :
    art32.expected ⟨{ year := 2021, month := 4, day := 28 }⟩ = .negated ∧
    art32.expected ⟨{ year := 2021, month := 4, day := 29 }⟩ = .established ∧
    art32.expected ⟨{ year := 2021, month := 4, day := 30 }⟩ = .established ∧
    art32.expected ⟨{ year := 2021, month := 1, day := 1 }⟩ = .negated ∧
    art32.expected ⟨{ year := 2022, month := 4, day := 29 }⟩ = .established ∧
    art32.expected ⟨{ year := 2021, month := 13, day := 1 }⟩ = .undetermined ∧
    art32.expected ⟨{ year := 2021, month := 2, day := 29 }⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art24.reading.source.provision.article.base, art24.reading.source.provision.paragraph),
     (art25.reading.source.provision.article.base, art25.reading.source.provision.paragraph),
     (art26Support.reading.source.provision.article.base, art26Support.reading.source.provision.paragraph),
     (art26Procurement.reading.source.provision.article.base, art26Procurement.reading.source.provision.paragraph),
     (art26Tax.reading.source.provision.article.base, art26Tax.reading.source.provision.paragraph),
     (art27.reading.source.provision.article.base, art27.reading.source.provision.paragraph),
     (art31.reading.source.provision.article.base, art31.reading.source.provision.paragraph),
     (art32.reading.source.provision.article.base, art32.reading.source.provision.paragraph)] =
      [(24, "1"), (25, "1"), (26, "1"), (26, "2"), (26, "3"), (27, "1"), (31, "1"), (32, "1")] := rfl

end CnLaw.Semantics.FoodWaste.FinalProvisions
