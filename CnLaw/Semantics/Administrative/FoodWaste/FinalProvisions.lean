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
  aimsToReduceDiseaseRiskFromUnhealthyDiet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art25 :
    LegalModel (Art25Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 25 "1"
       "国家组织开展营养状况监测、营养知识普及，引导公民形成科学的饮食习惯，减少不健康饮食引起的疾病风险。"
     methods := [.literal, .purposive]
     conclusion := "分别核对营养监测、知识普及、饮食引导和降低疾病风险的目标。四项均具备时，本条所列内容齐备。"
     scopeNote := "核对国家组织的工作内容。将风险降低作为引导目标，不要求证明实际疾病发生率已经下降。"
     externalFacts := ["是否组织开展营养状况监测", "是否开展营养知识普及", "是否引导公民形成科学的饮食习惯", "是否以降低不健康饮食引起的疾病风险为目标"] },
   fun f =>
     (f.organizesNutritionStatusMonitoring.and
        f.popularizesNutritionKnowledge).and
        (f.guidesCitizensToFormScientificDietaryHabits.and
          f.aimsToReduceDiseaseRiskFromUnhealthyDiet)⟩

theorem art25_iff (f : Art25Facts) :
    art25.expected f = .established ↔
      (f.organizesNutritionStatusMonitoring = .established ∧
        f.popularizesNutritionKnowledge = .established ∧
        f.guidesCitizensToFormScientificDietaryHabits = .established ∧
        f.aimsToReduceDiseaseRiskFromUnhealthyDiet = .established) := by
  unfold art25
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art25_negated_iff (f : Art25Facts) :
    art25.expected f = .negated ↔
      (f.organizesNutritionStatusMonitoring = .negated ∨
        f.popularizesNutritionKnowledge = .negated ∨
        f.guidesCitizensToFormScientificDietaryHabits = .negated ∨
        f.aimsToReduceDiseaseRiskFromUnhealthyDiet = .negated) := by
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
  /-- 本次是否属于政府采购有关商品和服务的情形。 -/
  governmentProcurementOfGoodsAndServices : FactStatus
  /-- 该采购是否有利于防止食品浪费。 -/
  procurementIsConduciveToPreventingFoodWaste : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art26Procurement :
    LegalModel (Art26ProcurementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 26 "2"
       "政府采购有关商品和服务，应当有利于防止食品浪费。"
     methods := [.literal]
     conclusion := "政府采购有关商品和服务时，采购应当有利于防止食品浪费。仅在属于该类采购且确定不符合这一要求时，条件式才被否定。"
     scopeNote := "未发生本款所指的政府采购时，条件式成立仅表示义务未触发，不证明存在政府采购或已取得减量成效。"
     externalFacts := ["本次是否属于政府采购有关商品和服务", "该次采购是否有利于防止食品浪费"] },
   fun f => (f.governmentProcurementOfGoodsAndServices.not).or f.procurementIsConduciveToPreventingFoodWaste⟩

theorem art26_procurement_iff (f : Art26ProcurementFacts) :
    art26Procurement.expected f = .established ↔
      f.governmentProcurementOfGoodsAndServices = .negated ∨
      f.procurementIsConduciveToPreventingFoodWaste = .established := by
  unfold art26Procurement
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art26_procurement_negated_iff (f : Art26ProcurementFacts) :
    art26Procurement.expected f = .negated ↔
      f.governmentProcurementOfGoodsAndServices = .established ∧
      f.procurementIsConduciveToPreventingFoodWaste = .negated := by
  unfold art26Procurement
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art26_procurement_edges :
    art26Procurement.expected ⟨.established, .established⟩ = .established ∧
    art26Procurement.expected ⟨.established, .negated⟩ = .negated ∧
    art26Procurement.expected ⟨.established, .undetermined⟩ = .undetermined ∧
    art26Procurement.expected ⟨.negated, .established⟩ = .established ∧
    art26Procurement.expected ⟨.negated, .negated⟩ = .established ∧
    art26Procurement.expected ⟨.negated, .undetermined⟩ = .established ∧
    art26Procurement.expected ⟨.undetermined, .established⟩ = .established ∧
    art26Procurement.expected ⟨.undetermined, .negated⟩ = .undetermined ∧
    art26Procurement.expected ⟨.undetermined, .undetermined⟩ = .undetermined := by decide

/-- 非本款政府采购时，不论有利性证据如何，均未触发该项义务。 -/
theorem art26_procurement_outside (benefit : FactStatus) :
    art26Procurement.expected ⟨.negated, benefit⟩ = .established := by
  exact (art26_procurement_iff _).mpr (Or.inl rfl)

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

@[legal_model] structure ReportRightFacts where
  /-- 单位或个人发现食品生产经营者等有食品浪费行为。 -/
  discoversFoodWasteByFoodOperatorsOrOthers : FactStatus
  /-- 拟向有关部门或机关举报。 -/
  proposedRecipientIsRelevantDepartmentOrOrgan : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art27ReportRight :
    LegalModel (ReportRightFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 27 "1"
       "任何单位和个人发现食品生产经营者等有食品浪费行为的，有权向有关部门和机关举报。接到举报的部门和机关应当及时依法处理。"
     methods := [.literal]
     conclusion := "单位或个人发现食品生产经营者等有食品浪费行为，可以向有关部门和机关举报。"
     scopeNote := "核对拟举报事项是否属于本条授权范围。无须实际举报、接报或处理，不推断其他举报途径。"
     externalFacts := ["发现食品生产经营者等有食品浪费行为", "拟受理方是否为有关部门或机关"] },
   fun f => f.discoversFoodWasteByFoodOperatorsOrOthers.and f.proposedRecipientIsRelevantDepartmentOrOrgan⟩

theorem art27_report_right_iff (f : ReportRightFacts) :
    art27ReportRight.expected f = .established ↔
      f.discoversFoodWasteByFoodOperatorsOrOthers = .established ∧
      f.proposedRecipientIsRelevantDepartmentOrOrgan = .established := by
  unfold art27ReportRight
  simp only [FactStatus.and_eq_established_iff]

theorem art27_report_right_negated_iff (f : ReportRightFacts) :
    art27ReportRight.expected f = .negated ↔
      f.discoversFoodWasteByFoodOperatorsOrOthers = .negated ∨
      f.proposedRecipientIsRelevantDepartmentOrOrgan = .negated := by
  unfold art27ReportRight
  simp only [FactStatus.and_eq_negated_iff]

theorem art27_report_right_edges :
    art27ReportRight.expected ⟨.established, .established⟩ = .established ∧
    art27ReportRight.expected ⟨.established, .negated⟩ = .negated ∧
    art27ReportRight.expected ⟨.established, .undetermined⟩ = .undetermined ∧
    art27ReportRight.expected ⟨.negated, .established⟩ = .negated ∧
    art27ReportRight.expected ⟨.negated, .negated⟩ = .negated ∧
    art27ReportRight.expected ⟨.negated, .undetermined⟩ = .negated ∧
    art27ReportRight.expected ⟨.undetermined, .established⟩ = .undetermined ∧
    art27ReportRight.expected ⟨.undetermined, .negated⟩ = .negated ∧
    art27ReportRight.expected ⟨.undetermined, .undetermined⟩ = .undetermined := by decide

@[legal_model] structure Art27Facts where
  /-- 被核对的部门或机关已接到本条所指举报。 -/
  departmentOrOrganReceivedReport : FactStatus
  /-- 已及时处理本次举报。 -/
  handledPromptly : FactStatus
  /-- 已依法处理本次举报。 -/
  handledAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art27 :
    LegalModel (Art27Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 27 "1"
       "任何单位和个人发现食品生产经营者等有食品浪费行为的，有权向有关部门和机关举报。接到举报的部门和机关应当及时依法处理。"
     methods := [.literal]
     conclusion := "接到举报的部门和机关应当及时且依法处理。"
     scopeNote := "仅在接到本条举报时触发处理义务。未接到举报不会否定举报权。处理是否及时、是否依法由外部事实核定。"
     externalFacts := ["接到举报", "及时处理", "依法处理"] },
   fun f => (f.departmentOrOrganReceivedReport.not).or (f.handledPromptly.and f.handledAccordingToLaw)⟩

theorem art27_iff (f : Art27Facts) :
    art27.expected f = .established ↔
      f.departmentOrOrganReceivedReport = .negated ∨
      (f.handledPromptly = .established ∧ f.handledAccordingToLaw = .established) := by
  unfold art27
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff, FactStatus.and_eq_established_iff]

theorem art27_negated_iff (f : Art27Facts) :
    art27.expected f = .negated ↔
      f.departmentOrOrganReceivedReport = .established ∧
      (f.handledPromptly = .negated ∨ f.handledAccordingToLaw = .negated) := by
  unfold art27
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff, FactStatus.and_eq_negated_iff]

theorem art27_edges :
    art27.expected ⟨.established, .established, .established⟩ = .established ∧
    art27.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art27.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art27.expected ⟨.established, .established, .undetermined⟩ = .undetermined ∧
    art27.expected ⟨.established, .negated, .undetermined⟩ = .negated ∧
    art27.expected ⟨.negated, .negated, .negated⟩ = .established ∧
    art27.expected ⟨.negated, .undetermined, .undetermined⟩ = .established ∧
    art27.expected ⟨.undetermined, .established, .established⟩ = .established ∧
    art27.expected ⟨.undetermined, .established, .negated⟩ = .undetermined ∧
    art27.expected ⟨.undetermined, .undetermined, .undetermined⟩ = .undetermined := by decide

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
     scopeNote := "只核第32条自公布之日起施行：公布日为 2021-04-29（主席令第七十八号），公历日期合法性、施行起点及个案适用由外部事实或有权解释核定。"
     externalFacts := ["待核验日期的年、月、日"] },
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

example :
    [art24.reading.source,
     art25.reading.source,
     art26Support.reading.source,
     art26Procurement.reading.source,
     art26Tax.reading.source,
     art27ReportRight.reading.source,
     art27.reading.source,
     art31.reading.source,
     art32.reading.source].map
      (fun r => (r.provision.article.base, r.provision.paragraph)) =
    [(24, "1"), (25, "1"), (26, "1"), (26, "2"), (26, "3"), (27, "1"), (27, "1"), (31, "1"), (32, "1")] := rfl

end CnLaw.Semantics.FoodWaste.FinalProvisions
