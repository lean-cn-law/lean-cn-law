import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国生态环境法典》光污染防治核心规则（第667–673条）

《中华人民共和国生态环境法典》2026-08-15 施行；全国法律目录标识 `cn_07_001`
（`CnLawNational.S.Ecology.S001`）。条文逐字取自仓库锚点
`lexifina/china-law@8cfb75cfc5`（`法律/生态环境法典/第0XXX条.md`）。

本模块建模第667条光污染定义、第669条国土空间规划和相关规划编制的光污染考量义务、
第670条光限值标准制定义务与四类明列产品、第671条照明设施设计安装使用和保养维护义务
与七类明列场所、第672条玻璃幕墙等外表面建筑材料义务、第673条县级以上地方人民政府
分区管理与特殊保护区域控制义务。第668条属于国务院和地方生态环境主管部门以及住房城乡建设、
交通运输等有关部门的监督管理职责配置，本批未将其作为可判定的私人义务或禁令单独建模，
详见双语映射文档。不形式化已废止的单行法对应条文；不涉及开放 PR 已覆盖的第102、106、
107条；也不与同法典大气、水、海洋、土壤、固体废物、噪声、放射性、电磁辐射及化学物质
污染专题重复。

模型口径：所有输入事实使用三值 `FactStatus`（`.established` 证实、`.negated` 否定、
`.undetermined` 未核定），强 Kleene 联结词保持未定。未核定事实不推定为合规，也不推定
为违反。国家规定、标准、光限值、合理性、有效性、“等”字开放列举、特殊保护区域认定
以及机关职权范围均由外部核定，不发明数值光限值、期限或强度阈值。各条“不满足”仅指
本条义务未获满足，不直接等同于行政处罚或其他法律责任成立。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.LightPollution
open CnLaw CnLaw.Organization

/-! ## 共用三值逻辑辅助引理 -/

@[legal_auxiliary "三值逻辑否定为证实的等价变换，供义务不满足与定义条件证明复用"]
private theorem not_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值逻辑否定为否定的等价变换，供义务不满足与定义条件证明复用"]
private theorem not_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

@[legal_auxiliary "三值逻辑合取为否定当且仅当至少一项为否定"]
private theorem and_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑析取为证实当且仅当至少一项为证实"]
private theorem or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑析取为否定当且仅当两项均为否定"]
private theorem or_negated_iff (a b : FactStatus) :
    a.or b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑合取列表为否定当且仅当列表中存在否定项，支撑多项并列义务的缺陷判定"]
private theorem all_negated_iff (xs : List FactStatus) :
    FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated := by
  induction xs with
  | nil => simp [FactStatus.all]
  | cons x xs ih =>
    rw [FactStatus.all, and_negated_iff, ih]
    constructor
    · rintro (hx | ⟨y, hy, hyneg⟩)
      · exact ⟨x, by simp, hx⟩
      · exact ⟨y, by simp [hy], hyneg⟩
    · rintro ⟨y, hy, hyneg⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Or.inl hyneg
      · exact Or.inr ⟨y, hy, hyneg⟩

@[legal_auxiliary "适用前提成立且义务满足状态被否定时，义务不满足成立；未核定保留未定"]
private theorem duty_unsatisfied_established_iff (applies satisfied : FactStatus) :
    (applies.and satisfied.not = .established) ↔
      applies = .established ∧ satisfied = .negated := by
  rw [FactStatus.and_eq_established_iff, not_established_iff]

@[legal_auxiliary "义务不满足为否定当且仅当适用前提被否定或义务已满足"]
private theorem duty_unsatisfied_negated_iff (applies satisfied : FactStatus) :
    (applies.and satisfied.not = .negated) ↔
      applies = .negated ∨ satisfied = .established := by
  rw [and_negated_iff, not_negated_iff]

/-! ## 第667条：光污染的定义 -/

@[legal_model] structure LightPollutionFacts where
  /-- 过度使用人工照明。 -/
  excessiveArtificialLightUse : FactStatus
  /-- 不恰当使用人工照明。 -/
  inappropriateArtificialLightUse : FactStatus
  /-- 不恰当改变日光的照射条件。 -/
  inappropriateSunlightConditionChange : FactStatus
  /-- 造成周围生活环境中人的视觉受到干扰。 -/
  interferesWithVisionInSurroundingLivingEnvironment : FactStatus

@[legal_source] def art667 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 667, "1"⟩
  quotation := "本法所称光污染，是指过度、不恰当使用人工照明或者不恰当改变日光的照射条件，造成周围生活环境中人的视觉受到干扰的现象。"

/-- 第667条光污染定义：人工照明的过度或不恰当使用、或者不恰当地改变日光照射条件，
须造成周围生活环境中人的视觉受到干扰。两类行为路径与干扰结果均须成立；“过度、不恰当”
作为人工照明使用的择一描述，不要求同时具备。 -/
@[legal_model] def lightPollution : LegalModel (LightPollutionFacts → FactStatus) :=
  ⟨{ source := art667
     methods := [.literal]
     conclusion := "光污染须同时具备行为路径与干扰结果：行为路径为过度使用人工照明、不恰当使用人工照明或不恰当改变日光照射条件三者之一；干扰结果为造成周围生活环境中人的视觉受到干扰。"
     scopeNote := "仅判断是否属于本法所称光污染。“过度”“不恰当”“视觉受到干扰”“周围生活环境”均由外部核定；不判断是否超过具体光限值、是否违反第671条或第672条防治义务，也不直接判定行政责任。"
     externalFacts := ["人工照明使用是否过度、是否不恰当，日光照射条件改变是否不恰当，是否在周围生活环境中造成人的视觉干扰。"] },
   fun f =>
     ((f.excessiveArtificialLightUse.or f.inappropriateArtificialLightUse).or
       f.inappropriateSunlightConditionChange).and
       f.interferesWithVisionInSurroundingLivingEnvironment⟩

/-- 第667条的成立与否定边界：任一行为路径与干扰结果同时证实才成立；行为路径全部否定
或干扰结果否定时才否定；任一要件未核定且不存在否定要件时保持未定。 -/
theorem lightPollution_iff (f : LightPollutionFacts) :
    (lightPollution.expected f = .established ↔
      (f.excessiveArtificialLightUse = .established ∨
        f.inappropriateArtificialLightUse = .established ∨
        f.inappropriateSunlightConditionChange = .established) ∧
      f.interferesWithVisionInSurroundingLivingEnvironment = .established) ∧
    (lightPollution.expected f = .negated ↔
      (f.excessiveArtificialLightUse = .negated ∧
        f.inappropriateArtificialLightUse = .negated ∧
        f.inappropriateSunlightConditionChange = .negated) ∨
      f.interferesWithVisionInSurroundingLivingEnvironment = .negated) := by
  constructor
  · simp [lightPollution, FactStatus.and_eq_established_iff, or_established_iff, or_assoc]
  · simp [lightPollution, and_negated_iff, or_negated_iff, and_assoc]

-- 三条行为路径可分别成立；干扰未核定时不成立污染；行为路径全部否定时不成立污染。
example :
    lightPollution.expected ⟨.established, .negated, .negated, .established⟩ = .established ∧
    lightPollution.expected ⟨.negated, .established, .negated, .established⟩ = .established ∧
    lightPollution.expected ⟨.negated, .negated, .established, .established⟩ = .established ∧
    lightPollution.expected ⟨.established, .negated, .negated, .undetermined⟩ = .undetermined ∧
    lightPollution.expected ⟨.undetermined, .negated, .negated, .established⟩ = .undetermined ∧
    lightPollution.expected ⟨.negated, .negated, .negated, .established⟩ = .negated ∧
    lightPollution.expected ⟨.established, .established, .established, .negated⟩ = .negated := by
  unfold lightPollution
  decide

/-! ## 第669条：国土空间规划和相关规划编制中的光污染预防义务 -/

@[legal_model] structure SpatialPlanningFacts where
  /-- 编制主体属于各级人民政府或者其有关部门。 -/
  governmentOrRelevantDepartment : FactStatus
  /-- 正在编制国土空间规划或者相关规划。 -/
  compilingSpatialOrRelatedPlan : FactStatus
  /-- 已充分考虑城乡区域开发、改造和建设项目可能产生的光污染影响。 -/
  fullyConsidersPossibleLightPollutionImpact : FactStatus
  /-- 已统筹规划。 -/
  coordinatedPlanning : FactStatus
  /-- 已合理安排土地用途和建设布局。 -/
  reasonablyArrangesLandUseAndLayout : FactStatus

@[legal_source] def art669 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 669, "1"⟩
  quotation := "各级人民政府及其有关部门编制国土空间规划和相关规划，应当充分考虑城乡区域开发、改造和建设项目可能产生的光污染影响，统筹规划，合理安排土地用途和建设布局，防止、减轻光污染。"

/-- 第669条：规划编制主体应同时满足三项规划预防要求：充分考虑可能产生的光污染影响、
统筹规划、合理安排土地用途和建设布局。“防止、减轻光污染”是上述义务的目的，不另设
已经发生污染的结果要件。 -/
@[legal_model] def spatialPlanningDuty :
    LegalModel (SpatialPlanningFacts → FactStatus × FactStatus) :=
  ⟨{ source := art669
     methods := [.literal]
     conclusion := "各级人民政府及其有关部门编制国土空间规划或相关规划时，应同时充分考虑城乡区域开发、改造和建设项目可能产生的光污染影响、统筹规划、合理安排土地用途和建设布局；三项义务并列。"
     scopeNote := "仅核对第669条规划编制义务；仅在主体属于各级人民政府或其有关部门且正在编制国土空间规划或相关规划时适用。“充分考虑”“统筹规划”“合理安排”及“可能产生的光污染影响”均由外部核定。防止、减轻光污染为义务目的，不以实际已发生第667条光污染为前提；不判断规划审批效力或其他责任。"
     supporting := [⟨art667, .relatedProvision, "第667条界定本法所称光污染，用于识别本条应被充分考虑的可能光污染影响；不把定义直接当作规划违法结论。"⟩]
     assumptions := ["“可能产生的光污染影响”仅作为规划编制应充分考虑的对象，不以已实际发生光污染或超过具体光限值为前提。"]
     externalFacts := ["主体是否属于各级人民政府或其有关部门、是否在编制国土空间规划或相关规划、是否充分考虑可能的光污染影响、是否统筹规划、是否合理安排土地用途和建设布局。"] },
   fun f =>
     let applies := f.governmentOrRelevantDepartment.and f.compilingSpatialOrRelatedPlan
     let satisfied := f.fullyConsidersPossibleLightPollutionImpact.and
       (f.coordinatedPlanning.and f.reasonablyArrangesLandUseAndLayout)
     (applies, applies.and satisfied.not)⟩

/-- 第669条的适用前提与义务不满足的充要条件：主体和规划编制活动同时成立才适用；
任一项规划预防要求被否定即成立不满足；适用前提被否定或三项要求全部满足时不满足为否定；
其余未核定情形保持未定。 -/
theorem spatialPlanningDuty_iff (f : SpatialPlanningFacts) :
    ((spatialPlanningDuty.expected f).1 = .established ↔
      f.governmentOrRelevantDepartment = .established ∧
      f.compilingSpatialOrRelatedPlan = .established) ∧
    ((spatialPlanningDuty.expected f).2 = .established ↔
      f.governmentOrRelevantDepartment = .established ∧
      f.compilingSpatialOrRelatedPlan = .established ∧
      (f.fullyConsidersPossibleLightPollutionImpact = .negated ∨
        f.coordinatedPlanning = .negated ∨
        f.reasonablyArrangesLandUseAndLayout = .negated)) ∧
    ((spatialPlanningDuty.expected f).2 = .negated ↔
      (f.governmentOrRelevantDepartment = .negated ∨
        f.compilingSpatialOrRelatedPlan = .negated) ∨
      (f.fullyConsidersPossibleLightPollutionImpact = .established ∧
        f.coordinatedPlanning = .established ∧
        f.reasonablyArrangesLandUseAndLayout = .established)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [spatialPlanningDuty, FactStatus.and_eq_established_iff, and_negated_iff,
      not_established_iff, not_negated_iff, and_assoc]

-- 未编制规划不触发义务；任一项要求被否定即成立不满足；未核定要求保持未定；
-- 三项要求均已满足时，即使规划适用状态未核定也不存在义务不满足。
example :
    let f1 : SpatialPlanningFacts :=
      ⟨.established, .established, .established, .negated, .established⟩
    let f2 : SpatialPlanningFacts :=
      ⟨.established, .negated, .negated, .negated, .negated⟩
    let f3 : SpatialPlanningFacts :=
      ⟨.established, .established, .established, .undetermined, .established⟩
    let f4 : SpatialPlanningFacts :=
      ⟨.established, .established, .established, .established, .established⟩
    (spatialPlanningDuty.expected f1).2 = .established ∧
    (spatialPlanningDuty.expected f2).2 = .negated ∧
    (spatialPlanningDuty.expected f2).1 = .negated ∧
    (spatialPlanningDuty.expected f3).2 = .undetermined ∧
    (spatialPlanningDuty.expected f4).2 = .negated := by
  decide

/-! ## 第670条：光限值标准制定义务与明列产品 -/

@[legal_model, legal_non_action] inductive LightLimitProduct where
  | lightingProduct
  | outdoorDisplayProduct
  | trafficFillLight
  | buildingGlassAndMaterial
  deriving DecidableEq, Repr

@[legal_source] def art670 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 670, "1"⟩
  quotation := "国务院标准化主管部门会同国务院住房城乡建设、生态环境、交通运输等有关部门根据光污染防治的要求和国家经济、技术条件，对照明产品、户外显示产品、交通补光灯、建筑玻璃和材料等在其技术规范或者产品质量标准中规定合理的光限值。"

@[legal_model] def lightLimitProducts : LegalModel (List LightLimitProduct) :=
  ⟨{ source := art670
     methods := [.literal]
     conclusion := "第670条明列四类应在其技术规范或者产品质量标准中规定光限值的产品或材料：照明产品、户外显示产品、交通补光灯、建筑玻璃和材料。"
     scopeNote := "仅登记四类明列对象；原文末尾“等”为开放列举，其他适用产品由外部事实单独核定，不以四类明列对象封闭全部适用范围。具体光限值数值、技术规范或产品质量标准内容均由外部核定。"
     externalFacts := ["具体产品是否属于四类明列对象之一，以及是否属于“等”字涵盖的其他产品。"] },
   [.lightingProduct, .outdoorDisplayProduct, .trafficFillLight, .buildingGlassAndMaterial]⟩

@[legal_model] def lightLimitProductTerms : LegalModel.EnumerationMapping lightLimitProducts where
  entries := [("照明产品", [.lightingProduct]),
    ("户外显示产品", [.outdoorDisplayProduct]),
    ("交通补光灯", [.trafficFillLight]),
    ("建筑玻璃和材料", [.buildingGlassAndMaterial])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 四类明列产品为第670条明列的完整类别集合；该覆盖不表示“等”字已封闭。 -/
theorem lightLimitProduct_categories_cover (p : LightLimitProduct) :
    p ∈ lightLimitProducts.expected := by
  cases p <;> decide

@[legal_model] structure LightLimitStandardFacts where
  /-- 由国务院标准化主管部门会同国务院住房城乡建设、生态环境、交通运输等有关部门承担本条标准制定职责。 -/
  competentStandardAuthorities : FactStatus
  /-- 产品属于第670条明列四类产品之一。 -/
  productInNamedCategories : FactStatus
  /-- 产品属于“等”字涵盖的其他应规定光限值产品。 -/
  productInOtherOpenCategory : FactStatus
  /-- 已在其技术规范或者产品质量标准中规定光限值。 -/
  limitPrescribedInSpecOrProductStandard : FactStatus
  /-- 所规定的光限值合理。 -/
  limitReasonable : FactStatus

/-- 第670条：对属于明列或开放产品范围的照明产品、户外显示产品、交通补光灯、
建筑玻璃和材料等，有权部门应在其技术规范或者产品质量标准中规定合理的光限值。
“规定光限值”和“合理”两项须同时成立；数值内容由标准外部核定，本模型不设阈值。 -/
@[legal_model] def lightLimitStandardDuty :
    LegalModel (LightLimitStandardFacts → FactStatus × FactStatus) :=
  ⟨{ source := art670
     methods := [.literal]
     conclusion := "承担第670条标准制定职责的国务院有关部门对属于四类明列产品或“等”字开放范围的产品，应当在其技术规范或者产品质量标准中规定合理的光限值；规定光限值与限值合理两项并列。"
     scopeNote := "仅核对标准制定义务是否满足；不判断具体标准效力、标准制定程序、光限值数值几何或环境效果。“合理的光限值”“国家经济、技术条件”“光污染防治的要求”及承担职责的部门组合均由外部核定；本条不明文排除已列四类之外的产品，开放部分由单独事实核定。"
     externalFacts := ["是否由国务院标准化主管部门会同有关部门承担本条标准制定职责、产品是否属于四类明列对象或“等”字开放范围、是否已在技术规范或产品质量标准中规定光限值、所规定限值是否合理。"] },
   fun f =>
     let applies := f.competentStandardAuthorities.and
       (f.productInNamedCategories.or f.productInOtherOpenCategory)
     let satisfied := f.limitPrescribedInSpecOrProductStandard.and f.limitReasonable
     (applies, applies.and satisfied.not)⟩

/-- 第670条的适用前提与义务不满足的充要条件：有权部门与产品范围同时成立才适用；
未规定光限值或所规定限值不合理任一成立即构成不满足；适用前提否定或两项要求均满足时
不满足为否定；未核定情形保持未定。 -/
theorem lightLimitStandardDuty_iff (f : LightLimitStandardFacts) :
    ((lightLimitStandardDuty.expected f).1 = .established ↔
      f.competentStandardAuthorities = .established ∧
      (f.productInNamedCategories = .established ∨
        f.productInOtherOpenCategory = .established)) ∧
    ((lightLimitStandardDuty.expected f).2 = .established ↔
      f.competentStandardAuthorities = .established ∧
      (f.productInNamedCategories = .established ∨
        f.productInOtherOpenCategory = .established) ∧
      (f.limitPrescribedInSpecOrProductStandard = .negated ∨
        f.limitReasonable = .negated)) ∧
    ((lightLimitStandardDuty.expected f).2 = .negated ↔
      (f.competentStandardAuthorities = .negated ∨
        (f.productInNamedCategories = .negated ∧
          f.productInOtherOpenCategory = .negated)) ∨
      (f.limitPrescribedInSpecOrProductStandard = .established ∧
        f.limitReasonable = .established)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [lightLimitStandardDuty, FactStatus.and_eq_established_iff, and_negated_iff,
      or_established_iff, or_negated_iff, not_established_iff, not_negated_iff,
      and_assoc, or_assoc]

-- 产品不在明列类别但落入“等”字开放范围时仍适用；限值合理未核定时保持未定；
-- 只有限值已规定且合理时才不成立义务不满足；限值不合理否定支配其他未核定项。
example :
    let f1 : LightLimitStandardFacts :=
      ⟨.established, .negated, .established, .negated, .established⟩
    let f2 : LightLimitStandardFacts :=
      ⟨.established, .established, .negated, .established, .undetermined⟩
    let f3 : LightLimitStandardFacts :=
      ⟨.established, .established, .negated, .established, .established⟩
    let f4 : LightLimitStandardFacts :=
      ⟨.established, .established, .negated, .established, .negated⟩
    let f5 : LightLimitStandardFacts :=
      ⟨.established, .negated, .negated, .negated, .negated⟩
    (lightLimitStandardDuty.expected f1).1 = .established ∧
    (lightLimitStandardDuty.expected f1).2 = .established ∧
    (lightLimitStandardDuty.expected f2).2 = .undetermined ∧
    (lightLimitStandardDuty.expected f3).2 = .negated ∧
    (lightLimitStandardDuty.expected f4).2 = .established ∧
    (lightLimitStandardDuty.expected f5).2 = .negated := by
  decide

/-! ## 第671条：照明设施设计、安装、使用与保养维护义务 -/

@[legal_model, legal_non_action] inductive LightingVenue where
  | advertisingScreen
  | billboard
  | lightBox
  | mediaFacade
  | road
  | stadium
  | constructionSite
  deriving DecidableEq, Repr

@[legal_source] def art671 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 671, "1"⟩
  quotation := "广告屏、广告牌、灯箱、媒体立面墙、道路、体育场、施工场地等，应当按照国家规定合理设计、安装、使用照明设施，定期保养维护，采取有效措施，防止、减轻光污染。"

@[legal_model] def lightingVenues : LegalModel (List LightingVenue) :=
  ⟨{ source := art671
     methods := [.literal]
     conclusion := "第671条明列七类场所：广告屏、广告牌、灯箱、媒体立面墙、道路、体育场、施工场地。"
     scopeNote := "仅登记七类明列场所；原文末尾“等”为开放列举，其他同类场所由外部事实单独核定，不以七类明列对象封闭全部适用范围。"
     externalFacts := ["具体场所是否属于七类明列对象之一，以及是否属于“等”字涵盖的其他同类场所。"] },
   [.advertisingScreen, .billboard, .lightBox, .mediaFacade, .road, .stadium,
     .constructionSite]⟩

@[legal_model] def lightingVenueTerms : LegalModel.EnumerationMapping lightingVenues where
  entries := [("广告屏", [.advertisingScreen]), ("广告牌", [.billboard]),
    ("灯箱", [.lightBox]), ("媒体立面墙", [.mediaFacade]), ("道路", [.road]),
    ("体育场", [.stadium]), ("施工场地", [.constructionSite])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 七类明列场所为第671条明列的完整类别集合；该覆盖不表示“等”字已封闭。 -/
theorem lightingVenue_categories_cover (v : LightingVenue) :
    v ∈ lightingVenues.expected := by
  cases v <;> decide

@[legal_model] structure LightingSiteFacts where
  /-- 场所属于第671条明列七类场所之一。 -/
  inNamedVenueCategories : FactStatus
  /-- 场所属于“等”字涵盖的其他同类场所。 -/
  inOtherComparableVenue : FactStatus
  /-- 照明设施的设计符合国家规定且合理。 -/
  designMeetsNationalRulesAndReasonable : FactStatus
  /-- 照明设施的安装符合国家规定且合理。 -/
  installationMeetsNationalRulesAndReasonable : FactStatus
  /-- 照明设施的使用符合国家规定且合理。 -/
  useMeetsNationalRulesAndReasonable : FactStatus
  /-- 已定期保养维护照明设施。 -/
  maintainedRegularly : FactStatus
  /-- 已采取有效措施防止、减轻光污染。 -/
  effectivePreventMitigateMeasures : FactStatus

/-- 第671条：广告屏、广告牌、灯箱、媒体立面墙、道路、体育场、施工场地等场所，
应按国家规定合理设计、安装、使用照明设施，定期保养维护，并采取有效措施防止、减轻
光污染。五项要求并列，均须满足。 -/
@[legal_model] def lightingSiteDuty :
    LegalModel (LightingSiteFacts → FactStatus × FactStatus) :=
  ⟨{ source := art671
     methods := [.literal]
     conclusion := "列入明列七类或“等”字开放范围的场所，其照明设施应满足五项并列要求：按国家规定合理设计、按国家规定合理安装、按国家规定合理使用、定期保养维护、采取有效措施防止和减轻光污染。"
     scopeNote := "仅核对第671条对场所照明设施的义务。“按照国家规定合理”分别修饰设计、安装、使用三项，三项分别核定，避免以其中一项代替其他项；“国家规定”“定期”“有效措施”“防止、减轻光污染”及责任主体均由外部规范与事实核定，不设具体光限值、维护周期或措施强度。本条义务不以已实际发生第667条光污染为前提；不直接判断行政处罚。"
     supporting := [
       ⟨art667, .relatedProvision, "第667条界定光污染；第671条“防止、减轻光污染”以该定义的对象为保护目的，但本条义务不另以实际发生光污染为要件。"⟩,
       ⟨art670, .relatedProvision, "第670条要求照明产品等技术规范或产品质量标准规定合理光限值，可作为第671条“国家规定”的外部规范来源之一；具体设计、安装、使用要求仍由外部规范核定。"⟩]
     assumptions := ["“按照国家规定合理设计、安装、使用”按三项并列行为分别记录，不以“合理”或“国家规定”未核定推定已满足。"]
     externalFacts := ["场所是否属于七类明列场所或“等”字开放范围、照明设施设计安装使用是否符合国家规定并合理、是否定期保养维护、是否采取有效措施防止和减轻光污染，以及具体责任主体。"] },
   fun f =>
     let applies := f.inNamedVenueCategories.or f.inOtherComparableVenue
     let satisfied := FactStatus.all [
       f.designMeetsNationalRulesAndReasonable,
       f.installationMeetsNationalRulesAndReasonable,
       f.useMeetsNationalRulesAndReasonable,
       f.maintainedRegularly,
       f.effectivePreventMitigateMeasures]
     (applies, applies.and satisfied.not)⟩

/-- 第671条的适用前提与义务不满足的充要条件：场所属于七类明列对象或“等”字开放范围
即适用；五项并列要求任一项被否定即成立不满足；适用前提被否定或五项全部满足时不满足
为否定；其余未核定情形保持未定。 -/
theorem lightingSiteDuty_iff (f : LightingSiteFacts) :
    ((lightingSiteDuty.expected f).1 = .established ↔
      f.inNamedVenueCategories = .established ∨
        f.inOtherComparableVenue = .established) ∧
    ((lightingSiteDuty.expected f).2 = .established ↔
      (f.inNamedVenueCategories = .established ∨
        f.inOtherComparableVenue = .established) ∧
      (f.designMeetsNationalRulesAndReasonable = .negated ∨
        f.installationMeetsNationalRulesAndReasonable = .negated ∨
        f.useMeetsNationalRulesAndReasonable = .negated ∨
        f.maintainedRegularly = .negated ∨
        f.effectivePreventMitigateMeasures = .negated)) ∧
    ((lightingSiteDuty.expected f).2 = .negated ↔
      (f.inNamedVenueCategories = .negated ∧
        f.inOtherComparableVenue = .negated) ∨
      (f.designMeetsNationalRulesAndReasonable = .established ∧
        f.installationMeetsNationalRulesAndReasonable = .established ∧
        f.useMeetsNationalRulesAndReasonable = .established ∧
        f.maintainedRegularly = .established ∧
        f.effectivePreventMitigateMeasures = .established)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [lightingSiteDuty, FactStatus.all, FactStatus.and_eq_established_iff,
      and_negated_iff, or_established_iff, or_negated_iff, not_established_iff,
      not_negated_iff]

-- 明列场所与“等”字其他场所均适用；任一要求被否定即成立不满足；要求未核定保持未定；
-- 全部满足时不成立不满足；明列与开放范围均被否定时不适用，即使要求均未满足也不成立不满足。
example :
    let f1 : LightingSiteFacts :=
      ⟨.established, .negated, .established, .established, .established,
        .established, .established⟩
    let f2 : LightingSiteFacts :=
      ⟨.negated, .established, .established, .established, .established,
        .negated, .established⟩
    let f3 : LightingSiteFacts :=
      ⟨.established, .negated, .established, .established, .established,
        .undetermined, .established⟩
    let f4 : LightingSiteFacts :=
      ⟨.negated, .negated, .negated, .negated, .negated, .negated, .negated⟩
    let f5 : LightingSiteFacts :=
      ⟨.established, .negated, .established, .negated, .undetermined,
        .established, .negated⟩
    (lightingSiteDuty.expected f1).2 = .negated ∧
    (lightingSiteDuty.expected f2).2 = .established ∧
    (lightingSiteDuty.expected f3).2 = .undetermined ∧
    (lightingSiteDuty.expected f4).2 = .negated ∧
    (lightingSiteDuty.expected f4).1 = .negated ∧
    (lightingSiteDuty.expected f5).2 = .established := by
  decide

/-! ## 第672条：建筑物、构筑物外表面采用玻璃幕墙等建筑材料的义务 -/

@[legal_model] structure ExteriorSurfaceMaterialFacts where
  /-- 建筑物、构筑物外表面采用玻璃幕墙。 -/
  usesGlassCurtainWall : FactStatus
  /-- 建筑物、构筑物外表面采用“等”字涵盖的其他建筑材料。 -/
  usesOtherCoveredMaterial : FactStatus
  /-- 符合国家规定。 -/
  compliesWithNationalRules : FactStatus
  /-- 设计合理。 -/
  designReasonable : FactStatus
  /-- 选材合理。 -/
  materialSelectionReasonable : FactStatus

@[legal_source] def art672 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 672, "1"⟩
  quotation := "建筑物、构筑物外表面采用玻璃幕墙等建筑材料，应当符合国家规定，合理设计和选材，防止、减轻光污染。"

/-- 第672条：建筑物、构筑物外表面采用玻璃幕墙或“等”字涵盖的其他建筑材料的，
应当符合国家规定，合理设计，合理选材；三项要求并列。“防止、减轻光污染”是义务目的，
不另设实际污染结果要件。 -/
@[legal_model] def exteriorSurfaceMaterialDuty :
    LegalModel (ExteriorSurfaceMaterialFacts → FactStatus × FactStatus) :=
  ⟨{ source := art672
     methods := [.literal]
     conclusion := "建筑物、构筑物外表面采用玻璃幕墙或“等”字开放范围的其他建筑材料时，应符合国家规定、合理设计、合理选材；三项要求并列。"
     scopeNote := "仅核对第672条外表面建筑材料义务；只要外表面采用玻璃幕墙等建筑材料即适用，不限于新建项目，也不以建筑物或构筑物是否已完成竣工验收为前提。“等”字开放范围、国家规定内容、设计合理与选材合理均由外部核定；防止、减轻光污染为义务目的，不以实际发生光污染为要件；不直接判断行政处罚。"
     supporting := [
       ⟨art667, .relatedProvision, "第667条界定光污染；第672条“防止、减轻光污染”以该定义的对象为保护目的，但本条义务不另以实际发生光污染为要件。"⟩,
       ⟨art670, .relatedProvision, "第670条要求建筑玻璃和材料等技术规范或产品质量标准规定合理光限值，可作为第672条“国家规定”的外部规范来源之一；具体合规要求仍由外部规范核定。"⟩]
     assumptions := ["“合理设计和选材”分别记录设计与选材两项判断；不把已符合国家规定当然等同于设计与选材合理。"]
     externalFacts := ["建筑物、构筑物外表面是否采用玻璃幕墙或“等”字涵盖的其他建筑材料、是否符合国家规定、设计是否合理、选材是否合理。"] },
   fun f =>
     let applies := f.usesGlassCurtainWall.or f.usesOtherCoveredMaterial
     let satisfied := f.compliesWithNationalRules.and
       (f.designReasonable.and f.materialSelectionReasonable)
     (applies, applies.and satisfied.not)⟩

/-- 第672条的适用前提与义务不满足的充要条件：外表面采用玻璃幕墙或“等”字开放范围的
其他建筑材料即适用；符合国家规定、合理设计、合理选材任一项被否定即成立不满足；
适用前提被否定或三项全部满足时不满足为否定；其余未核定情形保持未定。 -/
theorem exteriorSurfaceMaterialDuty_iff (f : ExteriorSurfaceMaterialFacts) :
    ((exteriorSurfaceMaterialDuty.expected f).1 = .established ↔
      f.usesGlassCurtainWall = .established ∨
        f.usesOtherCoveredMaterial = .established) ∧
    ((exteriorSurfaceMaterialDuty.expected f).2 = .established ↔
      (f.usesGlassCurtainWall = .established ∨
        f.usesOtherCoveredMaterial = .established) ∧
      (f.compliesWithNationalRules = .negated ∨
        f.designReasonable = .negated ∨
        f.materialSelectionReasonable = .negated)) ∧
    ((exteriorSurfaceMaterialDuty.expected f).2 = .negated ↔
      (f.usesGlassCurtainWall = .negated ∧
        f.usesOtherCoveredMaterial = .negated) ∨
      (f.compliesWithNationalRules = .established ∧
        f.designReasonable = .established ∧
        f.materialSelectionReasonable = .established)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [exteriorSurfaceMaterialDuty, FactStatus.and_eq_established_iff, and_negated_iff,
      or_established_iff, or_negated_iff, not_established_iff, not_negated_iff]

-- 玻璃幕墙与“等”字其他材料均适用；未采用任何玻璃幕墙等外表面材料时不适用；
-- 设计合理未核定时保持未定；国家规定不符合与选材合理未核定并存时仍成立不满足。
example :
    let f1 : ExteriorSurfaceMaterialFacts :=
      ⟨.established, .negated, .established, .established, .established⟩
    let f2 : ExteriorSurfaceMaterialFacts :=
      ⟨.negated, .negated, .negated, .negated, .negated⟩
    let f3 : ExteriorSurfaceMaterialFacts :=
      ⟨.negated, .established, .established, .undetermined, .established⟩
    let f4 : ExteriorSurfaceMaterialFacts :=
      ⟨.established, .negated, .negated, .established, .undetermined⟩
    (exteriorSurfaceMaterialDuty.expected f1).2 = .negated ∧
    (exteriorSurfaceMaterialDuty.expected f2).2 = .negated ∧
    (exteriorSurfaceMaterialDuty.expected f2).1 = .negated ∧
    (exteriorSurfaceMaterialDuty.expected f3).2 = .undetermined ∧
    (exteriorSurfaceMaterialDuty.expected f4).2 = .established := by
  decide

/-! ## 第673条：县级以上地方人民政府光污染防治分区管理与特殊保护区域控制 -/

@[legal_model] structure ZonalManagementFacts where
  /-- 主体属于县级以上地方人民政府。 -/
  countyLevelOrAboveLocalGovernment : FactStatus
  /-- 已根据实际情况实行光污染防治分区管理。 -/
  implementsZonedManagementPerActualConditions : FactStatus
  /-- 存在需要特殊保护的区域。 -/
  requiresSpecialProtectionArea : FactStatus
  /-- 已加强对特殊保护区域人工照明的控制。 -/
  controlsArtificialLightingInSpecialArea : FactStatus
  /-- 已加强对特殊保护区域日光照射条件的控制。 -/
  controlsDaylightConditionsInSpecialArea : FactStatus

@[legal_model] structure ZonalManagementAssessment where
  /-- 未根据实际情况实行光污染防治分区管理的不足状态。 -/
  zoningDeficiency : FactStatus
  /-- 需要特殊保护区域未同时控制人工照明与日光照射条件的不足状态。 -/
  specialAreaControlDeficiency : FactStatus

@[legal_source] def art673 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 673, "1"⟩
  quotation := "县级以上地方人民政府应当根据实际情况，实行光污染防治分区管理，加强对需要特殊保护区域的人工照明和日光照射条件的控制。"

/-- 第673条的两项政府义务分别判断：一是根据实际情况实行光污染防治分区管理；
二是在存在需要特殊保护区域时，同时加强对该区域人工照明与日光照射条件的控制。
第二项控制义务以存在需要特殊保护区域为适用条件，“加强”程度不设数值阈值。 -/
@[legal_model] def zonalManagementAssessment (f : ZonalManagementFacts) :
    ZonalManagementAssessment :=
  ⟨f.countyLevelOrAboveLocalGovernment.and
     f.implementsZonedManagementPerActualConditions.not,
   f.countyLevelOrAboveLocalGovernment.and
     (f.requiresSpecialProtectionArea.and
       (f.controlsArtificialLightingInSpecialArea.and
         f.controlsDaylightConditionsInSpecialArea).not)⟩

@[legal_model] def zonalManagementModel :
    LegalModel (ZonalManagementFacts → ZonalManagementAssessment) :=
  ⟨{ source := art673
     methods := [.literal]
     conclusion := "县级以上地方人民政府应履行两项并列义务：其一，根据实际情况实行光污染防治分区管理；其二，加强对需要特殊保护区域的人工照明和日光照射条件的控制，两项控制须同时具备。"
     scopeNote := "仅核对第673条对县级以上地方人民政府的义务及不足状态；主体低于县级或其他主体不适用。“根据实际情况”“需要特殊保护区域”“加强控制”的程度和分区管理具体形式均外部核定，不设面积、距离、亮度或时段数值；特殊保护区域是否由法定程序划定亦由外部事实核定。不判断具体行政行为效力或责任。"
     supporting := [⟨art667, .relatedProvision, "第667条界定本法所称光污染，用于理解本条光污染防治分区管理与特殊保护区域控制的对象；不把定义直接当作行政违法结论。"⟩]
     assumptions := ["“需要特殊保护区域”作为第二项控制义务的适用范围事实；未核定是否存在该区域时，不推定不存在，也不推定存在。"]
     externalFacts := ["主体是否属于县级以上地方人民政府、是否根据实际情况实行光污染防治分区管理、是否存在需要特殊保护区域、是否控制该区域人工照明和日光照射条件。"] },
   zonalManagementAssessment⟩

/-- 第673条两项义务的适用前提与不足状态的充要条件：主体为县级以上地方人民政府时
分别检验分区管理义务与特殊保护区域控制义务；特殊保护区域控制不足要求区域适用成立
且人工照明或日光照射条件控制被否定；未核定情形保持未定。 -/
theorem zonalManagement_iff (f : ZonalManagementFacts) :
    ((zonalManagementModel.expected f).zoningDeficiency = .established ↔
      f.countyLevelOrAboveLocalGovernment = .established ∧
      f.implementsZonedManagementPerActualConditions = .negated) ∧
    ((zonalManagementModel.expected f).zoningDeficiency = .negated ↔
      f.countyLevelOrAboveLocalGovernment = .negated ∨
      f.implementsZonedManagementPerActualConditions = .established) ∧
    ((zonalManagementModel.expected f).specialAreaControlDeficiency = .established ↔
      f.countyLevelOrAboveLocalGovernment = .established ∧
      f.requiresSpecialProtectionArea = .established ∧
      (f.controlsArtificialLightingInSpecialArea = .negated ∨
        f.controlsDaylightConditionsInSpecialArea = .negated)) ∧
    ((zonalManagementModel.expected f).specialAreaControlDeficiency = .negated ↔
      f.countyLevelOrAboveLocalGovernment = .negated ∨
      f.requiresSpecialProtectionArea = .negated ∨
      (f.controlsArtificialLightingInSpecialArea = .established ∧
        f.controlsDaylightConditionsInSpecialArea = .established)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [zonalManagementModel, zonalManagementAssessment,
      FactStatus.and_eq_established_iff, and_negated_iff, not_established_iff,
      not_negated_iff]

-- 非县级以上地方人民政府不适用两项义务；分区管理未落实即成立不足；
-- 特殊保护区域存在且人工照明控制被否定即成立控制不足；区域是否存在未核定时保持未定；
-- 两项控制均满足时控制不足为否定；控制之一否定支配另一项未核定。
example :
    let f1 : ZonalManagementFacts :=
      ⟨.established, .negated, .established, .established, .established⟩
    let f2 : ZonalManagementFacts :=
      ⟨.negated, .negated, .established, .negated, .negated⟩
    let f3 : ZonalManagementFacts :=
      ⟨.established, .established, .undetermined, .negated, .established⟩
    let f4 : ZonalManagementFacts :=
      ⟨.established, .established, .established, .established, .established⟩
    let f5 : ZonalManagementFacts :=
      ⟨.established, .negated, .established, .negated, .undetermined⟩
    (zonalManagementModel.expected f1).zoningDeficiency = .established ∧
    (zonalManagementModel.expected f1).specialAreaControlDeficiency = .negated ∧
    (zonalManagementModel.expected f2).zoningDeficiency = .negated ∧
    (zonalManagementModel.expected f2).specialAreaControlDeficiency = .negated ∧
    (zonalManagementModel.expected f3).specialAreaControlDeficiency = .undetermined ∧
    (zonalManagementModel.expected f4).zoningDeficiency = .negated ∧
    (zonalManagementModel.expected f4).specialAreaControlDeficiency = .negated ∧
    (zonalManagementModel.expected f5).zoningDeficiency = .established ∧
    (zonalManagementModel.expected f5).specialAreaControlDeficiency = .established := by
  decide
