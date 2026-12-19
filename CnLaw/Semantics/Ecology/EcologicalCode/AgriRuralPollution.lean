import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国生态环境法典》农业农村污染防治专题（第170–173条）

## 法源与版本
- 官方法名：《中华人民共和国生态环境法典》，法律编号 `cn_07_001`。
- 版本边界：`2026-08-15` 施行的现行文本；本专题不处理法典施行前的单行农业、畜禽污染防治规范。
- 原文核对：以下引文取自本地固定镜像 `_verify_new/src`（上溯
  `lexifina/china-law@8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f`）第 0170–0173 条。

## 阅读导航与已建模条款
1. **第170条（公共财政预算支持）**：各级人民政府在财政预算中安排资金支持八项农村污染防治与保护工作。模型只判断政府公共职责，不把财政资金安排转成生产经营者的私人义务。
2. **第171条第1款（政府指导职责）**：各级人民政府及其农业农村等有关部门和机构应当指导农业生产经营者科学种植养殖、安全使用投入品、科学处置农业废弃物，并加强排放污染物控制。模型以政府及部门为唯一主体，不把“指导”直接建为对农业生产经营者的私人禁止。
3. **第171条第2款（农田施用禁令与投入品、灌溉防污义务）**：禁止将不符合农用标准和生态环境保护标准的固体废物、废水施入农田；施用农药、肥料等农业投入品及进行灌溉，应当采取有效措施防止重金属和其他有毒有害物质污染环境。前者存在“任一标准不符合”与“须同时不符合两项标准”的未核语法管界读法，已并列候选并证明分歧。
4. **第171条第3款（畜禽养殖场、定点屠宰企业与养殖屠宰主体）**：区分三类主体范围——畜禽养殖场、定点屠宰企业等的选址建设管理合规；畜禽养殖场的精准饲喂与粪污综合管理；从事畜禽养殖和屠宰的单位和个人对畜禽粪污、尸体等废弃物的及时收集、贮存、清运、无害化处理和资源化利用。
5. **第171条第4款（县级政府组织职责）**：县级人民政府负责组织农村生活废弃物的处置工作，属公共职责。
6. **第172条（农业面源污染突出区域系统治理）**：国家对农业面源污染突出区域强化系统治理并提升防治成效，属公共治理目标，不创设私人义务。
7. **第173条（重金属污染防治）**：国务院生态环境主管部门会同有关部门确定重点地区和重点行业并报国务院批准；重点地区所在设区的市级以上地方人民政府组织编制并实施重金属污染防治方案；重点行业企业定期开展隐患排查整治并采取有效措施防治重金属污染。

## 共用计算口径与边界
- 事实判断统一使用三值 `FactStatus`：`.established` 证实、`.negated` 否定、`.undetermined` 未核定；未知不推定为成立，也不推定为不成立。
- 除第171条第2款候选解释外，各模型输出 `.established` 表示相应义务违反或禁止违反成立，`.negated` 表示不成立，`.undetermined` 表示尚不能认定。
- “有效措施”“突出重点区域”“重点行业”“精准饲喂”“综合管理”“国家规定”“定期”等开放概念与法规转致内容由外部核定；模型不自行设定数值阈值或具体技术标准。
- 各模型只核对应款项的触发与义务/禁止结构，不判断行政许可、行政处罚、民事责任、跨条竞合或其他法律补充义务。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.AgriRuralPollution

open CnLaw CnLaw.Organization

/-! ## 法源原文（逐字取自固定镜像 `lexifina/china-law@8cfb75c`） -/

@[legal_source] def art170 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 170, "1"⟩
  quotation := "各级人民政府应当在财政预算中安排资金，支持农村饮用水水源地保护、生活污水治理和生活垃圾等废弃物处理、农业面源污染防治、畜禽养殖和屠宰污染防治、水产养殖污染防治、土壤污染防治和农村工矿污染治理等工作。"

@[legal_source] def art171p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 171, "1"⟩
  quotation := "各级人民政府及其农业农村等有关部门和机构应当指导农业生产经营者科学种植和养殖，科学合理安全使用农药、兽药、饲料和饲料添加剂、肥料等农业投入品，科学处置农用薄膜、农作物秸秆、农业投入品包装废弃物等农业废弃物，加强对农业生产经营活动排放污染物的控制，防止农业面源污染。"

@[legal_source] def art171p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 171, "2"⟩
  quotation := "禁止将不符合农用标准和生态环境保护标准的固体废物、废水施入农田。施用农药、肥料等农业投入品及进行灌溉，应当采取有效措施，防止重金属和其他有毒有害物质污染环境。"

@[legal_source] def art171p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 171, "3"⟩
  quotation := "畜禽养殖场、定点屠宰企业等的选址、建设和管理应当符合法律法规规定。畜禽养殖场应当提高精准饲喂水平，加强畜禽粪污综合管理。从事畜禽养殖和屠宰的单位和个人应当采取有效措施，及时对畜禽粪污、尸体等废弃物进行收集、贮存、清运、无害化处理和资源化利用，防止污染环境。"

@[legal_source] def art171p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 171, "4"⟩
  quotation := "县级人民政府负责组织农村生活废弃物的处置工作。"

@[legal_source] def art172 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 172, "1"⟩
  quotation := "国家对农业面源污染突出区域强化系统治理，提升农业面源污染防治成效。"

@[legal_source] def art173 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 173, "1"⟩
  quotation := "国务院生态环境主管部门会同有关部门确定重金属污染防治重点地区和重点行业，报国务院批准。重点地区所在设区的市级以上地方人民政府，应当按照国家规定组织编制并实施重金属污染防治方案。重点行业企业应当定期开展隐患排查整治，采取有效措施防治重金属污染。"

/-! ## 三值逻辑证明化简引理（不设定法律要件） -/

@[legal_auxiliary "三值强 Kleene 否定下成立即原值为否定，仅为证明化简"]
private theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值强 Kleene 合取为否定当且仅当任一合取项为否定，仅为证明化简"]
private theorem and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值强 Kleene 列表合取为否定当且仅当存在否定项，仅为证明化简"]
private theorem all_eq_negated_iff : ∀ (xs : List FactStatus),
    FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated
  | [] => by simp [FactStatus.all]
  | x :: xs => by
      simp only [FactStatus.all, and_eq_negated_iff]
      constructor
      · intro h
        rcases h with hx | hxs
        · exact ⟨x, by simp, hx⟩
        · obtain ⟨y, hy, hyneg⟩ := (all_eq_negated_iff xs).mp hxs
          exact ⟨y, by simp [hy], hyneg⟩
      · rintro ⟨y, hy, hyneg⟩
        rcases (List.mem_cons.mp hy) with rfl | hmem
        · exact Or.inl hyneg
        · exact Or.inr ((all_eq_negated_iff xs).mpr ⟨y, hmem, hyneg⟩)

/-! ## 一、第170条：各级人民政府财政预算支持职责（公共职责） -/

/-- 第170条明列的财政预算支持事项。将“生活污水治理和生活垃圾等废弃物处理”
分列为两项；“等”所指其他事项由外部核定，不擅自扩张。 -/
@[legal_model, legal_non_action] inductive SupportArea where
  | ruralDrinkingWaterSourceProtection
  | domesticSewageTreatment
  | domesticWasteDisposal
  | agriculturalNonPointSourcePrevention
  | livestockAndSlaughterPollutionPrevention
  | aquaculturePollutionPrevention
  | soilPollutionPrevention
  | ruralIndustrialMiningPollutionTreatment
  deriving DecidableEq, Repr

@[legal_model] def supportAreas : LegalModel (List SupportArea) :=
  ⟨{ source := art170
     methods := [.literal]
     conclusion := "第170条列举八项财政预算支持方向，生活污水治理与生活垃圾等废弃物处理分列。"
     scopeNote := "仅列预算支持方向；不将“等”扩张为未列事项，也不把财政资金安排转化为生产经营者的私人义务。"
     externalFacts := ["各项农村污染防治与保护工作是否属于本款支持范围。"] },
   [.ruralDrinkingWaterSourceProtection, .domesticSewageTreatment,
    .domesticWasteDisposal, .agriculturalNonPointSourcePrevention,
    .livestockAndSlaughterPollutionPrevention, .aquaculturePollutionPrevention,
    .soilPollutionPrevention, .ruralIndustrialMiningPollutionTreatment]⟩

@[legal_model] def supportAreaTerms : LegalModel.EnumerationMapping supportAreas where
  entries :=
    [("农村饮用水水源地保护", [.ruralDrinkingWaterSourceProtection]),
     ("生活污水治理", [.domesticSewageTreatment]),
     ("生活垃圾等废弃物处理", [.domesticWasteDisposal]),
     ("农业面源污染防治", [.agriculturalNonPointSourcePrevention]),
     ("畜禽养殖和屠宰污染防治", [.livestockAndSlaughterPollutionPrevention]),
     ("水产养殖污染防治", [.aquaculturePollutionPrevention]),
     ("土壤污染防治", [.soilPollutionPrevention]),
     ("农村工矿污染治理", [.ruralIndustrialMiningPollutionTreatment])]

/-- 第170条政府财政预算支持义务。输出 `.established` 表示预算支持义务违反成立：
政府主体成立且八项明列方向中至少一项确定未安排资金。政府主体被否定时不产生
本款义务；任一项未查明且无确定未安排项时保持未定。 -/
@[legal_model] def art170BudgetSupport :
    LegalModel (FactStatus → (SupportArea → FactStatus) → FactStatus) :=
  ⟨{ source := art170
     methods := [.literal, .systematic]
     conclusion := "各级人民政府应当在财政预算中安排资金支持第170条所列八项工作；政府主体成立且至少一项明列支持方向确定未安排资金时，预算支持职责违反成立。"
     scopeNote := "仅核政府公共财政支持职责的履行状态；不创设农业生产经营者或农村居民的私人给付义务，不判断预算程序、金额、拨付进度或“等”所指其他事项。"
     assumptions := ["将“生活污水治理和生活垃圾等废弃物处理”分列为两项支持方向；所列八项均按本款应当支持事项处理，具体各级预算覆盖范围待复核。"]
     externalFacts := ["主体是否为各级人民政府；八项明列方向各自是否已在财政预算中安排资金。"] },
   fun government arranged =>
     government.and (FactStatus.all (supportAreas.expected.map arranged)).not⟩

theorem art170_breach_iff (government : FactStatus)
    (arranged : SupportArea → FactStatus) :
    art170BudgetSupport.expected government arranged = .established ↔
      government = .established ∧
        ∃ area ∈ supportAreas.expected, arranged area = .negated := by
  simp [art170BudgetSupport, FactStatus.and_eq_established_iff,
    not_eq_established_iff, all_eq_negated_iff, List.mem_map]

/-- 非政府主体不因第170条承担预算支持义务；该款不产生私人义务。 -/
theorem art170_non_government_no_duty (government : FactStatus)
    (arranged : SupportArea → FactStatus) (h : government = .negated) :
    art170BudgetSupport.expected government arranged = .negated := by
  simp [art170BudgetSupport, h, FactStatus.and]

/-- 八项明列支持方向均未查明、政府主体成立时，第170条预算支持职责违反保持未定。 -/
theorem art170_unknown_budget (government : FactStatus)
    (arranged : SupportArea → FactStatus) (hg : government = .established)
    (hunknown : ∀ area, arranged area = .undetermined) :
    art170BudgetSupport.expected government arranged = .undetermined := by
  have hall : FactStatus.all (supportAreas.expected.map arranged) = .undetermined := by
    unfold supportAreas
    simp [List.map, FactStatus.all, FactStatus.and, hunknown]
  simp [art170BudgetSupport, hg, hall, FactStatus.and, FactStatus.not]

/-! ## 二、第171条第1款：政府及其部门指导农业生产经营者（公共职责） -/

/-- 第171条第1款的事实。主体仅限各级人民政府及其农业农村等有关部门和机构；
农业生产经营者是否遵守指导不是本款政府职责的构成要件。 -/
@[legal_model] structure GuidanceFacts where
  governingBody : FactStatus
  guidedScientificProduction : FactStatus
  guidedInputUse : FactStatus
  guidedWasteDisposal : FactStatus
  strengthenedPollutionControl : FactStatus
  deriving DecidableEq, Repr

/-- 第171条第1款政府指导与控制职责。输出 `.established` 表示职责违反成立：
政府或其农业农村等有关部门、机构主体成立且四项指导或控制工作至少一项确定未开展。
本款不将“指导”转化为农业生产经营者的私人禁止或私人义务。 -/
@[legal_model] def art171p1Guidance :
    LegalModel (GuidanceFacts → FactStatus) :=
  ⟨{ source := art171p1
     methods := [.literal, .systematic]
     conclusion := "各级人民政府及其农业农村等有关部门和机构应当指导农业生产经营者科学种植和养殖、科学合理安全使用农业投入品、科学处置农业废弃物，并加强对农业生产经营活动排放污染物的控制；政府主体成立且任一项工作确定未开展时职责违反成立。"
     scopeNote := "仅核政府及有关部门机构的指导与控制职责；不把指导条款建成对农业生产经营者的私人禁止或行政命令，也不判断指导形式、频次、具体技术规范或面源污染实际发生。"
     assumptions := ["农业生产经营者是否遵从指导不属于本款政府职责的构成要件，不能由未遵从直接反推私人违法。"]
     externalFacts := ["主体是否为各级人民政府及其农业农村等有关部门和机构；四项指导与控制工作是否实际开展。"] },
   fun f =>
     f.governingBody.and
       (f.guidedScientificProduction.and
         (f.guidedInputUse.and
           (f.guidedWasteDisposal.and f.strengthenedPollutionControl))).not⟩

theorem art171p1_breach_iff (f : GuidanceFacts) :
    art171p1Guidance.expected f = .established ↔
      f.governingBody = .established ∧
        (f.guidedScientificProduction = .negated ∨
         f.guidedInputUse = .negated ∨
         f.guidedWasteDisposal = .negated ∨
         f.strengthenedPollutionControl = .negated) := by
  simp only [art171p1Guidance, FactStatus.and_eq_established_iff,
    not_eq_established_iff, and_eq_negated_iff]

/-- 农业生产经营者不是第171条第1款的义务主体；主体否定时本款职责违反不成立。 -/
theorem art171p1_producer_not_subject (f : GuidanceFacts)
    (h : f.governingBody = .negated) :
    art171p1Guidance.expected f = .negated := by
  simp [art171p1Guidance, h, FactStatus.and]

/-- 政府主体成立但四项指导与控制工作均未查清时，不推定指导职责违反成立。 -/
theorem art171p1_unknown_guidance (f : GuidanceFacts)
    (hg : f.governingBody = .established)
    (h1 : f.guidedScientificProduction = .undetermined)
    (h2 : f.guidedInputUse = .undetermined)
    (h3 : f.guidedWasteDisposal = .undetermined)
    (h4 : f.strengthenedPollutionControl = .undetermined) :
    art171p1Guidance.expected f = .undetermined := by
  simp [art171p1Guidance, hg, h1, h2, h3, h4, FactStatus.and, FactStatus.not]

/-! ## 三、第171条第2款：农田禁施与投入品、灌溉防污措施 -/

/-- 第171条第2款的事实。`solidWasteOrWastewater`、`appliedToFarmland` 与两项
标准符合情况构成农田施入禁令要件；`inputApplicationOrIrrigation` 与
`effectiveMeasuresTaken` 构成投入品施用、灌溉防污措施义务要件。 -/
@[legal_model] structure FarmlandWasteFacts where
  solidWasteOrWastewater : FactStatus
  appliedToFarmland : FactStatus
  compliesAgriUseStandard : FactStatus
  compliesEcoProtectionStandard : FactStatus
  inputApplicationOrIrrigation : FactStatus
  effectiveMeasuresTaken : FactStatus
  deriving DecidableEq, Repr

/-- 第171条第2款两项独立判断：第一项为农田施用不符合标准固体废物、废水的禁止违反；
第二项为施用农药、肥料等农业投入品或灌溉时未采取有效防污措施的义务违反。
按“不符合任一适用标准”读法，两项标准中任一项确定不符合即触发禁令。 -/
@[legal_model] def art171p2WasteControl :
    LegalModel (FarmlandWasteFacts → FactStatus × FactStatus) :=
  ⟨{ source := art171p2
     methods := [.literal, .systematic]
     conclusion := "禁止将不符合农用标准和生态环境保护标准的固体废物、废水施入农田，任一适用标准不符合即落入禁止；施用农药、肥料等农业投入品及进行灌溉的，应当采取有效措施防止重金属和其他有毒有害物质污染环境。两项分别判断。"
     scopeNote := "仅核第171条第2款农田施用禁令与投入品、灌溉防污措施义务；不判断具体标准数值、检测程序、污染结果或处罚，不把“防止污染”结果直接等同于已采取措施。"
     assumptions := ["将“不符合农用标准和生态环境保护标准”按文义理解为不符合其中任一标准；另一种要求同时不符合两项标准的读法作为未核候选并列，见 farmlandWasteReadings。", "“等农业投入品”与“灌溉”共同构成活动触发；有效措施须外部核定。"]
     externalFacts := ["对象是否为固体废物或废水；是否施入农田；是否符合农用标准与生态环境保护标准；是否施用农药、肥料等农业投入品或进行灌溉；是否采取有效措施。"] },
   fun f =>
     let wasteScope := f.solidWasteOrWastewater.and f.appliedToFarmland
     let standardsMet := f.compliesAgriUseStandard.and f.compliesEcoProtectionStandard
     (wasteScope.and standardsMet.not,
       f.inputApplicationOrIrrigation.and f.effectiveMeasuresTaken.not)⟩

theorem art171p2_farmland_ban_iff (f : FarmlandWasteFacts) :
    (art171p2WasteControl.expected f).1 = .established ↔
      f.solidWasteOrWastewater = .established ∧
        f.appliedToFarmland = .established ∧
        (f.compliesAgriUseStandard = .negated ∨
         f.compliesEcoProtectionStandard = .negated) := by
  simp only [art171p2WasteControl, FactStatus.and_eq_established_iff,
    not_eq_established_iff, and_eq_negated_iff]
  constructor
  · rintro ⟨⟨hw, hf⟩, hstd | hstd⟩
    · exact ⟨hw, hf, Or.inl hstd⟩
    · exact ⟨hw, hf, Or.inr hstd⟩
  · rintro ⟨hw, hf, hstd | hstd⟩
    · exact ⟨⟨hw, hf⟩, Or.inl hstd⟩
    · exact ⟨⟨hw, hf⟩, Or.inr hstd⟩

theorem art171p2_input_measures_iff (f : FarmlandWasteFacts) :
    (art171p2WasteControl.expected f).2 = .established ↔
      f.inputApplicationOrIrrigation = .established ∧
        f.effectiveMeasuresTaken = .negated := by
  simp [art171p2WasteControl, FactStatus.and_eq_established_iff,
    not_eq_established_iff]

/-- 两项标准仅一项确定不符合、另一项确定符合时的共同适用域。 -/
@[legal_auxiliary "第171条第2款两项标准管界读法的共同适用域，不含合规结论"]
def FarmlandBanScope (f : FarmlandWasteFacts) : Prop :=
  (f.solidWasteOrWastewater.and f.appliedToFarmland) = .established

/-- 第171条第2款“不符合农用标准和生态环境保护标准”的两种语法管界候选读法。
二者均标为未核，不主张已有权威解释或立法缺陷。 -/
@[legal_model] def farmlandWasteReadings :
    LegalModel (Interpretation.Candidate FarmlandWasteFacts ×
      Interpretation.Candidate FarmlandWasteFacts) :=
  ⟨{ source := art171p2
     methods := [.literal]
     conclusion := "并列两种未核读法：其一，不符合农用标准或生态环境保护标准任一即落入禁止；其二，须同时不符合农用标准和生态环境保护标准才落入禁止。二者仅在仅一项标准不符合而另一项符合时产生分歧。"
     scopeNote := "仅展示候选读法及其分歧，不采纳为现行规则，不据此认定违法或立法缺陷；适用读法待法学复核。"
     assumptions := ["两项候选状态均为 unverified，均不进入现行规则集。"]
     externalFacts := ["固体废物或废水是否施入农田；农用标准与生态环境保护标准各自是否符合。"] },
   ({ id := "farmland-waste-either-standard"
      provisionId := "cn_07_001:171:2"
      methods := [.literal]
      basis := { kind := .statutoryText, sourceTitle := "生态环境法典第171条第2款"
                 scopeNote := "文义上“不符合……标准”可理解为不符合任一适用标准即禁止。" }
      status := .unverified
      applies := FarmlandBanScope
      holds := fun f => (art171p2WasteControl.expected f).1 = .established },
    { id := "farmland-waste-both-standards"
      provisionId := "cn_07_001:171:2"
      methods := [.literal]
      basis := { kind := .statutoryText, sourceTitle := "生态环境法典第171条第2款"
                 scopeNote := "将“和”理解为两项标准须同时不符合才落入禁止。" }
      status := .unverified
      applies := FarmlandBanScope
      holds := fun f =>
        let wasteScope := f.solidWasteOrWastewater.and f.appliedToFarmland
        (wasteScope.and
          (f.compliesAgriUseStandard.not.and
            f.compliesEcoProtectionStandard.not)) = .established })⟩

theorem farmlandWasteReadings_unverified :
    (farmlandWasteReadings.expected.1).isCurrent = false ∧
      (farmlandWasteReadings.expected.2).isCurrent = false := by
  simp [farmlandWasteReadings, Interpretation.Candidate.isCurrent,
    Interpretation.CandidateStatus.inCurrentRuleSet]

/-- 仅农用标准确定不符合而生态环境保护标准确定符合时，任一标准读法成立禁止违反，
同时不符合读法不成立；在共同适用域上证明两候选读法分歧。 -/
theorem farmlandWasteReadings_disagree :
    Interpretation.DisagreeOn FarmlandBanScope
      (farmlandWasteReadings.expected.1).holds
      (farmlandWasteReadings.expected.2).holds := by
  let f : FarmlandWasteFacts :=
    { solidWasteOrWastewater := .established
      appliedToFarmland := .established
      compliesAgriUseStandard := .negated
      compliesEcoProtectionStandard := .established
      inputApplicationOrIrrigation := .negated
      effectiveMeasuresTaken := .established }
  refine ⟨f, ?_, Or.inl ⟨?_, ?_⟩⟩
  · simp [FarmlandBanScope, f, FactStatus.and]
  · simp [farmlandWasteReadings, art171p2WasteControl, f,
      FactStatus.and, FactStatus.not]
  · simp [farmlandWasteReadings, f, FactStatus.and, FactStatus.not]

/-! ## 四、第171条第3款：畜禽养殖场、定点屠宰企业与养殖屠宰主体 -/

/-- 前段主体范围：畜禽养殖场、定点屠宰企业等设施。“等”的外延外部核定。 -/
@[legal_model] structure LivestockFacilityFacts where
  coveredFacility : FactStatus
  sitingCompliant : FactStatus
  constructionCompliant : FactStatus
  managementCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第171条第3款前段：畜禽养殖场、定点屠宰企业等的选址、建设和管理应当符合
法律法规规定。三项中任一项确定不符合且主体成立时违反成立。 -/
@[legal_model] def art171p3Facility :
    LegalModel (LivestockFacilityFacts → FactStatus) :=
  ⟨{ source := art171p3
     methods := [.literal, .systematic]
     conclusion := "畜禽养殖场、定点屠宰企业等的选址、建设和管理应当符合法律法规规定；主体成立且三项合规要求任一项确定未满足时违反成立。"
     scopeNote := "仅核第171条第3款前段设施选址、建设、管理合规义务；“等”的外延与具体法律法规内容由外部核定，不判断许可或处罚。"
     assumptions := ["设施主体涵盖畜禽养殖场、定点屠宰企业及“等”所指同类设施。"]
     externalFacts := ["主体是否属于畜禽养殖场、定点屠宰企业等；选址、建设、管理是否分别符合法律法规规定。"] },
   fun f =>
     f.coveredFacility.and
       (f.sitingCompliant.and
         (f.constructionCompliant.and f.managementCompliant)).not⟩

theorem art171p3_facility_breach_iff (f : LivestockFacilityFacts) :
    art171p3Facility.expected f = .established ↔
      f.coveredFacility = .established ∧
        (f.sitingCompliant = .negated ∨
         f.constructionCompliant = .negated ∨
         f.managementCompliant = .negated) := by
  simp only [art171p3Facility, FactStatus.and_eq_established_iff,
    not_eq_established_iff, and_eq_negated_iff]

/-- 中段主体范围：畜禽养殖场（区别于所有从事养殖、屠宰的单位和个人）。 -/
@[legal_model] structure LivestockFarmFacts where
  livestockFarm : FactStatus
  improvedPrecisionFeeding : FactStatus
  strengthenedManureManagement : FactStatus
  deriving DecidableEq, Repr

/-- 第171条第3款中段：畜禽养殖场应当提高精准饲喂水平，加强畜禽粪污综合管理。
仅畜禽养殖场承担本句义务。 -/
@[legal_model] def art171p3Farm :
    LegalModel (LivestockFarmFacts → FactStatus) :=
  ⟨{ source := art171p3
     methods := [.literal, .systematic]
     conclusion := "畜禽养殖场应当提高精准饲喂水平并加强畜禽粪污综合管理；主体为畜禽养殖场且两项中任一项确定未做到时违反成立。"
     scopeNote := "仅核第171条第3款中段畜禽养殖场的两项义务；不把本句义务扩展至所有从事畜禽养殖和屠宰的单位和个人，不判断技术标准或管理措施细节。"
     assumptions := ["精准饲喂水平的提高与粪污综合管理的加强均由外部事实核定。"]
     externalFacts := ["主体是否为畜禽养殖场；是否提高精准饲喂水平；是否加强畜禽粪污综合管理。"] },
   fun f =>
     f.livestockFarm.and
       (f.improvedPrecisionFeeding.and f.strengthenedManureManagement).not⟩

theorem art171p3_farm_breach_iff (f : LivestockFarmFacts) :
    art171p3Farm.expected f = .established ↔
      f.livestockFarm = .established ∧
        (f.improvedPrecisionFeeding = .negated ∨
         f.strengthenedManureManagement = .negated) := by
  simp only [art171p3Farm, FactStatus.and_eq_established_iff,
    not_eq_established_iff, and_eq_negated_iff]

/-- 后段主体范围：从事畜禽养殖和屠宰的单位和个人；废弃物范围覆及畜禽粪污、
尸体等。六项要件涵盖及时性及收集、贮存、清运、无害化处理、资源化利用。 -/
@[legal_model] structure LivestockWasteFacts where
  engagedInLivestockOrSlaughter : FactStatus
  coveredWaste : FactStatus
  timelyHandled : FactStatus
  collected : FactStatus
  stored : FactStatus
  transported : FactStatus
  harmlessTreated : FactStatus
  resourceUtilized : FactStatus
  deriving DecidableEq, Repr

/-- 第171条第3款后段：从事畜禽养殖和屠宰的单位和个人应当采取有效措施，及时对
畜禽粪污、尸体等废弃物进行收集、贮存、清运、无害化处理和资源化利用，防止污染环境。
主体与废弃物范围成立且六项履行要件任一项确定未满足时违反成立。 -/
@[legal_model] def art171p3Waste :
    LegalModel (LivestockWasteFacts → FactStatus) :=
  ⟨{ source := art171p3
     methods := [.literal, .systematic]
     conclusion := "从事畜禽养殖和屠宰的单位和个人，对畜禽粪污、尸体等废弃物应当及时收集、贮存、清运、无害化处理和资源化利用；主体与废弃物范围成立且六项履行要件任一项确定未满足时违反成立。"
     scopeNote := "仅核第171条第3款后段养殖、屠宰单位和个人的废弃物处理义务；不判断“采取有效措施”之外的具体技术标准，也不把无害化处理和资源化利用是否可由其一替代的问题作最终裁定。"
     assumptions := ["收集、贮存、清运、无害化处理、资源化利用及“及时”按并列履行要件处理；各项是否达到及时、有效标准由外部核定。"]
     externalFacts := ["主体是否从事畜禽养殖或屠宰；废弃物是否属于畜禽粪污、尸体等；是否及时收集、贮存、清运、无害化处理和资源化利用。"] },
   fun f =>
     let wasteScope :=
       f.engagedInLivestockOrSlaughter.and f.coveredWaste
     let measures :=
       FactStatus.all [f.timelyHandled, f.collected, f.stored,
         f.transported, f.harmlessTreated, f.resourceUtilized]
     wasteScope.and measures.not⟩

theorem art171p3_waste_breach_iff (f : LivestockWasteFacts) :
    art171p3Waste.expected f = .established ↔
      f.engagedInLivestockOrSlaughter = .established ∧
        f.coveredWaste = .established ∧
        (f.timelyHandled = .negated ∨ f.collected = .negated ∨
         f.stored = .negated ∨ f.transported = .negated ∨
         f.harmlessTreated = .negated ∨ f.resourceUtilized = .negated) := by
  simp only [art171p3Waste, FactStatus.and_eq_established_iff,
    not_eq_established_iff, all_eq_negated_iff]
  constructor
  · rintro ⟨⟨ha, hw⟩, x, hx, hneg⟩
    refine ⟨ha, hw, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl hneg
    · exact Or.inr (Or.inl hneg)
    · exact Or.inr (Or.inr (Or.inl hneg))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hneg)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hneg))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hneg))))
  · rintro ⟨ha, hw, h1 | h2 | h3 | h4 | h5 | h6⟩
    · refine ⟨⟨ha, hw⟩, f.timelyHandled, ?_, h1⟩
      simp
    · refine ⟨⟨ha, hw⟩, f.collected, ?_, h2⟩
      simp
    · refine ⟨⟨ha, hw⟩, f.stored, ?_, h3⟩
      simp
    · refine ⟨⟨ha, hw⟩, f.transported, ?_, h4⟩
      simp
    · refine ⟨⟨ha, hw⟩, f.harmlessTreated, ?_, h5⟩
      simp
    · refine ⟨⟨ha, hw⟩, f.resourceUtilized, ?_, h6⟩
      simp

/-- 不从事畜禽养殖或屠宰、或对象不属于法定废弃物的，第171条第3款后段义务不触发。 -/
theorem art171p3_waste_non_scope (f : LivestockWasteFacts)
    (h : f.engagedInLivestockOrSlaughter = .negated ∨ f.coveredWaste = .negated) :
    art171p3Waste.expected f = .negated := by
  have hneg : f.engagedInLivestockOrSlaughter.and f.coveredWaste = .negated := by
    rcases h with h | h
    · cases f.coveredWaste <;> simp [FactStatus.and, h]
    · cases f.engagedInLivestockOrSlaughter <;> simp [FactStatus.and, h]
  have hres : art171p3Waste.expected f =
      (f.engagedInLivestockOrSlaughter.and f.coveredWaste).and
        (FactStatus.all [f.timelyHandled, f.collected, f.stored, f.transported,
          f.harmlessTreated, f.resourceUtilized]).not := rfl
  rw [hres, hneg]
  rfl

/-! ## 五、第171条第4款：县级人民政府组织农村生活废弃物处置 -/

@[legal_model] structure CountyWasteFacts where
  countyGovernment : FactStatus
  organizedDisposal : FactStatus
  deriving DecidableEq, Repr

/-- 第171条第4款县级人民政府组织农村生活废弃物处置职责。主体仅限县级人民政府，
非县级主体不因本款承担组织义务。 -/
@[legal_model] def art171p4County :
    LegalModel (CountyWasteFacts → FactStatus) :=
  ⟨{ source := art171p4
     methods := [.literal]
     conclusion := "县级人民政府负责组织农村生活废弃物的处置工作；主体成立且确定未组织处置时职责违反成立。"
     scopeNote := "仅核县级人民政府组织职责；不将组织职责转化为农业生产经营者、村民或村级组织的私人义务，不判断具体处置方式、费用或罚则。"
     externalFacts := ["主体是否为县级人民政府；是否组织农村生活废弃物处置工作。"] },
   fun f => f.countyGovernment.and f.organizedDisposal.not⟩

theorem art171p4_breach_iff (f : CountyWasteFacts) :
    art171p4County.expected f = .established ↔
      f.countyGovernment = .established ∧ f.organizedDisposal = .negated := by
  simp [art171p4County, FactStatus.and_eq_established_iff, not_eq_established_iff]

/-- 非县级人民政府不因第171条第4款承担组织处置职责。 -/
theorem art171p4_non_county_no_duty (f : CountyWasteFacts)
    (h : f.countyGovernment = .negated) :
    art171p4County.expected f = .negated := by
  simp [art171p4County, h, FactStatus.and]

/-! ## 六、第172条：农业面源污染突出区域系统治理（公共治理目标） -/

@[legal_model] structure NonPointAreaFacts where
  prominentAgriculturalNonPointArea : FactStatus
  systematicGovernanceStrengthened : FactStatus
  preventionEffectivenessImproved : FactStatus
  deriving DecidableEq, Repr

/-- 第172条国家对农业面源污染突出区域强化系统治理、提升防治成效。本款为国家
公共治理目标，输出 `.established` 表示该公共治理要求未达，不创设私人义务。 -/
@[legal_model] def art172AreaGovernance :
    LegalModel (NonPointAreaFacts → FactStatus) :=
  ⟨{ source := art172
     methods := [.literal, .systematic]
     conclusion := "农业面源污染突出区域成立，而国家未强化系统治理或者未提升防治成效时，第172条公共治理要求未达；区域不成立时不触发本款特别治理要求。"
     scopeNote := "本条属国家公共治理目标与公共职责，不创设生产经营者或个人的私人义务，不直接作为行政处罚依据；不将“系统治理”“防治成效”具体化为数值或固定项目清单。"
     assumptions := ["“农业面源污染突出区域”作为触发范围；“强化系统治理”与“提升防治成效”按并列目标处理，不规定统一指标。"]
     externalFacts := ["是否属于农业面源污染突出区域；国家是否强化系统治理；防治成效是否提升。"] },
   fun f =>
     f.prominentAgriculturalNonPointArea.and
       (f.systematicGovernanceStrengthened.and
         f.preventionEffectivenessImproved).not⟩

theorem art172_breach_iff (f : NonPointAreaFacts) :
    art172AreaGovernance.expected f = .established ↔
      f.prominentAgriculturalNonPointArea = .established ∧
        (f.systematicGovernanceStrengthened = .negated ∨
         f.preventionEffectivenessImproved = .negated) := by
  simp only [art172AreaGovernance, FactStatus.and_eq_established_iff,
    not_eq_established_iff, and_eq_negated_iff]

/-- 非农业面源污染突出区域不触发第172条特别治理要求。 -/
theorem art172_non_prominent_no_trigger (f : NonPointAreaFacts)
    (h : f.prominentAgriculturalNonPointArea = .negated) :
    art172AreaGovernance.expected f = .negated := by
  simp [art172AreaGovernance, h, FactStatus.and]

/-! ## 七、第173条：重金属污染防治重点地区、重点行业、地方政府方案与企业义务 -/

/-- 第173条前段确定程序的事实。`competentEcoDepartment` 与
`jointlyWithRelevantDepartments` 核对法定主体及共同确定；确定重点地区、重点行业
和报国务院批准分别核实。 -/
@[legal_model] structure HeavyMetalDesignationFacts where
  competentEcoDepartment : FactStatus
  jointlyWithRelevantDepartments : FactStatus
  determinedKeyAreas : FactStatus
  determinedKeyIndustries : FactStatus
  reportedForStateCouncilApproval : FactStatus
  stateCouncilApproved : FactStatus
  deriving DecidableEq, Repr

/-- 第173条前段确定程序输出：第一项为确定、报告程序违反；第二项为经国务院批准后
重点地区、重点行业指定的有效成立条件。未报批或未获批准不影响程序违反与有效指定
分别判断。 -/
@[legal_model] def art173Designation :
    LegalModel (HeavyMetalDesignationFacts → FactStatus × FactStatus) :=
  ⟨{ source := art173
     methods := [.literal, .systematic]
     conclusion := "国务院生态环境主管部门会同有关部门确定重金属污染防治重点地区和重点行业并报国务院批准。主体成立而未确定重点地区、重点行业或未报批时程序违反成立；仅当主体、共同确定、两项确定、报批与国务院批准均成立时，指定依法有效。"
     scopeNote := "仅核第173条前段的确定、报批、批准程序与有效指定条件；不判断重点地区、重点行业的具体名单、审批期限或其他机关职权。"
     assumptions := ["“确定”与“报国务院批准”分别作为程序要件；国务院批准是有效指定的必要条件，但未获批准不当然等同于生态环境主管部门程序违反。"]
     externalFacts := ["是否由国务院生态环境主管部门会同有关部门确定；是否已确定重点地区和重点行业；是否报国务院批准；国务院是否批准。"] },
   fun f =>
     let procedureScope :=
       f.competentEcoDepartment.and f.jointlyWithRelevantDepartments
     let determinationSteps :=
       f.determinedKeyAreas.and
         (f.determinedKeyIndustries.and f.reportedForStateCouncilApproval)
     (procedureScope.and determinationSteps.not,
       procedureScope.and (determinationSteps.and f.stateCouncilApproved))⟩

theorem art173_designation_procedure_iff (f : HeavyMetalDesignationFacts) :
    (art173Designation.expected f).1 = .established ↔
      f.competentEcoDepartment = .established ∧
        f.jointlyWithRelevantDepartments = .established ∧
        (f.determinedKeyAreas = .negated ∨
         f.determinedKeyIndustries = .negated ∨
         f.reportedForStateCouncilApproval = .negated) := by
  simp only [art173Designation, FactStatus.and_eq_established_iff,
    not_eq_established_iff, and_eq_negated_iff]
  constructor
  · rintro ⟨⟨hc, hj⟩, h1 | h2 | h3⟩
    · exact ⟨hc, hj, Or.inl h1⟩
    · exact ⟨hc, hj, Or.inr (Or.inl h2)⟩
    · exact ⟨hc, hj, Or.inr (Or.inr h3)⟩
  · rintro ⟨hc, hj, h1 | h2 | h3⟩
    · exact ⟨⟨hc, hj⟩, Or.inl h1⟩
    · exact ⟨⟨hc, hj⟩, Or.inr (Or.inl h2)⟩
    · exact ⟨⟨hc, hj⟩, Or.inr (Or.inr h3)⟩

theorem art173_designation_effective_iff (f : HeavyMetalDesignationFacts) :
    (art173Designation.expected f).2 = .established ↔
      f.competentEcoDepartment = .established ∧
        f.jointlyWithRelevantDepartments = .established ∧
        f.determinedKeyAreas = .established ∧
        f.determinedKeyIndustries = .established ∧
        f.reportedForStateCouncilApproval = .established ∧
        f.stateCouncilApproved = .established := by
  simp only [art173Designation, FactStatus.and_eq_established_iff]
  constructor
  · rintro ⟨⟨hc, hj⟩, ⟨⟨hr, ⟨hi, hs⟩⟩, ha⟩⟩
    exact ⟨hc, hj, hr, hi, hs, ha⟩
  · rintro ⟨hc, hj, hr, hi, hs, ha⟩
    exact ⟨⟨hc, hj⟩, ⟨⟨hr, ⟨hi, hs⟩⟩, ha⟩⟩

/-- 国务院未批准时，第173条前段的重点地区、重点行业指定不能有效成立。 -/
theorem art173_designation_requires_approval (f : HeavyMetalDesignationFacts)
    (h : f.stateCouncilApproved ≠ .established) :
    (art173Designation.expected f).2 ≠ .established := by
  intro hEff
  obtain ⟨_, _, _, _, _, happroved⟩ :=
    (art173_designation_effective_iff f).mp hEff
  exact h happroved

/-- 第173条中段地方政府方案事实。`keyAreaLocalGovernment` 涵盖重点地区所在
设区的市级以上地方人民政府；“按照国家规定”作为转致内容外部核定。 -/
@[legal_model] structure HeavyMetalPlanFacts where
  keyAreaLocalGovernment : FactStatus
  planCompiled : FactStatus
  planImplemented : FactStatus
  deriving DecidableEq, Repr

/-- 第173条中段：重点地区所在设区的市级以上地方人民政府应当按照国家规定组织
编制并实施重金属污染防治方案。主体成立且编制或实施任一项确定未做到时违反成立。 -/
@[legal_model] def art173LocalPlan :
    LegalModel (HeavyMetalPlanFacts → FactStatus) :=
  ⟨{ source := art173
     methods := [.literal, .systematic]
     conclusion := "重点地区所在设区的市级以上地方人民政府应当组织编制并实施重金属污染防治方案；主体成立且编制或实施任一项确定未做到时职责违反成立。"
     scopeNote := "仅核第173条中段地方人民政府组织编制与实施方案职责；不判断“国家规定”的具体内容、重点地区边界、经费安排，也不将本职责转给企业。"
     assumptions := ["“重点地区所在设区的市级以上地方人民政府”按主体资格外部核定；编制与实施两项并列。"]
     externalFacts := ["主体是否为重点地区所在设区的市级以上地方人民政府；是否组织编制重金属污染防治方案；是否组织实施。"] },
   fun f =>
     f.keyAreaLocalGovernment.and
       (f.planCompiled.and f.planImplemented).not⟩

theorem art173_local_plan_breach_iff (f : HeavyMetalPlanFacts) :
    art173LocalPlan.expected f = .established ↔
      f.keyAreaLocalGovernment = .established ∧
        (f.planCompiled = .negated ∨ f.planImplemented = .negated) := by
  simp only [art173LocalPlan, FactStatus.and_eq_established_iff,
    not_eq_established_iff, and_eq_negated_iff]

/-- 非重点地区或非设区的市级以上地方人民政府不因第173条中段承担编制实施职责。 -/
theorem art173_local_plan_non_scope (f : HeavyMetalPlanFacts)
    (h : f.keyAreaLocalGovernment = .negated) :
    art173LocalPlan.expected f = .negated := by
  simp [art173LocalPlan, h, FactStatus.and]

/-- 第173条后段重点行业企业事实。`keyIndustryEnterprise` 按重点行业企业身份核定；
隐患排查整治与防治重金属污染措施两项义务分别判断。 -/
@[legal_model] structure KeyIndustryFacts where
  keyIndustryEnterprise : FactStatus
  periodicHiddenDangerInvestigationRectification : FactStatus
  effectiveHeavyMetalPrevention : FactStatus
  deriving DecidableEq, Repr

/-- 第173条后段重点行业企业两项义务：定期开展隐患排查整治；采取有效措施防治重金属污染。
两项分别输出违反状态；主体不成立时两项均不因本款触发。 -/
@[legal_model] def art173KeyIndustry :
    LegalModel (KeyIndustryFacts → FactStatus × FactStatus) :=
  ⟨{ source := art173
     methods := [.literal, .systematic]
     conclusion := "重点行业企业应当定期开展隐患排查整治，并采取有效措施防治重金属污染；主体成立且排查整治确定未定期开展、或防治措施确定未采取时，各自违反成立。"
     scopeNote := "仅核第173条后段重点行业企业的隐患排查整治与重金属污染防治两项义务；不判断重点行业具体范围、排查频次、整治验收标准或处罚，也不混同其他法律中的安全生产隐患排查。"
     assumptions := ["“重点行业企业”由外部核定是否属于按同条前段程序确定并报国务院批准的重点行业企业；是否限于重点地区内企业留待法学复核。", "“定期开展隐患排查整治”与“采取有效措施防治重金属污染”作为并列义务分别判断。"]
     externalFacts := ["主体是否属于重点行业企业；是否定期开展隐患排查整治；是否采取有效措施防治重金属污染。"] },
   fun f =>
     (f.keyIndustryEnterprise.and
        f.periodicHiddenDangerInvestigationRectification.not,
      f.keyIndustryEnterprise.and f.effectiveHeavyMetalPrevention.not)⟩

theorem art173_key_industry_investigation_iff (f : KeyIndustryFacts) :
    (art173KeyIndustry.expected f).1 = .established ↔
      f.keyIndustryEnterprise = .established ∧
        f.periodicHiddenDangerInvestigationRectification = .negated := by
  simp [art173KeyIndustry, FactStatus.and_eq_established_iff, not_eq_established_iff]

theorem art173_key_industry_prevention_iff (f : KeyIndustryFacts) :
    (art173KeyIndustry.expected f).2 = .established ↔
      f.keyIndustryEnterprise = .established ∧
        f.effectiveHeavyMetalPrevention = .negated := by
  simp [art173KeyIndustry, FactStatus.and_eq_established_iff, not_eq_established_iff]

/-- 非重点行业企业不因第173条后段承担两项企业义务。 -/
theorem art173_key_industry_non_enterprise_no_duty (f : KeyIndustryFacts)
    (h : f.keyIndustryEnterprise = .negated) :
    (art173KeyIndustry.expected f).1 = .negated ∧
      (art173KeyIndustry.expected f).2 = .negated := by
  simp [art173KeyIndustry, h, FactStatus.and]

/-- 重点行业企业成立但隐患排查整治与防治措施均未查明时，两项违反均保持未定。 -/
theorem art173_key_industry_unknown (f : KeyIndustryFacts)
    (he : f.keyIndustryEnterprise = .established)
    (hi : f.periodicHiddenDangerInvestigationRectification = .undetermined)
    (hp : f.effectiveHeavyMetalPrevention = .undetermined) :
    (art173KeyIndustry.expected f).1 = .undetermined ∧
      (art173KeyIndustry.expected f).2 = .undetermined := by
  simp [art173KeyIndustry, he, hi, hp, FactStatus.and, FactStatus.not]

end CnLaw.Semantics.Ecology.EcologicalCode.AgriRuralPollution
