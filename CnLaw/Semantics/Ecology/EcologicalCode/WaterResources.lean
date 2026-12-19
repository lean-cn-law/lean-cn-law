import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国生态环境法典》水资源开发保护、地下水与节约用水

## 法源与版本
- 官方法名：《中华人民共和国生态环境法典》
- 法律标识：`cn_07_001`（2026-08-15 施行）
- 文本核对：仓库锚点 `lexifina/china-law@8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f`
  的 `法律/生态环境法典/第0782条.md` 至 `第0793条.md`；下列引文逐字照录对应款原文。
- 本模块只建模现行法典条文，不形式化被法典替代的旧单行法；第792条转致《中华人民共和国水法》，
  本模块不为被转致规范作实体判断。

## 已建模条款与阅读导航
1. **第784条：规划、调度中的合理流量、合理水位与自然净化能力**（`reasonableMaintenance`），
   以及干旱和半干旱地区生态用水需要（`aridEcologicalWater`）。合理流量、合理水位与
   “充分考虑”均为开放标准，由外部核定。
2. **第786条第3款：地下水储备动用禁令及两类法定例外**（`reserveProhibition`）。
   特殊干旱年份、重大突发事件任一成立即排除禁令；例外未查明时保持未定。
3. **第788条第1款：规划编制与重大建设项目布局的水资源、防洪适应性和科学论证**
   （`waterCompatibility`）。科学与开放判断外部核定；第2款制度建设不在本模块展开。
4. **第793条第3款：建设项目节水措施方案与节水设施“三同时”**（`waterSavingConstruction`）。
   新建、扩建、改建项目适用；项目类型未定时不推定适用或不适用。
5. **第793条第6款：特定用水优先使用符合标准要求的再生水**（`reclaimedPriority`）。
   “等用水”为开放范围，由外部残余认定；“优先使用”不作绝对禁止理解。是否存在
   “符合标准要求的再生水可供使用”要件存在两种未核验候选读法（`reclaimedPriorityReadingA`
   与 `reclaimedPriorityReadingB`，并列保留于 `reclaimedPriorityCandidates`），对外违反判断
   以共识模型 `reclaimedPriority` 为准：两读法一致时取共同三值结果，分歧或未定时保持未定，
   不单独选定任一读法，也不将该争点定性为立法缺陷。

## 共用口径与边界
- 事实与法律条件统一使用 `FactStatus`（成立、否定、未定）；不用未查到证据代替否定认定。
- 本模块不判断行政职权、具体标准数值、供水管网配套、水量分配比例或处罚后果；
  这些事实须由外部核定或由其他条文处理。
- 公开定理只证明模型结论及其边界，不表示已完成独立法学复核或权威解释确认。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.WaterResources

open CnLaw
open CnLaw.Organization

/-! ## 第784条：合理流量、合理水位、自然净化与生态用水 -/

@[legal_source] def art784 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", 784, "1"⟩
  quotation := "制定水资源开发、利用规划和调度水资源时，应当保障维持江河的合理流量和湖泊、水库以及地下水的合理水位，维护水体的自然净化能力。在干旱和半干旱地区开发、利用水资源，应当充分考虑生态用水需要。"

/-- 第784条第一句的两类行为。其他行为与未核定行为不混同为规划或调度。 -/
@[legal_model, legal_non_action] inductive WaterActivity where
  | planning | dispatching | other | unknown
  deriving DecidableEq

attribute [legal_auxiliary "不属于制定水资源开发、利用规划或调度水资源的其他行为"] WaterActivity.other
attribute [legal_auxiliary "行为类型尚未核定的证据状态，原文未列作行为类别"] WaterActivity.unknown

@[legal_model] def listedWaterActivities : LegalModel (List WaterActivity) :=
  ⟨{ source := art784
     methods := [.literal]
     conclusion := "本句适用于制定水资源开发、利用规划和调度水资源两类行为。"
     scopeNote := "仅列第一句启动合理流量、合理水位保障义务的行为类型。"
     externalFacts := ["具体活动属于制定规划还是调度水资源。"] },
   [.planning, .dispatching]⟩

@[legal_model] def waterActivityTerms : LegalModel.EnumerationMapping listedWaterActivities where
  entries := [("制定水资源开发、利用规划", [.planning]), ("调度水资源", [.dispatching])]

/-- 第784条提到的四类水体：江河适用合理流量，湖泊、水库、地下水适用合理水位。 -/
@[legal_model, legal_non_action] inductive WaterBody where
  | river | lake | reservoir | groundwater
  deriving DecidableEq

@[legal_model] def listedWaterBodies : LegalModel (List WaterBody) :=
  ⟨{ source := art784
     methods := [.literal]
     conclusion := "明列江河、湖泊、水库、地下水四类水体，分别对应合理流量或合理水位。"
     scopeNote := "仅列本句明示水体类别，不把其他水域自动纳入。"
     externalFacts := ["受规划或调度影响的具体水体类别。"] },
   [.river, .lake, .reservoir, .groundwater]⟩

@[legal_model] def waterBodyTerms : LegalModel.EnumerationMapping listedWaterBodies where
  entries := [("江河", [.river]), ("湖泊", [.lake]), ("水库", [.reservoir]), ("地下水", [.groundwater])]

/-- 按水体类别选择应保障的合理流量或合理水位。 -/
@[legal_model] def waterBodyLimitMet (b : WaterBody) (reasonableFlow reasonableLevel : FactStatus) : FactStatus :=
  match b with
  | .river => reasonableFlow
  | .lake => reasonableLevel
  | .reservoir => reasonableLevel
  | .groundwater => reasonableLevel

/-- 仅对规划、调度行为适用；其他行为排除，未核定行为待核。 -/
@[legal_model] def waterActivityCovered (a : WaterActivity) : FactStatus :=
  match a with
  | .planning => .established
  | .dispatching => .established
  | .other => .negated
  | .unknown => .undetermined

/-- 第784条第一句：合理流量或水位与自然净化能力均为独立要求。 -/
@[legal_model] def reasonableMaintenance :
    LegalModel (WaterActivity → WaterBody → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art784
     methods := [.literal, .systematic]
     conclusion := "制定规划或调度水资源时，须保障江河合理流量，或湖泊、水库、地下水合理水位，并维护水体自然净化能力；任一要求已否定即不能认定为全面履行。"
     scopeNote := "仅核第一句。合理流量、合理水位、自然净化能力为开放标准，不设统一数值，由外部核定。合理流量或水位与自然净化能力并列，不作为可相互替代的弹簧条款。"
     externalFacts := ["行为属于制定规划或调度水资源。", "江河合理流量或湖泊、水库、地下水合理水位是否达到。", "水体自然净化能力是否得到维护。"] },
   fun a b flow level purification =>
     (waterActivityCovered a).and ((waterBodyLimitMet b flow level).and purification)⟩

theorem flow_level_iff (a : WaterActivity) (b : WaterBody)
    (flow level purification : FactStatus) :
    reasonableMaintenance.expected a b flow level purification = .established ↔
      (a = .planning ∨ a = .dispatching) ∧
      ((b = .river ∧ flow = .established) ∨ (b ≠ .river ∧ level = .established)) ∧
      purification = .established := by
  cases a <;> cases b <;> cases flow <;> cases level <;> cases purification <;> decide

/-- 干旱和半干旱地区开发、利用水资源时的生态用水考虑要求；输出适用性与违反判断。 -/
@[legal_model] def aridEcologicalWater :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := art784
     methods := [.literal]
     conclusion := "在干旱和半干旱地区开发、利用水资源时，应充分考虑生态用水需要；是否属于干旱或半干旱地区与是否充分考虑分别核定。"
     scopeNote := "仅核第二句。充分考虑为开放判断，不设最低生态水量、比例或时间表；不把非适用地区视为已违反。"
     externalFacts := ["开发、利用水资源所在地是否属于干旱和半干旱地区。", "是否已充分考虑生态用水需要。"] },
   fun arid considered => (arid, arid.and considered.not)⟩

theorem arid_consideration_required (considered : FactStatus) :
    (aridEcologicalWater.expected .established considered).2 = considered.not ∧
    (aridEcologicalWater.expected .negated considered).2 = .negated := by
  cases considered <;> decide

/-! ## 第786条第3款：地下水储备动用禁令与例外 -/

@[legal_source] def art786p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", 786, "3"⟩
  quotation := "国家建立地下水储备制度。除特殊干旱年份以及发生重大突发事件外，不得动用地下水储备。"

/-- 地下水储备禁用的两项法定例外。 -/
@[legal_model, legal_non_action] inductive ReserveException where
  | specialDrought | majorEmergency
  deriving DecidableEq

@[legal_model] def reserveExceptions : LegalModel (List ReserveException) :=
  ⟨{ source := art786p3
     methods := [.literal]
     conclusion := "特殊干旱年份与发生重大突发事件并列作为动用禁令的例外。"
     scopeNote := "仅限第786条第3款地下水储备动用；不把例外解释为一般授权当然成立，也不省略储备身份与动用事实。"
     externalFacts := ["是否属于特殊干旱年份。", "是否发生重大突发事件。"] },
   [.specialDrought, .majorEmergency]⟩

@[legal_model] def reserveExceptionTerms : LegalModel.EnumerationMapping reserveExceptions where
  entries := [("特殊干旱年份", [.specialDrought]), ("重大突发事件", [.majorEmergency])]

/-- 两项例外任一成立即足以排除禁令。 -/
@[legal_model] def reserveExceptionState (e : ReserveException → FactStatus) : FactStatus :=
  (reserveExceptions.expected.map e).foldr FactStatus.or .negated

/-- 储备身份、动用事实与例外状态合取；例外已否定时才成立违反。 -/
@[legal_model] def reserveViolation (isReserve actualUse : FactStatus)
    (e : ReserveException → FactStatus) : FactStatus :=
  isReserve.and (actualUse.and (reserveExceptionState e).not)

@[legal_model] def reserveProhibition :
    LegalModel (FactStatus → FactStatus → (ReserveException → FactStatus) → FactStatus) :=
  ⟨{ source := art786p3
     methods := [.literal, .systematic]
     conclusion := "除特殊干旱年份以及发生重大突发事件外，不得动用地下水储备；两项例外均不成立时，储备对象已核定且实际动用的，违反禁令成立。"
     scopeNote := "禁止有法定例外，不按绝对禁止建模。两例外任一成立或事实未核实均不能认定违反。是否属于储备、是否动用及例外情形均须外部核定。"
     externalFacts := ["标的属于地下水储备。", "发生了动用地下水储备的事实。", "是否属于特殊干旱年份或发生重大突发事件。"] },
   reserveViolation⟩

/-- 地下水储备两项例外的展开式。
不标注 legal_auxiliary：定理引用已绑定的 legal_model 定义。 -/
private theorem reserve_exception_state_eq (e : ReserveException → FactStatus) :
    reserveExceptionState e = (e .specialDrought).or ((e .majorEmergency).or .negated) := by
  simp [reserveExceptionState, reserveExceptions]

/-- 两项地下水储备例外的三值合取，供第786条第3款证明复用。
不标注 legal_auxiliary：定理引用已绑定的 legal_model 定义。 -/
private theorem reserve_exception_state_negated_iff (e : ReserveException → FactStatus) :
    reserveExceptionState e = .negated ↔
      e .specialDrought = .negated ∧ e .majorEmergency = .negated := by
  rw [reserve_exception_state_eq]
  cases e .specialDrought <;> cases e .majorEmergency <;> simp [FactStatus.or]

theorem reserve_violation_iff (isReserve actualUse : FactStatus)
    (e : ReserveException → FactStatus) :
    reserveProhibition.expected isReserve actualUse e = .established ↔
      isReserve = .established ∧ actualUse = .established ∧
        e .specialDrought = .negated ∧ e .majorEmergency = .negated := by
  have hnot (s : FactStatus) : s.not = .established ↔ s = .negated := by
    cases s <;> decide
  simp only [reserveProhibition, reserveViolation, FactStatus.and_eq_established_iff]
  rw [hnot (reserveExceptionState e), reserve_exception_state_negated_iff]

/-- 已成立任何一项例外时，即便储备身份与动用事实成立，也不成立违反。 -/
theorem reserve_exception_defeats (e : ReserveException → FactStatus)
    (hground : e .specialDrought = .established ∨ e .majorEmergency = .established) :
    reserveProhibition.expected .established .established e = .negated := by
  have hstate : reserveExceptionState e = .established := by
    rw [reserve_exception_state_eq]
    rcases hground with h | h
    · cases e .majorEmergency <;> simp [FactStatus.or, h]
    · rw [h]
      cases e .specialDrought <;> simp [FactStatus.or]
  simp [reserveProhibition, reserveViolation, hstate, FactStatus.not, FactStatus.and]

/-- 一项例外未核实、另一项已否定时，保持未定而非推定违反。 -/
theorem reserve_pending_exception (e : ReserveException → FactStatus)
    (hd : e .specialDrought = .undetermined) (he : e .majorEmergency = .negated) :
    reserveProhibition.expected .established .established e = .undetermined := by
  have hstate : reserveExceptionState e = .undetermined := by
    rw [reserve_exception_state_eq, hd, he]
    decide
  simp [reserveProhibition, reserveViolation, hstate, FactStatus.and, FactStatus.not]

/-! ## 第788条第1款：规划、重大建设项目布局的水资源适应性与科学论证 -/

@[legal_source] def art788p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", 788, "1"⟩
  quotation := "国民经济和社会发展规划、国土空间总体规划的编制以及重大建设项目的布局，应当与当地水资源条件和防洪要求相适应，并进行科学论证。"

/-- 第788条第1款明列的规划编制与重大建设项目布局类型。 -/
@[legal_model, legal_non_action] inductive PlanScope where
  | economicSocialPlan | territorialSpatialPlan | majorProjectLayout | other | unknown
  deriving DecidableEq

attribute [legal_auxiliary "不属于本款明列规划编制或重大建设项目布局的其他事项"] PlanScope.other
attribute [legal_auxiliary "事项类型尚未核定的证据状态，原文未列作事项类别"] PlanScope.unknown

@[legal_model] def listedPlanScopes : LegalModel (List PlanScope) :=
  ⟨{ source := art788p1
     methods := [.literal]
     conclusion := "本款明列国民经济和社会发展规划、国土空间总体规划的编制以及重大建设项目布局。"
     scopeNote := "仅列本款适用事项，不扩展至一般建设项目的全部布局审查。"
     externalFacts := ["具体规划或项目布局属于哪一明列类别。"] },
   [.economicSocialPlan, .territorialSpatialPlan, .majorProjectLayout]⟩

@[legal_model] def planScopeTerms : LegalModel.EnumerationMapping listedPlanScopes where
  entries := [("国民经济和社会发展规划", [.economicSocialPlan]),
              ("国土空间总体规划", [.territorialSpatialPlan]),
              ("重大建设项目", [.majorProjectLayout])]

@[legal_model] def planScopeCovered (s : PlanScope) : FactStatus :=
  match s with
  | .unknown => .undetermined
  | _ => if s ∈ listedPlanScopes.expected then .established else .negated

/-- 三项适应性/科学性条件的合取；任一已否定即违反，任一未定则保持未定。 -/
@[legal_model] def waterCompatibilityViolation (s : PlanScope)
    (water flood demonstration : FactStatus) : FactStatus :=
  (planScopeCovered s).and ((water.and (flood.and demonstration)).not)

@[legal_model] def waterCompatibility :
    LegalModel (PlanScope → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art788p1
     methods := [.literal, .systematic]
     conclusion := "明列规划编制与重大建设项目布局，须同时与当地水资源条件、防洪要求相适应并进行科学论证；任一条件已否定即违反，未核实者保持未定。"
     scopeNote := "仅核第1款。“相适应”“科学论证”为开放判断，由外部核定，不设统一阈值或论证清单。第2款水资源论证制度建设不在此代为展开。"
     externalFacts := ["规划或项目布局类型。", "是否与当地水资源条件相适应。", "是否与防洪要求相适应。", "是否进行科学论证。"] },
   waterCompatibilityViolation⟩

theorem water_assessment_breach_iff (s : PlanScope)
    (water flood demonstration : FactStatus) :
    waterCompatibility.expected s water flood demonstration = .established ↔
      (s = .economicSocialPlan ∨ s = .territorialSpatialPlan ∨ s = .majorProjectLayout) ∧
      (water = .negated ∨ flood = .negated ∨ demonstration = .negated) := by
  cases s <;> cases water <;> cases flood <;> cases demonstration <;> decide

/-- 水资源与防洪均已相适应时，科学论证仍为必要条件；不能以其他两项达标替代。 -/
theorem scientific_demonstration_required (s : PlanScope)
    (water flood demonstration : FactStatus)
    (hs : s ∈ listedPlanScopes.expected)
    (hw : water = .established) (hf : flood = .established) :
    waterCompatibility.expected s water flood demonstration = .negated ↔
      demonstration = .established := by
  cases s <;> cases water <;> cases flood <;> cases demonstration <;>
    simp_all [waterCompatibility, waterCompatibilityViolation, planScopeCovered,
      listedPlanScopes, FactStatus.and, FactStatus.not]

/-! ## 第793条第3款：节水措施方案与节水设施“三同时” -/

@[legal_source] def art793p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", 793, "3"⟩
  quotation := "新建、扩建、改建建设项目应当制定节水措施方案，配套建设节水设施。节水设施应当与主体工程同时设计、同时施工、同时投产使用。"

/-- 第793条第3款明列的新建、扩建、改建项目类型。 -/
@[legal_model, legal_non_action] inductive ProjectKind where
  | newBuild | expansion | alteration | other | unknown
  deriving DecidableEq

attribute [legal_auxiliary "不属于本款明列新建、扩建、改建项目的其他项目类别"] ProjectKind.other
attribute [legal_auxiliary "项目类型尚未核定的证据状态，原文未列作项目类别"] ProjectKind.unknown

@[legal_model] def listedProjects : LegalModel (List ProjectKind) :=
  ⟨{ source := art793p3
     methods := [.literal]
     conclusion := "本款以新建、扩建、改建限定负担节水措施方案、节水设施与三同时义务的建设项目。"
     scopeNote := "仅列第793条第3款项目类型，不据此判断其他条款或违法责任。" },
   [.newBuild, .expansion, .alteration]⟩

@[legal_model] def projectKindTerms : LegalModel.EnumerationMapping listedProjects where
  entries := [("新建", [.newBuild]), ("扩建", [.expansion]), ("改建", [.alteration])]

@[legal_model] def projectCovered (p : ProjectKind) : FactStatus :=
  match p with
  | .unknown => .undetermined
  | _ => if p ∈ listedProjects.expected then .established else .negated

/-- 五项义务合取：制定方案、配套建设设施、同时设计、同时施工、同时投产使用。 -/
@[legal_model] def waterSavingDuty (p : ProjectKind)
    (plan facilities designSync constructionSync commissioningSync : FactStatus) :
    FactStatus × FactStatus :=
  let met := plan.and (facilities.and (designSync.and (constructionSync.and commissioningSync)))
  (projectCovered p, (projectCovered p).and met.not)

@[legal_model] def waterSavingConstruction :
    LegalModel (ProjectKind → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := art793p3
     methods := [.literal, .systematic]
     conclusion := "新建、扩建、改建项目应制定节水措施方案、配套建设节水设施，并使节水设施与主体工程同时设计、同时施工、同时投产使用；五项要求合取，任一已否定即不能认定全面履行。"
     scopeNote := "仅核第793条第3款。三同时按设计、施工、投产使用三阶段分别核验，不把某一阶段同步代替其他阶段。项目类型未定时保留未定；其他类型排除。第4、5、6款另核。"
     externalFacts := ["项目属于新建、扩建或改建。", "是否已制定节水措施方案、配套建设节水设施。", "设计、施工、投产使用是否分别与主体工程同时。"] },
   waterSavingDuty⟩

@[legal_auxiliary "三值否定成立的等价式"]
private theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值合取被否定的析取等价式"]
private theorem and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

theorem water_saving_breach_iff (p : ProjectKind)
    (plan facilities designSync constructionSync commissioningSync : FactStatus) :
    (waterSavingConstruction.expected p plan facilities designSync constructionSync
        commissioningSync).2 = .established ↔
      (p = .newBuild ∨ p = .expansion ∨ p = .alteration) ∧
      (plan = .negated ∨ facilities = .negated ∨ designSync = .negated ∨
        constructionSync = .negated ∨ commissioningSync = .negated) := by
  cases p with
  | newBuild | expansion | alteration =>
      simp [waterSavingConstruction, waterSavingDuty, projectCovered, listedProjects,
        FactStatus.and_eq_established_iff, not_eq_established_iff, and_eq_negated_iff]
  | other =>
      simp [waterSavingConstruction, waterSavingDuty, projectCovered, listedProjects,
        FactStatus.and]
  | unknown =>
      have h := (FactStatus.and_undetermined_not_established
        (plan.and (facilities.and (designSync.and (constructionSync.and commissioningSync)))).not).2
      simp [waterSavingConstruction, waterSavingDuty, projectCovered, h]

/-- 项目类型未核定时，即使已见某项义务瑕疵，也不能确定构成第793条第3款违反。 -/
theorem unknown_project_not_established
    (plan facilities designSync constructionSync commissioningSync : FactStatus) :
    (waterSavingConstruction.expected .unknown plan facilities designSync constructionSync
        commissioningSync).1 = .undetermined ∧
      (waterSavingConstruction.expected .unknown plan facilities designSync constructionSync
        commissioningSync).2 ≠ .established := by
  constructor
  · rfl
  · have h := (FactStatus.and_undetermined_not_established
      (plan.and (facilities.and (designSync.and (constructionSync.and commissioningSync)))).not).2
    simpa [waterSavingConstruction, waterSavingDuty, projectCovered] using h

/-! ## 第793条第6款：优先使用符合标准要求的再生水 -/

@[legal_source] def art793p6 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", 793, "6"⟩
  quotation := "县级以上地方人民政府应当全面推进节水型城市建设。城市绿化、道路清扫、车辆冲洗、建筑施工以及生态景观等用水，应当优先使用符合标准要求的再生水。"

/-- 第793条第6款明列的五类用水；“等”保留开放残余。 -/
@[legal_model, legal_non_action] inductive PriorityUse where
  | greening | roadCleaning | vehicleWashing | construction | ecologicalLandscape
  | otherUse | unknownUse
  deriving DecidableEq

attribute [legal_auxiliary "原文“等用水”的开放残余，须由外部核定是否属于同类用水"] PriorityUse.otherUse
attribute [legal_auxiliary "用水类别尚未核定的证据状态，原文未列作明列类别"] PriorityUse.unknownUse

@[legal_model] def listedPriorityUses : LegalModel (List PriorityUse) :=
  ⟨{ source := art793p6
     methods := [.literal]
     conclusion := "本款明列城市绿化、道路清扫、车辆冲洗、建筑施工、生态景观五类用水，并以“等”保留开放范围。"
     scopeNote := "仅列明示五类用水；其他同类用水是否纳入由外部残余认定，不从“等”字自动授权或排除。"
     externalFacts := ["具体用水是否属于明列五类或其他同类用水。"] },
   [.greening, .roadCleaning, .vehicleWashing, .construction, .ecologicalLandscape]⟩

@[legal_model] def priorityUseTerms : LegalModel.EnumerationMapping listedPriorityUses where
  entries := [("城市绿化", [.greening]), ("道路清扫", [.roadCleaning]),
              ("车辆冲洗", [.vehicleWashing]), ("建筑施工", [.construction]),
              ("生态景观", [.ecologicalLandscape])]

/-- 一次具体用水及其外部核定事实。`residual` 只用于“等用水”的开放残余。 -/
@[legal_model] structure ReclaimedPriorityFacts where
  use : PriorityUse
  residual : FactStatus
  /-- 符合标准要求的再生水可供该用水使用；标准与供应事实由外部核定。 -/
  compliantReclaimedAvailable : FactStatus
  /-- 该用水实际使用了符合标准要求的再生水；部分或混合使用程度另由外部核定。 -/
  usesCompliantReclaimed : FactStatus
  deriving DecidableEq

@[legal_model] def priorityUseInScope (u : PriorityUse) (residual : FactStatus) : FactStatus :=
  match u with
  | .otherUse => residual
  | .unknownUse => .undetermined
  | _ => if u ∈ listedPriorityUses.expected then .established else .negated

@[legal_model] def priorityInScope (f : ReclaimedPriorityFacts) : FactStatus :=
  priorityUseInScope f.use f.residual

@[legal_auxiliary "并列候选读法一致时取共同三值结果，冲突或未定时保持未定"]
private def consensusStatus : FactStatus → FactStatus → FactStatus
  | .established, .established => .established
  | .negated, .negated => .negated
  | _, _ => .undetermined

@[legal_auxiliary "三值共识结果成立的充要条件，供第793条第6款共识模型证明"]
private theorem consensusStatus_established_iff (a b : FactStatus) :
    consensusStatus a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值共识结果否定的充要条件，供第793条第6款共识模型证明"]
private theorem consensusStatus_negated_iff (a b : FactStatus) :
    consensusStatus a b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

/-- 读法A：以符合标准要求的再生水可供使用为违反要件。并列候选读法之一，未经有权解释确认。 -/
@[legal_model] def reclaimedPriorityReadingA :
    LegalModel (ReclaimedPriorityFacts → FactStatus) :=
  ⟨{ source := art793p6
     methods := [.literal, .systematic]
     conclusion := "读法A将“符合标准要求的再生水可供使用”作为优先使用违反的要件：属于适用范围、合格再生水可供使用且未使用时，才成立违反。"
     scopeNote := "并列候选读法之一，status 为 unverified，不作现行唯一规则；不将可供使用要件争点定性为立法缺陷。"
     assumptions := ["以不符合标准要求的再生水替代，不视为满足优先使用要求。", "部分使用、混合使用或备用供水的履行程度由外部核定。"]
     externalFacts := ["用水类别及开放残余认定。", "符合标准要求的再生水是否可供该用水使用。", "该用水是否实际使用符合标准要求的再生水。"] },
   fun f => (priorityInScope f).and
     (f.compliantReclaimedAvailable.and f.usesCompliantReclaimed.not)⟩

/-- 读法B：不以符合标准要求的再生水可供使用为违反要件；可行性另作抗辩或裁量。并列候选读法之一，未经有权解释确认。 -/
@[legal_model] def reclaimedPriorityReadingB :
    LegalModel (ReclaimedPriorityFacts → FactStatus) :=
  ⟨{ source := art793p6
     methods := [.literal]
     conclusion := "读法B按文义直接要求优先使用：属于适用范围且未使用符合标准要求的再生水即成立违反，不把可供使用列为条文要件。"
     scopeNote := "并列候选读法之一，status 为 unverified，不作现行唯一规则；可行性抗辩不纳入本条字面要件，仍待法学复核。"
     assumptions := ["以不符合标准要求的再生水替代，不视为满足优先使用要求。", "部分使用、混合使用或备用供水的履行程度由外部核定。"]
     externalFacts := ["用水类别及开放残余认定。", "该用水是否实际使用符合标准要求的再生水。"] },
   fun f => (priorityInScope f).and f.usesCompliantReclaimed.not⟩

@[legal_auxiliary "第793条第6款两种候选读法的未核验候选解释投影"]
private def reclaimedPriorityCandidate (id : String)
    (reading : LegalModel (ReclaimedPriorityFacts → FactStatus))
    (methods : List Interpretation.Method) (scope : String) :
    Interpretation.Candidate ReclaimedPriorityFacts where
  id := id
  provisionId := "cn_07_001:2026-08-15:793.6"
  methods := methods
  basis := { kind := .statutoryText,
             sourceTitle := "中华人民共和国生态环境法典第七百九十三条第六款",
             effectiveDate := some 20260815, scopeNote := scope }
  status := .unverified
  applies := fun f => priorityInScope f = .established ∧
    f.usesCompliantReclaimed = .negated
  holds := fun f => reading.expected f = .established

/-- 两种候选读法并列，不作为现行唯一规则；两读法一致时由共识模型取共同结果。 -/
@[legal_model] def reclaimedPriorityCandidates :
    LegalModel (Interpretation.Candidate ReclaimedPriorityFacts ×
      Interpretation.Candidate ReclaimedPriorityFacts) :=
  ⟨{ source := art793p6
     methods := [.literal, .systematic]
     conclusion := "对属于适用范围且未使用符合标准要求的再生水，是否以合格再生水可供使用为违反要件，并列保留两种候选读法供复核。"
     scopeNote := "仅列读法A与读法B，二者 status 均为 unverified；两读法一致时由共识模型取共同结果，冲突或未定时保持未定，不指定优先读法，不将争点定性为立法缺陷。"
     externalFacts := ["实际争议中合格再生水是否可供使用。"] },
   (reclaimedPriorityCandidate "793.6.availability-element" reclaimedPriorityReadingA
      [.literal, .systematic] "优先使用以存在符合标准要求且可供使用的再生水为条件。",
    reclaimedPriorityCandidate "793.6.availability-not-element" reclaimedPriorityReadingB
      [.literal] "文义直接要求优先使用，不把可供使用列为条文要件；可行性另作抗辩或裁量。")⟩

/-- 共识模型：两读法一致时取共同三值结果，冲突或未定时保持未定。对外违反判断以本模型为准，不单独选定读法A或读法B。 -/
@[legal_model] def reclaimedPriority :
    LegalModel (ReclaimedPriorityFacts → FactStatus) :=
  ⟨{ source := art793p6
     methods := [.literal, .systematic]
     conclusion := "读法A与读法B并列且均未核验时：只有两读法共同成立的结果才成立，共同否定时才否定；两读法分歧或事实未定时保持未定。对外违反判断不单独选定读法A或读法B。"
     scopeNote := "仅核第6款第二句。共识结果不将读法A（可供使用要件）或读法B作为唯一现行规则。“优先使用”不作绝对禁止使用其他水源理解；不规定比例、管网配套或供水保障标准；不将可供使用要件争点定性为立法缺陷。"
     assumptions := ["以不符合标准要求的再生水替代，不视为满足优先使用要求。", "部分使用、混合使用或备用供水的履行程度由外部核定，不把任何使用量当作当然充分。"]
     externalFacts := ["用水类别及开放残余认定。", "符合标准要求的再生水是否可供该用水使用。", "该用水是否实际使用符合标准要求的再生水。"] },
   fun f => consensusStatus (reclaimedPriorityReadingA.expected f)
     (reclaimedPriorityReadingB.expected f)⟩

/-- 读法A下，仅在适用范围、合格再生水可供使用且未使用时成立违反。 -/
theorem reclaimed_priority_readA_iff (f : ReclaimedPriorityFacts) :
    reclaimedPriorityReadingA.expected f = .established ↔
      priorityInScope f = .established ∧
      f.compliantReclaimedAvailable = .established ∧
      f.usesCompliantReclaimed = .negated := by
  simp [reclaimedPriorityReadingA, FactStatus.and_eq_established_iff, not_eq_established_iff]

/-- 读法B下，只要属于适用范围且未使用合格再生水即成立违反，不以可供使用为要件。 -/
theorem reclaimed_priority_readB_iff (f : ReclaimedPriorityFacts) :
    reclaimedPriorityReadingB.expected f = .established ↔
      priorityInScope f = .established ∧
      f.usesCompliantReclaimed = .negated := by
  simp [reclaimedPriorityReadingB, FactStatus.and_eq_established_iff, not_eq_established_iff]

/-- 共识下违反成立当且仅当两读法共同成立：适用范围成立、合格再生水可供使用且未使用。 -/
theorem reclaimed_priority_violation_iff (f : ReclaimedPriorityFacts) :
    reclaimedPriority.expected f = .established ↔
      priorityInScope f = .established ∧
      f.compliantReclaimedAvailable = .established ∧
      f.usesCompliantReclaimed = .negated := by
  simp only [reclaimedPriority, consensusStatus_established_iff,
    reclaimed_priority_readA_iff, reclaimed_priority_readB_iff]
  constructor
  · intro h
    exact h.1
  · intro h
    exact ⟨h, ⟨h.1, h.2.2⟩⟩

/-- 共识下违反否定当且仅当两读法共同否定：不属于适用范围，或已使用符合标准要求的再生水。 -/
theorem reclaimed_priority_consensus_negated_iff (f : ReclaimedPriorityFacts) :
    reclaimedPriority.expected f = .negated ↔
      priorityInScope f = .negated ∨
      f.usesCompliantReclaimed = .established := by
  have hnot (s : FactStatus) : s.not = .negated ↔ s = .established := by
    cases s <;> decide
  simp only [reclaimedPriority, consensusStatus_negated_iff,
    reclaimedPriorityReadingA, reclaimedPriorityReadingB, and_eq_negated_iff, hnot]
  constructor
  · intro h
    exact h.2
  · intro h
    refine ⟨?_, h⟩
    rcases h with hA | hC
    · exact Or.inl hA
    · exact Or.inr (Or.inr hC)

/-- 适用范围成立、未使用合格再生水而合格再生水不可供使用时，两读法分歧，共识结果保持未定。 -/
theorem reclaimed_priority_consensus_unavailable_pending (f : ReclaimedPriorityFacts)
    (hscope : priorityInScope f = .established)
    (hused : f.usesCompliantReclaimed = .negated)
    (havail : f.compliantReclaimedAvailable = .negated) :
    reclaimedPriority.expected f = .undetermined := by
  have hA : reclaimedPriorityReadingA.expected f = .negated := by
    simp [reclaimedPriorityReadingA, hscope, hused, havail, FactStatus.and, FactStatus.not]
  have hB : reclaimedPriorityReadingB.expected f = .established := by
    simp [reclaimedPriorityReadingB, hscope, hused, FactStatus.and, FactStatus.not]
  simp [reclaimedPriority, consensusStatus, hA, hB]

/-- “等用水”的开放残余直接决定适用范围；残余未定时共识结果保持未定。 -/
theorem other_use_open_iff (residual : FactStatus) :
    let f : ReclaimedPriorityFacts :=
      { use := .otherUse, residual := residual,
        compliantReclaimedAvailable := .established, usesCompliantReclaimed := .negated }
    priorityInScope f = residual ∧ reclaimedPriority.expected f = residual := by
  cases residual <;> decide

/-- 合格再生水不可供使用而使用其他水源时，两候选读法产生不同结论。 -/
theorem priority_candidates_disagree :
    (reclaimedPriorityCandidates.expected.1).status = .unverified ∧
    (reclaimedPriorityCandidates.expected.2).status = .unverified ∧
    (reclaimedPriorityCandidates.expected.1).isCurrent = false ∧
    (reclaimedPriorityCandidates.expected.2).isCurrent = false ∧
    Interpretation.DisagreeOn
      (fun f : ReclaimedPriorityFacts =>
        priorityInScope f = .established ∧ f.usesCompliantReclaimed = .negated)
      (reclaimedPriorityCandidates.expected.1).holds
      (reclaimedPriorityCandidates.expected.2).holds := by
  let f : ReclaimedPriorityFacts :=
    { use := .greening, residual := .negated,
      compliantReclaimedAvailable := .negated, usesCompliantReclaimed := .negated }
  have hs1 : (reclaimedPriorityCandidates.expected.1).status = .unverified := by decide
  have hs2 : (reclaimedPriorityCandidates.expected.2).status = .unverified := by decide
  have hscope : priorityInScope f = .established := by decide
  have hnotused : f.usesCompliantReclaimed = .negated := by decide
  have hcurrent1 : (reclaimedPriorityCandidates.expected.1).isCurrent = false := by decide
  have hcurrent2 : (reclaimedPriorityCandidates.expected.2).isCurrent = false := by decide
  have hA : reclaimedPriorityReadingA.expected f = .negated := by decide
  have hB : reclaimedPriorityReadingB.expected f = .established := by decide
  have h1 : ¬ (reclaimedPriorityCandidates.expected.1).holds f := by
    show reclaimedPriorityReadingA.expected f ≠ .established
    rw [hA]
    decide
  have h2 : (reclaimedPriorityCandidates.expected.2).holds f := by
    show reclaimedPriorityReadingB.expected f = .established
    exact hB
  refine ⟨hs1, hs2, hcurrent1, hcurrent2,
    ⟨f, ⟨hscope, hnotused⟩, Or.inr ⟨h2, h1⟩⟩⟩

-- 候选读法只在同时满足“属于适用范围”且“未使用合格再生水”时适用；不能把合取改成析取。
example :
    let f : ReclaimedPriorityFacts :=
      { use := .greening, residual := .negated,
        compliantReclaimedAvailable := .established,
        usesCompliantReclaimed := .established }
    ¬ (reclaimedPriorityCandidates.expected.1).applies f ∧
      ¬ (reclaimedPriorityCandidates.expected.2).applies f := by
  intro f
  have h1 : ¬ (reclaimedPriorityCandidates.expected.1).applies f := by
    intro h
    change priorityInScope f = .established ∧ f.usesCompliantReclaimed = .negated at h
    have huses : f.usesCompliantReclaimed = .negated := h.2
    change FactStatus.established = FactStatus.negated at huses
    cases huses
  have h2 : ¬ (reclaimedPriorityCandidates.expected.2).applies f := by
    intro h
    change priorityInScope f = .established ∧ f.usesCompliantReclaimed = .negated at h
    have huses : f.usesCompliantReclaimed = .negated := h.2
    change FactStatus.established = FactStatus.negated at huses
    cases huses
  exact ⟨h1, h2⟩

-- 法源定位回归：条款项号不得与本模块引文绑定漂移。
example :
    [art784, art786p3, art788p1, art793p3, art793p6].map
        (fun src => (src.provision.article, src.provision.paragraph)) =
      [(784, "1"), (786, "3"), (788, "1"), (793, "3"), (793, "6")] := by
  decide

end CnLaw.Semantics.Ecology.EcologicalCode.WaterResources
