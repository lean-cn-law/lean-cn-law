import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国生态环境法典》电磁辐射污染防治核心规则（第653–664条）

《中华人民共和国生态环境法典》2026-08-15 施行；全国法律目录标识 `cn_07_001`。
条文取自仓库锚点 `lexifina/china-law@8cfb75cfc5`（`法律/生态环境法典/第0XXX条.md`）。

本模块建模第653条定义、第658条分类、第659条第1、2款、第660条、第661条、
第662条、第663条、第664条。第654–657条（监督管理、规划、质量标准与产品限值）
及第665–666条（政府调查评估责任与职业病防治转致）本批未展开，见双语映射文档。

模型口径：`FactStatus` 表示证实、否定与未核定三值；未查明不作为否定，也不推定违法。
国家电磁辐射排放标准、设施类别划分、合理性判断、“按照国家规定”的适用措施、防护距离
和人口密集区域等开放概念均保留外部核定，不自行设定数值阈值。各条“不满足”仅指本条
义务未获满足，不直接等同于行政处罚责任成立。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.ElectromagneticRadiation
open CnLaw CnLaw.Organization

/-! ## 三值逻辑辅助引理 -/

@[legal_auxiliary "三值逻辑等式变换，供各条义务满足与不满足条件证明复用"]
private theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值逻辑等式变换，供各条义务满足与不满足条件证明复用"]
private theorem not_eq_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

@[legal_auxiliary "三值逻辑合取为否定当且仅当至少一项为否定"]
private theorem and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑析取为证实当且仅当至少一项为证实"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑合取为否定当且仅当某一项为否定，支撑逐项义务缺陷判定"]
private theorem all_eq_negated_iff (xs : List FactStatus) :
    FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated := by
  induction xs with
  | nil => simp [FactStatus.all]
  | cons x xs ih =>
    rw [FactStatus.all, and_eq_negated_iff, ih]
    constructor
    · rintro (hx | ⟨y, hy, hyneg⟩)
      · exact ⟨x, by simp, hx⟩
      · exact ⟨y, by simp [hy], hyneg⟩
    · rintro ⟨y, hy, hyneg⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Or.inl hyneg
      · exact Or.inr ⟨y, hy, hyneg⟩

/-- 适用前提已成立而义务满足状态为否定时，本款义务不满足成立；任一项未核定则保留未定。 -/
@[legal_auxiliary "由适用前提与义务满足状态组合出义务不满足状态，供各条模型复用"]
private theorem duty_unsatisfied_iff (applies satisfied : FactStatus) :
    (applies.and satisfied.not = .established) ↔
      applies = .established ∧ satisfied = .negated := by
  rw [FactStatus.and_eq_established_iff, not_eq_established_iff]

/-! ## 第653条：电磁辐射污染的定义 -/

@[legal_source] def art653 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", 653, "1"⟩
  quotation := "本法所称电磁辐射污染，是指人类活动产生的超过国家电磁辐射排放标准的非电离辐射。"

/-- 电磁辐射污染的三项构成特征须同时成立：人类活动产生、超过国家电磁辐射排放标准、非电离辐射。
排放标准本身不在条文中给出数值，是否超标由外部核定。 -/
@[legal_model] def pollution :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art653
     methods := [.literal]
     conclusion := "第653条以三个并列特征界定电磁辐射污染：人类活动产生、超过国家电磁辐射排放标准、非电离辐射。"
     scopeNote := "仅判断是否属于本法所称电磁辐射污染；自然源、未超过国家排放标准或非非电离辐射均不成立。标准数值与是否超标须外部核定。"
     externalFacts := ["是否由人类活动产生、是否超过国家电磁辐射排放标准、是否属于非电离辐射。"] },
   fun humanMade aboveStandard nonIonizing =>
     humanMade.and (aboveStandard.and nonIonizing)⟩

/-- 定义的正反边界：三项均证实才成立污染；任一项被否定即不成立。未核定不成立。 -/
theorem pollution_status_iff (humanMade aboveStandard nonIonizing : FactStatus) :
    (pollution.expected humanMade aboveStandard nonIonizing = .established ↔
      humanMade = .established ∧ aboveStandard = .established ∧
        nonIonizing = .established) ∧
    (pollution.expected humanMade aboveStandard nonIonizing = .negated ↔
      humanMade = .negated ∨ aboveStandard = .negated ∨ nonIonizing = .negated) := by
  constructor
  · simp [pollution, FactStatus.and_eq_established_iff]
  · simp [pollution, and_eq_negated_iff]

/-! ## 第658条：电磁辐射设施的三类分类 -/

@[legal_model, legal_non_action] inductive FacilityClass where
  | first
  | second
  | third
  deriving DecidableEq, Repr

@[legal_source] def art658 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", 658, "1"⟩
  quotation := "国家对电磁辐射设施实行分类管理，根据电磁辐射排放水平及其对周边环境的影响，将电磁辐射设施分为一类电磁辐射设施、二类电磁辐射设施、三类电磁辐射设施。具体办法由国务院生态环境主管部门会同有关部门制定。"

@[legal_model] def facilityClasses : LegalModel (List FacilityClass) :=
  ⟨{ source := art658
     methods := [.literal]
     conclusion := "第658条明列一类、二类、三类电磁辐射设施，三类并列且无兜底类别。"
     scopeNote := "仅列三种法定类别；具体分类办法由国务院生态环境主管部门会同有关部门制定，具体设施归类及类别认定属外部核定，本模型不设排放或影响阈值。" },
   [.first, .second, .third]⟩

@[legal_model] def facilityClassTerms : LegalModel.EnumerationMapping facilityClasses where
  entries := [("一类电磁辐射设施", [.first]), ("二类电磁辐射设施", [.second]),
    ("三类电磁辐射设施", [.third])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 三类分类为封闭列举：任一法定类别值均属于第658条明列的设施类别。 -/
theorem facility_classes_cover (c : FacilityClass) : c ∈ facilityClasses.expected := by
  cases c <;> decide

/-! ## 第659条：运行单位的布局预防与配套防治设施义务 -/

@[legal_source] def art659p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", 659, "1"⟩
  quotation := "运行电磁辐射设施的企业事业单位应当优化布局，合理安排电磁辐射设施，采取有效措施，防止、减轻电磁辐射污染。"

@[legal_model] structure GeneralPreventionFacts where
  operating : FactStatus
  layoutOptimized : FactStatus
  facilitiesReasonablyArranged : FactStatus
  effectiveMeasures : FactStatus

/-- 第659条第1款：运行电磁辐射设施的单位应同时优化布局、合理安排设施并采取有效措施。
“优化”“合理”“有效”为开放标准，分别外部核定；不加入实际已发生污染的结果要件。 -/
@[legal_model] def generalPrevention :
    LegalModel (GeneralPreventionFacts → FactStatus × FactStatus) :=
  ⟨{ source := art659p1
     methods := [.literal]
     conclusion := "运行电磁辐射设施的企业事业单位应当优化布局、合理安排电磁辐射设施、采取有效措施，三项要求并列。"
     scopeNote := "仅核对第659条第1款；布局优化、安排合理与措施有效均须外部核定。防止、减轻污染是义务目的，不以实际污染结果为适用前提，也不把未查明事实当作未履行。"
     externalFacts := ["是否运行电磁辐射设施；布局是否优化、设施安排是否合理、措施是否有效。"] },
   fun f =>
     let applies := f.operating
     let satisfied := f.layoutOptimized.and
       (f.facilitiesReasonablyArranged.and f.effectiveMeasures)
     (applies, applies.and satisfied.not)⟩

/-- 第659条第1款的适用前提与本款义务不满足的充要条件：任一项被否定即不满足。 -/
theorem general_prevention_iff (f : GeneralPreventionFacts) :
    ((generalPrevention.expected f).1 = .established ↔
      f.operating = .established) ∧
    ((generalPrevention.expected f).2 = .established ↔
      f.operating = .established ∧
        (f.layoutOptimized = .negated ∨
          f.facilitiesReasonablyArranged = .negated ∨
          f.effectiveMeasures = .negated)) := by
  constructor
  · simp [generalPrevention]
  · simp [generalPrevention, duty_unsatisfied_iff, and_eq_negated_iff]

@[legal_source] def art659p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", 659, "2"⟩
  quotation := "运行电磁辐射设施的企业事业单位，应当按照国家规定配套建设电磁辐射污染防治设施，并保证污染防治设施正常运行。"

@[legal_model] structure SupportingFacilityFacts where
  operating : FactStatus
  builtAsRequired : FactStatus
  normallyOperating : FactStatus

/-- 第659条第2款：配套建设污染防治设施并保证正常运行，两项均须满足。
“按照国家规定”所要求的建设标准由外部核定。 -/
@[legal_model] def supportingFacilities :
    LegalModel (SupportingFacilityFacts → FactStatus × FactStatus) :=
  ⟨{ source := art659p2
     methods := [.literal]
     conclusion := "运行电磁辐射设施的企业事业单位应当配套建设电磁辐射污染防治设施，并保证其正常运行，两项为并列义务。"
     scopeNote := "仅核对本款配套建设及正常运行义务；具体建设要求按国家规定外部核定。未运行设施时本款不适用，但不排除其他法定义务。"
     externalFacts := ["是否运行电磁辐射设施；是否按国家规定配套建设污染防治设施；设施是否正常运行。"] },
   fun f =>
     let applies := f.operating
     let satisfied := f.builtAsRequired.and f.normallyOperating
     (applies, applies.and satisfied.not)⟩

/-- 第659条第2款：配套建设或正常运行任一被否定，即构成该款义务不满足。 -/
theorem supporting_facilities_iff (f : SupportingFacilityFacts) :
    ((supportingFacilities.expected f).1 = .established ↔
      f.operating = .established) ∧
    ((supportingFacilities.expected f).2 = .established ↔
      f.operating = .established ∧
        (f.builtAsRequired = .negated ∨ f.normallyOperating = .negated)) := by
  constructor
  · simp [supportingFacilities]
  · simp [supportingFacilities, duty_unsatisfied_iff, and_eq_negated_iff]

/-! ## 第660条：一类、二类设施的防治措施与自行监测记录报告义务 -/

@[legal_model, legal_action] inductive PreventionMeasure where
  | powerControl
  | directionAdjust
  | emergencyBrake
  | shielding
  | grounding
  | isolation
  deriving DecidableEq, Repr

@[legal_source] def art660 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", 660, "1"⟩
  quotation := "运行一类、二类电磁辐射设施的企业事业单位，应当按照国家规定采取发射功率控制、发射方向调整、紧急制动、屏蔽、接地、隔离等电磁辐射污染防治措施，开展自行监测，保存原始监测记录，监测结果定期向生态环境主管部门报告。"

@[legal_model] def preventionMeasures : LegalModel (List PreventionMeasure) :=
  ⟨{ source := art660
     methods := [.literal]
     conclusion := "第660条明列发射功率控制、发射方向调整、紧急制动、屏蔽、接地、隔离六类防治措施，并以“等”保留其他措施。"
     scopeNote := "仅识别明列措施类型；各项措施是否按国家规定应当适用于特定设施，以及“等”所及的其他措施，均须外部核定。" },
   [.powerControl, .directionAdjust, .emergencyBrake, .shielding, .grounding, .isolation]⟩

@[legal_model] def preventionMeasureTerms : LegalModel.EnumerationMapping preventionMeasures where
  entries := [("发射功率控制", [.powerControl]), ("发射方向调整", [.directionAdjust]),
    ("紧急制动", [.emergencyBrake]), ("屏蔽", [.shielding]), ("接地", [.grounding]),
    ("隔离", [.isolation])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 六类防治措施统一归入“采取措施”这一共享上位行为，不表示彼此可替代。 -/
@[legal_model] def preventionMeasureActions :
    LegalModel (PreventionMeasure → List Shared.ActionVocabulary.Action) :=
  ⟨{ source := art660
     methods := [.literal]
     conclusion := "六类均为运行一类、二类设施单位应采取的电磁辐射污染防治措施，属于采取措施的行为。"
     scopeNote := "共享 takeMeasure 仅表达采取措施的上位动作，不决定具体措施是否适用，也不表示六类措施互相替代。" },
   fun _ => [.takeMeasure]⟩

/-- 第660条输入事实。`measureApplicable` 表示按国家规定该项明列措施是否适用于本设施；
`measureTaken` 表示是否已采取；`otherMeasuresSatisfied` 表示“等”所及其他适用措施是否满足。
监测、保存原始记录、定期报告分别核定。 -/
@[legal_model] structure Article660Facts where
  operating : FactStatus
  classFacts : FacilityClass → FactStatus
  measureApplicable : PreventionMeasure → FactStatus
  measureTaken : PreventionMeasure → FactStatus
  otherMeasuresSatisfied : FactStatus
  selfMonitored : FactStatus
  originalRecords : FactStatus
  reported : FactStatus

/-- 明列措施中，每一项在“应适用而未采取”时为否定；不适用或已采取不产生缺陷。
其余适用措施由 `otherMeasuresSatisfied` 单独核定。 -/
@[legal_model] def article660MeasureSatisfied (f : Article660Facts) : FactStatus :=
  (FactStatus.all (preventionMeasures.expected.map fun m =>
    (f.measureApplicable m).not.or (f.measureTaken m))).and
    f.otherMeasuresSatisfied

/-- 自行监测、保存原始监测记录、定期报告三项均须满足。 -/
@[legal_model] def article660MonitoringSatisfied (f : Article660Facts) : FactStatus :=
  f.selfMonitored.and (f.originalRecords.and f.reported)

/-- 第660条：仅适用于运行一类或二类电磁辐射设施的单位；三类设施不触发本条义务。
措施、监测记录报告任一部分不满足，即本条规定义务不满足。 -/
@[legal_model] def article660 :
    LegalModel (Article660Facts → FactStatus × FactStatus) :=
  ⟨{ source := art660
     methods := [.literal, .systematic]
     conclusion := "运行一类、二类设施的单位应按国家规定采取防治措施，开展自行监测、保存原始监测记录并定期向生态环境主管部门报告。"
     scopeNote := "仅核对第660条；一类、二类设施另行适用第661条一类设施特别要求。措施清单附“等”字且以“按照国家规定”为限，具体适用措施与其余要求外部核定，不把未查明当作未采取。"
     assumptions := ["“按照国家规定”及“等”所及措施是否适用由外部核定；无其他适用要求时 otherMeasuresSatisfied 可核定为成立。"]
     externalFacts := ["是否运行电磁辐射设施及所属类别；每项明列措施是否适用、是否已采取；其余适用措施是否满足；是否自行监测、保存原始记录并定期报告。"] },
   fun f =>
     let applies := f.operating.and ((f.classFacts .first).or (f.classFacts .second))
     let satisfied := (article660MeasureSatisfied f).and (article660MonitoringSatisfied f)
     (applies, applies.and satisfied.not)⟩

/-- 第660条的适用前提仅覆盖运行一类或二类设施的单位。 -/
theorem article660_applicability_iff (f : Article660Facts) :
    (article660.expected f).1 = .established ↔
      f.operating = .established ∧
        (f.classFacts .first = .established ∨ f.classFacts .second = .established) := by
  simp [article660, FactStatus.and_eq_established_iff, or_eq_established_iff]

/-- 第660条义务不满足的充要条件：适用前提成立，且存在应适用而未采取的明列措施，
或其余措施不满足，或监测、保存记录、定期报告任一项被否定。 -/
theorem article660_unsatisfied_iff (f : Article660Facts) :
    (article660.expected f).2 = .established ↔
      f.operating = .established ∧
      (f.classFacts .first = .established ∨ f.classFacts .second = .established) ∧
      (((∃ m ∈ preventionMeasures.expected,
          f.measureApplicable m = .established ∧ f.measureTaken m = .negated) ∨
        f.otherMeasuresSatisfied = .negated) ∨
       f.selfMonitored = .negated ∨ f.originalRecords = .negated ∨
         f.reported = .negated) := by
  have hElem : ∀ m : PreventionMeasure,
      ((f.measureApplicable m).not.or (f.measureTaken m) = .negated) ↔
        (f.measureApplicable m = .established ∧
          f.measureTaken m = .negated) := by
    intro m
    rw [FactStatus.or_eq_negated_iff, not_eq_negated_iff]
  have hMap :
      (∃ x ∈ preventionMeasures.expected.map fun m =>
          (f.measureApplicable m).not.or (f.measureTaken m), x = .negated) ↔
        ∃ m ∈ preventionMeasures.expected,
          (f.measureApplicable m).not.or (f.measureTaken m) = .negated := by
    simp [List.mem_map]
  have hMeasure : article660MeasureSatisfied f = .negated ↔
      (∃ m ∈ preventionMeasures.expected,
        f.measureApplicable m = .established ∧ f.measureTaken m = .negated) ∨
        f.otherMeasuresSatisfied = .negated := by
    rw [article660MeasureSatisfied, and_eq_negated_iff, all_eq_negated_iff, hMap]
    simp only [hElem]
  have hMonitoring : article660MonitoringSatisfied f = .negated ↔
      f.selfMonitored = .negated ∨ f.originalRecords = .negated ∨
        f.reported = .negated := by
    simp [article660MonitoringSatisfied, and_eq_negated_iff]
  simp only [article660]
  rw [duty_unsatisfied_iff, FactStatus.and_eq_established_iff, or_eq_established_iff,
    and_eq_negated_iff, hMeasure, hMonitoring]
  constructor
  · rintro ⟨⟨hOp, hClass⟩, hRest⟩
    exact ⟨hOp, hClass, hRest⟩
  · rintro ⟨hOp, hClass, hRest⟩
    exact ⟨⟨hOp, hClass⟩, hRest⟩

/-- 三类设施不属于第660条“一类、二类”范围，本条适用前提与不满足状态均为否定。
这不表示三类设施不承担第659条等其他条款义务。 -/
theorem article660_class3_not_covered (f : Article660Facts)
    (hFirst : f.classFacts .first = .negated)
    (hSecond : f.classFacts .second = .negated) :
    (article660.expected f).1 = .negated ∧
      (article660.expected f).2 = .negated := by
  have hAndLeft : ∀ x : FactStatus, FactStatus.negated.and x = .negated := by
    intro x; cases x <;> rfl
  have hAndRight : ∀ x : FactStatus, x.and FactStatus.negated = .negated := by
    intro x; cases x <;> rfl
  have hOr : (FactStatus.negated.or FactStatus.negated) = .negated := rfl
  constructor <;> simp [article660, hFirst, hSecond, hOr, hAndLeft, hAndRight]

/-! ## 第661条：一类设施运行特别防治义务与新建改扩建避让义务 -/

@[legal_source] def art661 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", 661, "1"⟩
  quotation := "运行一类电磁辐射设施的企业事业单位，应当按照国家规定设置警示标识、采取设置围栏防止公众近距离接触等电磁辐射污染防治措施。新建、改建、扩建一类电磁辐射设施应当避让人口密集区域。"

@[legal_model, legal_action] inductive BuildKind where
  | newlyBuilt
  | rebuilt
  | expanded
  deriving DecidableEq, Repr

@[legal_model] def buildKinds : LegalModel (List BuildKind) :=
  ⟨{ source := art661
     methods := [.literal]
     conclusion := "第661条第二句明列新建、改建、扩建三类建设情形。"
     scopeNote := "仅列三类建设情形；既有设施运营不属本句范围，不得由本句扩大为对既有设施的选址禁令。" },
   [.newlyBuilt, .rebuilt, .expanded]⟩

@[legal_model] def buildKindTerms : LegalModel.EnumerationMapping buildKinds where
  entries := [("新建", [.newlyBuilt]), ("改建", [.rebuilt]), ("扩建", [.expanded])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 新建、改建、扩建统一归入实施建设这一上位行为，不改变三者适用同一避让义务。 -/
@[legal_model] def buildKindActions :
    LegalModel (BuildKind → List Shared.ActionVocabulary.Action) :=
  ⟨{ source := art661
     methods := [.literal]
     conclusion := "三类均为对一类电磁辐射设施实施建设的行为。"
     scopeNote := "共享 conduct 仅表达建设行为的上位概念，不表示三种建设情形法律后果不同。" },
   fun _ => [.conduct]⟩

@[legal_model] structure Class1OperatingFacts where
  operating : FactStatus
  classFacts : FacilityClass → FactStatus
  warningSignsSet : FactStatus
  closeContactMeasures : FactStatus

/-- 第661条第一句：仅运行一类设施的单位负有设置警示标识及采取防止公众近距离接触措施
（如设置围栏等，须按国家规定并外部核定）的义务；二类、三类设施不适用本句。 -/
@[legal_model] def class1Operating :
    LegalModel (Class1OperatingFacts → FactStatus × FactStatus) :=
  ⟨{ source := art661
     methods := [.literal]
     conclusion := "运行一类电磁辐射设施的单位应按国家规定设置警示标识，并采取设置围栏等防止公众近距离接触的防治措施。"
     scopeNote := "仅核对第一句对一类设施运行环节的特别要求；围栏为示例而非唯一形式，“等”所及措施及合理防护方式外部核定。二类、三类设施不因本句承担该义务，但不排除其他条款要求。"
     externalFacts := ["是否运行电磁辐射设施及所属类别；是否按国家规定设置警示标识；是否采取防止公众近距离接触的措施。"] },
   fun f =>
     let applies := f.operating.and (f.classFacts .first)
     let satisfied := f.warningSignsSet.and f.closeContactMeasures
     (applies, applies.and satisfied.not)⟩

/-- 第661条第一句的适用前提与不满足条件：仅一类设施运行单位适用，
警示标识或防止近距离接触措施任一项被否定即不满足。 -/
theorem class1_operating_iff (f : Class1OperatingFacts) :
    ((class1Operating.expected f).1 = .established ↔
      f.operating = .established ∧ f.classFacts .first = .established) ∧
    ((class1Operating.expected f).2 = .established ↔
      f.operating = .established ∧ f.classFacts .first = .established ∧
        (f.warningSignsSet = .negated ∨ f.closeContactMeasures = .negated)) := by
  constructor
  · simp [class1Operating, FactStatus.and_eq_established_iff]
  · simp only [class1Operating]
    rw [duty_unsatisfied_iff, FactStatus.and_eq_established_iff, and_eq_negated_iff]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩,
      fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

@[legal_model] structure Class1ConstructionFacts where
  isBuildProject : FactStatus
  buildKind : BuildKind
  classFacts : FacilityClass → FactStatus
  avoidsDenselyPopulated : FactStatus

/-- 第661条第二句：新建、改建、扩建一类电磁辐射设施应避让人口密集区域。
三类建设情形共享同一义务；既有设施运行或二类、三类设施不触发本句。 -/
@[legal_model] def class1Construction :
    LegalModel (Class1ConstructionFacts → FactStatus × FactStatus) :=
  ⟨{ source := art661
     methods := [.literal]
     conclusion := "新建、改建、扩建一类电磁辐射设施应当避让人口密集区域，三类建设情形均适用同一避让要求。"
     scopeNote := "仅核对第二句建设选址避让义务；“人口密集区域”和是否实际避让须外部核定，不发明人口密度阈值。既有设施、二类或三类设施不适用本句，不从前句或本句扩张出其他禁止。"
     externalFacts := ["是否属于新建、改建、扩建项目及其类别；设施所属类别；是否位于或避让人口密集区域。"] },
   fun f =>
     let listed := if f.buildKind ∈ buildKinds.expected then f.isBuildProject else .negated
     let applies := listed.and (f.classFacts .first)
     (applies, applies.and f.avoidsDenselyPopulated.not)⟩

/-- 第661条第二句：三类建设情形均需在项目成立且属一类设施时履行避让义务；
未避让被否定时义务不满足。 -/
theorem class1_construction_iff (f : Class1ConstructionFacts) :
    ((class1Construction.expected f).1 = .established ↔
      f.isBuildProject = .established ∧ f.classFacts .first = .established) ∧
    ((class1Construction.expected f).2 = .established ↔
      f.isBuildProject = .established ∧ f.classFacts .first = .established ∧
        f.avoidsDenselyPopulated = .negated) := by
  have hk : f.buildKind ∈ buildKinds.expected := by
    cases f.buildKind <;> decide
  constructor
  · simp [class1Construction, hk, FactStatus.and_eq_established_iff]
  · simp only [class1Construction, hk, ↓reduceIte]
    rw [duty_unsatisfied_iff, FactStatus.and_eq_established_iff]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩,
      fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

/-- 非建设情形或非一类设施不触发第661条第二句避让义务；本条不自行扩张禁止范围。 -/
theorem class1_construction_out_of_scope (f : Class1ConstructionFacts)
    (hScope : f.isBuildProject = .negated ∨ f.classFacts .first = .negated) :
    (class1Construction.expected f).1 = .negated ∧
      (class1Construction.expected f).2 = .negated := by
  have hk : f.buildKind ∈ buildKinds.expected := by
    cases f.buildKind <;> decide
  have hAndLeft : ∀ x : FactStatus, FactStatus.negated.and x = .negated := by
    intro x; cases x <;> rfl
  have hAndRight : ∀ x : FactStatus, x.and FactStatus.negated = .negated := by
    intro x; cases x <;> rfl
  rcases hScope with hProject | hClass
  · constructor <;> simp [class1Construction, hk, hProject, hAndLeft]
  · constructor <;> simp [class1Construction, hk, hClass, hAndLeft, hAndRight]

/-! ## 第662条：排污许可证中电磁辐射信息的记载义务 -/

@[legal_model, legal_non_action] inductive PermitItem where
  | operatingFrequency
  | emissionPower
  | fieldStrength
  | superpositionImpact
  deriving DecidableEq, Repr

@[legal_source] def art662 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", 662, "1"⟩
  quotation := "实行排污许可管理的运行电磁辐射设施的企业事业单位的排污许可证中应当记载电磁辐射设施的工作频率、发射功率、场强以及电磁辐射叠加影响情况等信息。"

@[legal_model] def permitItems : LegalModel (List PermitItem) :=
  ⟨{ source := art662
     methods := [.literal]
     conclusion := "第662条明列排污许可证应记载工作频率、发射功率、场强以及电磁辐射叠加影响情况，并以“等”保留其他法定信息。"
     scopeNote := "仅识别明列应记载事项；是否实行排污许可管理、许可证是否已核发及“等”所及其他应记载信息均须外部核定。" },
   [.operatingFrequency, .emissionPower, .fieldStrength, .superpositionImpact]⟩

@[legal_model] def permitItemTerms : LegalModel.EnumerationMapping permitItems where
  entries := [("工作频率", [.operatingFrequency]), ("发射功率", [.emissionPower]),
    ("场强", [.fieldStrength]), ("电磁辐射叠加影响情况", [.superpositionImpact])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 第662条输入事实。`recorded` 记录每项明列信息是否已载入排污许可证；
`otherItemsRecorded` 记录“等”所及其他应记载信息是否已记载。 -/
@[legal_model] structure PermitRecordFacts where
  operating : FactStatus
  permitManaged : FactStatus
  recorded : PermitItem → FactStatus
  otherItemsRecorded : FactStatus

/-- 明列信息逐项记载且其余应记载信息已记载时，许可证记载事项要求满足。 -/
@[legal_model] def permitRecordSatisfied (f : PermitRecordFacts) : FactStatus :=
  (FactStatus.all (permitItems.expected.map f.recorded)).and f.otherItemsRecorded

/-- 第662条：仅对实行排污许可管理且运行电磁辐射设施的单位核对许可证记载内容。
是否应核发许可证、无证排污等另依排污许可法律法规判断，不由本条推出。 -/
@[legal_model] def permitRecord :
    LegalModel (PermitRecordFacts → FactStatus × FactStatus) :=
  ⟨{ source := art662
     methods := [.literal]
     conclusion := "实行排污许可管理的运行电磁辐射设施单位，其排污许可证应记载工作频率、发射功率、场强以及电磁辐射叠加影响情况等信息。"
     scopeNote := "仅核对许可证应记载事项是否齐全；不判断许可证是否应当核发、是否实际有效或无证排污责任。记载叠加影响情况属于信息披露义务，不替代第664条等实体防治义务。"
     externalFacts := ["是否运行电磁辐射设施、是否实行排污许可管理；各项明列信息是否记载于许可证；其他应记载信息是否已记载。"] },
   fun f =>
     let applies := f.operating.and f.permitManaged
     let satisfied := permitRecordSatisfied f
     (applies, applies.and satisfied.not)⟩

/-- 第662条的适用前提为运行设施且实行排污许可管理。 -/
theorem permit_record_applicability_iff (f : PermitRecordFacts) :
    (permitRecord.expected f).1 = .established ↔
      f.operating = .established ∧ f.permitManaged = .established := by
  simp [permitRecord, FactStatus.and_eq_established_iff]

/-- 第662条记载义务不满足的充要条件：适用前提成立，且任一明列事项或其余应记载事项
被否定。未查明记载情况时不能确认义务不满足。 -/
theorem permit_record_unsatisfied_iff (f : PermitRecordFacts) :
    (permitRecord.expected f).2 = .established ↔
      f.operating = .established ∧ f.permitManaged = .established ∧
        ((∃ i ∈ permitItems.expected, f.recorded i = .negated) ∨
          f.otherItemsRecorded = .negated) := by
  have hMap :
      (∃ x ∈ permitItems.expected.map f.recorded, x = .negated) ↔
        ∃ i ∈ permitItems.expected, f.recorded i = .negated := by
    simp [List.mem_map]
  have hSatisfied : permitRecordSatisfied f = .negated ↔
      (∃ i ∈ permitItems.expected, f.recorded i = .negated) ∨
        f.otherItemsRecorded = .negated := by
    rw [permitRecordSatisfied, and_eq_negated_iff, all_eq_negated_iff, hMap]
  simp only [permitRecord]
  rw [duty_unsatisfied_iff, FactStatus.and_eq_established_iff, hSatisfied]
  constructor
  · rintro ⟨⟨hOp, hManaged⟩, hRest⟩
    exact ⟨hOp, hManaged, hRest⟩
  · rintro ⟨hOp, hManaged, hRest⟩
    exact ⟨⟨hOp, hManaged⟩, hRest⟩

/-! ## 第663条：移动式信息发射设施的防护距离与防护措施 -/

@[legal_source] def art663 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", 663, "1"⟩
  quotation := "使用移动式信息发射设施应当按照国家规定科学合理划定防护距离，采取设置警戒线、警示标识等防护措施。"

@[legal_model] structure MobileFacilityFacts where
  usingMobileFacility : FactStatus
  protectionDistanceDelimited : FactStatus
  protectiveMeasuresTaken : FactStatus

/-- 第663条：使用移动式信息发射设施应按国家规定科学合理划定防护距离，并采取
设置警戒线、警示标识等防护措施。“科学合理”和防护措施清单由外部核定，不设数值距离。 -/
@[legal_model] def mobileProtection :
    LegalModel (MobileFacilityFacts → FactStatus × FactStatus) :=
  ⟨{ source := art663
     methods := [.literal]
     conclusion := "使用移动式信息发射设施应同时按国家规定科学合理划定防护距离并采取防护措施。"
     scopeNote := "仅核对使用移动式信息发射设施的防护距离与防护措施义务；防护距离数值、科学合理性及警戒线、警示标识等具体防护措施是否满足，均须外部核定，不发明距离阈值。"
     externalFacts := ["是否使用移动式信息发射设施；是否按国家规定科学合理划定防护距离；是否采取设置警戒线、警示标识等防护措施。"] },
   fun f =>
     let applies := f.usingMobileFacility
     let satisfied := f.protectionDistanceDelimited.and f.protectiveMeasuresTaken
     (applies, applies.and satisfied.not)⟩

/-- 第663条的适用前提与不满足条件：防护距离或防护措施任一项被否定即不满足。 -/
theorem mobile_protection_iff (f : MobileFacilityFacts) :
    ((mobileProtection.expected f).1 = .established ↔
      f.usingMobileFacility = .established) ∧
    ((mobileProtection.expected f).2 = .established ↔
      f.usingMobileFacility = .established ∧
        (f.protectionDistanceDelimited = .negated ∨
          f.protectiveMeasuresTaken = .negated)) := by
  constructor
  · simp [mobileProtection]
  · simp [mobileProtection, duty_unsatisfied_iff, and_eq_negated_iff]

/-! ## 第664条：共用装置责任主体的叠加影响防治义务 -/

@[legal_source] def art664 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", 664, "1"⟩
  quotation := "多个电磁辐射设施共用装置的责任主体，应当合理确定电磁辐射设施的数量、位置、功率等，采取有效措施，防止因电磁辐射叠加造成电磁辐射污染。"

/-- 第664条输入事实。`superpositionPollutionStatus` 记录实际是否已构成第653条意义上的
叠加电磁辐射污染，仅作对照；本条规定的是预防性义务，不以实际污染成立为适用前提。 -/
@[legal_model] structure SharedDeviceFacts where
  sharedDeviceResponsible : FactStatus
  numberReasonablyDetermined : FactStatus
  locationReasonablyDetermined : FactStatus
  powerReasonablyDetermined : FactStatus
  otherDeterminationsReasonablyMade : FactStatus
  effectiveMeasuresTaken : FactStatus
  superpositionPollutionStatus : FactStatus

/-- 合理确定数量、位置、功率及其他事项，并采取有效防治措施，分别作为并列要求。 -/
@[legal_model] def sharedDeviceSatisfied (f : SharedDeviceFacts) : FactStatus :=
  f.numberReasonablyDetermined.and
    (f.locationReasonablyDetermined.and
      (f.powerReasonablyDetermined.and
        (f.otherDeterminationsReasonablyMade.and f.effectiveMeasuresTaken)))

/-- 第664条：多个电磁辐射设施共用装置的责任主体，应合理确定设施数量、位置、功率等，
并采取有效措施防止因叠加造成污染。 -/
@[legal_model] def sharedDevice :
    LegalModel (SharedDeviceFacts → FactStatus × FactStatus) :=
  ⟨{ source := art664
     methods := [.literal]
     conclusion := "共用装置责任主体应合理确定电磁辐射设施数量、位置、功率等，并采取有效措施防止叠加造成电磁辐射污染。"
     scopeNote := "仅核对共用装置责任主体的叠加防治义务；“合理确定”及“有效措施”的具体标准外部核定。本条是预防性义务，不以已实际发生叠加污染为适用前提，也不把未查明污染当作义务已履行。"
     externalFacts := ["是否为多个电磁辐射设施共用装置的责任主体；数量、位置、功率及其他事项是否合理确定；是否采取有效防治措施；是否实际发生叠加污染仅作对照。"] },
   fun f =>
     let applies := f.sharedDeviceResponsible
     let satisfied := sharedDeviceSatisfied f
     (applies, applies.and satisfied.not)⟩

/-- 第664条的适用前提与不满足条件：数量、位置、功率、其他事项或有效措施任一项被否定
即不满足。 -/
theorem shared_device_iff (f : SharedDeviceFacts) :
    ((sharedDevice.expected f).1 = .established ↔
      f.sharedDeviceResponsible = .established) ∧
    ((sharedDevice.expected f).2 = .established ↔
      f.sharedDeviceResponsible = .established ∧
        (f.numberReasonablyDetermined = .negated ∨
          f.locationReasonablyDetermined = .negated ∨
          f.powerReasonablyDetermined = .negated ∨
          f.otherDeterminationsReasonablyMade = .negated ∨
          f.effectiveMeasuresTaken = .negated)) := by
  constructor
  · simp [sharedDevice]
  · simp [sharedDevice, sharedDeviceSatisfied, duty_unsatisfied_iff, and_eq_negated_iff]

/-- 第664条是预防性义务：实际是否已发生叠加污染不改变本条的适用前提与义务不满足结论。 -/
theorem shared_device_preventive (f : SharedDeviceFacts) (pollutionStatus : FactStatus) :
    sharedDevice.expected { f with superpositionPollutionStatus := pollutionStatus } =
      sharedDevice.expected f := by
  simp [sharedDevice, sharedDeviceSatisfied]

end CnLaw.Semantics.Ecology.EcologicalCode.ElectromagneticRadiation
