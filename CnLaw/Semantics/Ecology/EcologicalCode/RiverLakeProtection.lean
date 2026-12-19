import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国生态环境法典》· 江河湖泊生态系统保护
自 2026-08-15 施行。来源锚点 `lexifina/china-law@8cfb75cfc5`，逐条原文与
`法律/生态环境法典/第0746条.md` 至 `第0753条.md` 一致。

本批核验第748条（生态用水保障）、第749条（水域岸线分区衔接）、
第751条第2款（水域岸线利用禁止）、第752条第2款（重要水生生物栖息地范围）、
第753条第2款（县级以上地方人民政府生态治理职责）。

第746、747、750、752条第1款和753条第1款主要为原则宣示、机关职责分工
或国家支持任务，未在本模块中改写为可直接判断的私人义务或禁令；
第749条第1款的岸线分区管理是第2款衔接义务的制度前提。
各条未设定统一数值阈值，事实是否成立由有权机关核定；证据不足保留未定。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.RiverLakeProtection
open CnLaw CnLaw.Organization

/-! ## 共用三值逻辑分解律 -/

@[legal_auxiliary "三值合取否定成立的分解律，与具体法条无关"]
private theorem and_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值析取否定成立的分解律，与具体法条无关"]
private theorem or_negated_iff (a b : FactStatus) :
    a.or b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值析取成立成立的分解律，与具体法条无关"]
private theorem or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定成立等价于原值确定否定，与具体法条无关"]
private theorem not_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-! ## 第748条 · 生态用水保障 -/

@[legal_source] def art748p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", 748, "1"⟩
  quotation := "县级以上人民政府水行政主管部门、国务院水行政主管部门有关流域管理机构应当按照管理权限，确定重要江河控制断面生态流量和重要湖泊生态水位的管控指标。确定生态流量和生态水位的管控指标，应当进行科学论证，综合考虑水资源条件、气候状况、生态环境保护要求、生活生产用水状况等因素。"

@[legal_source] def art748p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", 748, "2"⟩
  quotation := "县级以上人民政府水行政主管部门、国务院水行政主管部门有关流域管理机构应当将生态水量纳入年度水量调度计划，保证江河湖泊基本生态用水需求，保障重要江河湖泊生态系统枯水期和鱼类产卵期生态流量，维护生态系统稳定性。"

@[legal_source] def art748p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", 748, "3"⟩
  quotation := "重要江河和重要湖泊上游的水利水电、航运枢纽等工程应当将生态用水调度纳入日常运行调度规程，建立常规生态调度机制，保证江河湖泊生态流量和生态水位。"

/-- 第1款确定管控指标时应当综合考虑的明列因素。文末“等因素”保留开放范围，
其余因素由外部事实另核，不把四项列名当作封闭清单。 -/
@[legal_model, legal_non_action] inductive Factor where
  | waterResources | climate | ecologicalProtection | productionUse
  deriving DecidableEq

@[legal_model] def factors : LegalModel (List Factor) :=
  ⟨{ source := art748p1
     methods := [.literal]
     conclusion := "确定生态流量、生态水位管控指标时，应综合考虑水资源条件、气候状况、生态环境保护要求和生活生产用水状况。"
     scopeNote := "只列条文明确指明的四项因素；“等因素”不因列名而封闭，也不表示四项可任意省略。"
     externalFacts := ["各项因素是否实际纳入论证考虑。"] },
   [.waterResources, .climate, .ecologicalProtection, .productionUse]⟩

@[legal_model] def factorTerms : LegalModel.EnumerationMapping factors where
  entries := [("水资源条件", [.waterResources]), ("气候状况", [.climate]),
              ("生态环境保护要求", [.ecologicalProtection]),
              ("生活生产用水状况", [.productionUse])]

/-- 第1款管控指标确定义务。mandate 含主体属于本款所列水行政主管机关或流域管理机构、
按照管理权限办理且对象为重要江河控制断面或重要湖泊。依次输出：
未确定管控指标、确定时未进行科学论证。 -/
@[legal_model] def indicator :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := art748p1
     methods := [.literal]
     conclusion := "属于本款主体并达到管理权限与重要对象条件时，应当确定管控指标，并在确定时进行科学论证。"
     scopeNote := "不设定流量、水位数值；不以未完成论证直接推翻已定指标，也不以指标已公布推定已论证。"
     externalFacts := ["主体与管理权限、对象是否为重要江河控制断面或重要湖泊、指标是否确定、科学论证是否完成。"] },
   fun mandate determined demonstrated =>
     (mandate.and determined.not, (mandate.and determined).and demonstrated.not)⟩

theorem missing_indicator_iff (mandate determined demonstrated : FactStatus) :
    (indicator.expected mandate determined demonstrated).1 = .established ↔
      mandate = .established ∧ determined = .negated := by
  unfold indicator
  simp [FactStatus.and_eq_established_iff, not_established_iff]

theorem flawed_demonstration_iff (mandate determined demonstrated : FactStatus) :
    (indicator.expected mandate determined demonstrated).2 = .established ↔
      mandate = .established ∧ determined = .established ∧ demonstrated = .negated := by
  unfold indicator
  simp [FactStatus.and_eq_established_iff, not_established_iff, and_assoc]

/-- 第1款第二句“综合考虑”义务。determining 为正在或已确定管控指标，
considered 逐项记录明列因素是否纳入考虑，other 记录其余相关因素是否一并考虑。
输出“论证考虑不完整”。 -/
@[legal_model] def consideration :
    LegalModel (FactStatus → (Factor → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := art748p1
     methods := [.literal, .systematic]
     conclusion := "确定管控指标时，应当进行科学论证并综合考虑四项明列因素及文末“等”所指其他相关因素；任一明列因素或其他相关因素确定未纳入，即不完整。"
     scopeNote := "只核是否纳入考虑，不判断各项权重、论证结论或指标高低；某一因素未核时不推定已考虑或未考虑。"
     assumptions := ["“科学论证”的实际科学性与论证深度不在本模型内判断。"]
     externalFacts := ["是否正在或已经确定指标，各项明列因素及其他相关因素是否纳入考虑。"] },
   fun determining considered other =>
     determining.and ((FactStatus.all (factors.expected.map considered)).and other).not⟩

theorem consideration_iff (determining : FactStatus) (considered : Factor → FactStatus)
    (other : FactStatus) :
    consideration.expected determining considered other = .established ↔
      determining = .established ∧
        (considered .waterResources = .negated ∨ considered .climate = .negated ∨
         considered .ecologicalProtection = .negated ∨ considered .productionUse = .negated ∨
         other = .negated) := by
  unfold consideration
  rw [FactStatus.and_eq_established_iff, not_established_iff, and_negated_iff]
  simp [factors, FactStatus.all, and_negated_iff, or_assoc]

/-- 第2款年度水量调度及各期生态用水保障。mandate 为属于本款所列水行政主管机关或
流域管理机构并在管理范围内；依次输出：未将生态水量纳入年度水量调度计划、
未保证江河湖泊基本生态用水需求、未保障重要江河湖泊枯水期和鱼类产卵期生态流量。 -/
@[legal_model] def annualDispatch :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := art748p2
     methods := [.literal, .systematic]
     supporting := [⟨art748p1, .relatedProvision, "同条第1款确定的管控指标是第2款调度的前提。"⟩]
     conclusion := "列入年度水量调度计划、保证基本生态用水需求适用于江河湖泊；枯水期和鱼类产卵期生态流量保障另以重要江河湖泊为限。"
     scopeNote := "只核三项可独立识别的履行缺口，“维护生态系统稳定性”作为目的不另设数值标准；不判断具体调度方案的合理性。"
     externalFacts := ["主体与管理范围；生态水量是否纳入年度计划；基本生态用水需求是否保证；水体是否重要江河湖泊；枯水期与鱼类产卵期生态流量是否保障。"] },
   fun mandate included basic important seasonal =>
     (mandate.and included.not,
      mandate.and basic.not,
      (mandate.and important).and seasonal.not)⟩

theorem annual_dispatch_iff (mandate included basic important seasonal : FactStatus) :
    ((annualDispatch.expected mandate included basic important seasonal).1 = .established ↔
      mandate = .established ∧ included = .negated) ∧
    ((annualDispatch.expected mandate included basic important seasonal).2.1 = .established ↔
      mandate = .established ∧ basic = .negated) ∧
    ((annualDispatch.expected mandate included basic important seasonal).2.2 = .established ↔
      mandate = .established ∧ important = .established ∧ seasonal = .negated) := by
  unfold annualDispatch
  simp [FactStatus.and_eq_established_iff, not_established_iff, and_assoc]

/-- 第3款上游工程生态调度义务。upstream 表示工程位于重要江河、重要湖泊上游，
且属于水利水电、航运枢纽等本款所列或同类工程。依次输出：未纳入日常运行调度规程、
未建立常规生态调度机制、未保证生态流量和生态水位。 -/
@[legal_model] def upstreamDispatch :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := art748p3
     methods := [.literal]
     conclusion := "位于重要江河、重要湖泊上游的列明或同类工程，应同时将生态用水调度纳入日常运行调度规程、建立常规生态调度机制并保证生态流量和生态水位。"
     scopeNote := "“等工程”保留开放类别，由外部核定；不以工程属于水利水电或航运枢纽直接推定其位于上游或位于重要江河湖泊上游。"
     externalFacts := ["工程位置是否处于重要江河或重要湖泊上游、是否属于本款工程类别、三项调度要求是否落实。"] },
   fun upstream included mechanism guaranteed =>
     (upstream.and included.not,
      upstream.and mechanism.not,
      upstream.and guaranteed.not)⟩

theorem upstream_dispatch_iff (upstream included mechanism guaranteed : FactStatus) :
    ((upstreamDispatch.expected upstream included mechanism guaranteed).1 = .established ↔
      upstream = .established ∧ included = .negated) ∧
    ((upstreamDispatch.expected upstream included mechanism guaranteed).2.1 = .established ↔
      upstream = .established ∧ mechanism = .negated) ∧
    ((upstreamDispatch.expected upstream included mechanism guaranteed).2.2 = .established ↔
      upstream = .established ∧ guaranteed = .negated) := by
  unfold upstreamDispatch
  simp [FactStatus.and_eq_established_iff, not_established_iff]

theorem downstream_projects_not_triggered (included mechanism guaranteed : FactStatus) :
    upstreamDispatch.expected .negated included mechanism guaranteed =
      (.negated, .negated, .negated) := by
  unfold upstreamDispatch
  rfl

/-! ## 第749条 · 水域岸线分区与开发利用衔接 -/

@[legal_source] def art749 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", 749, "1"⟩
  quotation := "国家对江河湖泊水域岸线等水生态空间实行分区管理，严格控制开发利用强度，最大程度保持岸线自然形态。沿江河湖泊土地开发利用和产业布局，应与岸线分区要求相衔接，并为经济社会可持续发展预留空间。"

/-- 第749条第2句的衔接与预留义务。covered 为沿江河湖泊土地开发利用或产业布局；
aligned 为其与岸线分区要求相衔接；reserved 为已为经济社会可持续发展预留空间。
依次输出：未与岸线分区要求相衔接、未预留可持续发展空间。 -/
@[legal_model] def shoreline :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := art749
     methods := [.literal, .systematic]
     conclusion := "沿江河湖泊土地开发利用和产业布局应与岸线分区要求相衔接，并预留经济社会可持续发展空间；两项义务并行，不构成对一切开发利用的绝对禁止。"
     scopeNote := "只核第2句衔接与预留，不替代岸线分区划定，不判断“最大程度”保持自然形态的裁量，也不将“相衔接”等同于取得某一许可。"
     externalFacts := ["活动是否属于沿江河湖泊土地开发利用或产业布局；岸线分区要求及是否相衔接；是否预留可持续发展空间。"] },
   fun covered aligned reserved =>
     (covered.and aligned.not, covered.and reserved.not)⟩

theorem shoreline_duties_iff (covered aligned reserved : FactStatus) :
    ((shoreline.expected covered aligned reserved).1 = .established ↔
      covered = .established ∧ aligned = .negated) ∧
    ((shoreline.expected covered aligned reserved).2 = .established ↔
      covered = .established ∧ reserved = .negated) := by
  unfold shoreline
  simp [FactStatus.and_eq_established_iff, not_established_iff]

theorem shoreline_covered_compliance (aligned reserved : FactStatus) :
    shoreline.expected .established aligned reserved = (aligned.not, reserved.not) := by
  unfold shoreline
  simp [FactStatus.established_and]

theorem shoreline_outside_scope (aligned reserved : FactStatus) :
    shoreline.expected .negated aligned reserved = (.negated, .negated) := by
  unfold shoreline
  rfl

/-! ## 第751条第2款 · 水域岸线利用禁止 -/

@[legal_source] def art751p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", 751, "2"⟩
  quotation := "禁止非法侵占和违法利用、占用江河湖泊水域和岸线、围湖造地、围垦河道、填埋河湖。"

/-- 第751条第2款所列六类行为。前三类以“非法”或“违法”为要件，后三类为绝对禁止。 -/
@[legal_model, legal_action] inductive Act where
  | encroach | utilize | occupy | reclaimLakeLand | encloseRiver | fillRiverLake
  deriving DecidableEq

@[legal_model] def acts : LegalModel (List Act) :=
  ⟨{ source := art751p2
     methods := [.literal]
     conclusion := "禁止的行为包括非法侵占，违法利用、占用江河湖泊水域和岸线，以及围湖造地、围垦河道、填埋河湖。"
     scopeNote := "仅列本款明文六类行为，不扩张至本款未列的其他涉水活动；各行为的对象是否属于江河湖泊水域、岸线、河道或湖体由外部核定。"
     externalFacts := ["各行为是否发生及其对象是否为本款保护的水域、岸线、河道、湖体。"] },
   [.encroach, .utilize, .occupy, .reclaimLakeLand, .encloseRiver, .fillRiverLake]⟩

@[legal_model] def actTerms : LegalModel.EnumerationMapping acts where
  entries := [("非法侵占", [.encroach]), ("违法利用", [.utilize]), ("占用", [.occupy]),
              ("围湖造地", [.reclaimLakeLand]), ("围垦河道", [.encloseRiver]),
              ("填埋河湖", [.fillRiverLake])]

/-- 各行为均属于对河湖水体的实施行为；“侵占”另对应共享的侵占概念。 -/
@[legal_model] def actActions :
    LegalModel (Act → List Shared.ActionVocabulary.Action) :=
  ⟨{ source := acts.reading.source
     methods := [.literal]
     conclusion := "非法侵占归入侵占，其余行为均为实施河湖利用或改造的行为。"
     scopeNote := "共享行为词仅作上位归类，不决定各行为的要件、违法性与法律后果。" },
   fun
   | .encroach => [.encroach]
   | _ => [.conduct]⟩

/-- 第751条第2款单行为禁令核验。illegal 为按行为查明的违法性：
非法侵占查“非法”，违法利用、占用各自查是否违反相应法律规范；后三类绝对禁止
不因另有依据而排除，故不以 illegal 为要件。 -/
@[legal_model] def breach :
    LegalModel (Act → FactStatus → (Act → FactStatus) → FactStatus) :=
  ⟨{ source := art751p2
     methods := [.literal, .systematic]
     conclusion := "非法侵占须行为发生且经认定非法；违法利用、占用须行为发生且经认定违法；围湖造地、围垦河道、填埋河湖一旦实施即违反禁止规定。"
     scopeNote := "只核本款禁止性规定，不判断许可、行政责任或刑事责任衔接。“非法”“违法”作为规范要件由有权机关核定，不代替所涉法律作实体判断；共同词“违法”在利用与占用上分别取证。"
     externalFacts := ["行为是否发生；侵占的非法性；利用、占用各自的违法性；对象是否落入本款范围。"] },
   fun act occurred illegal =>
     match act with
     | .encroach => occurred.and (illegal .encroach)
     | .utilize => occurred.and (illegal .utilize)
     | .occupy => occurred.and (illegal .occupy)
     | .reclaimLakeLand | .encloseRiver | .fillRiverLake => occurred⟩

theorem qualified_legality_controls (act : Act)
    (occurred : FactStatus) (illegal : Act → FactStatus)
    (h : act = .encroach ∨ act = .utilize ∨ act = .occupy) :
    breach.expected act occurred illegal = occurred.and (illegal act) := by
  rcases h with rfl | rfl | rfl <;> simp [breach]

theorem absolute_prohibition (act : Act) (occurred : FactStatus) (illegal : Act → FactStatus)
    (h : act = .reclaimLakeLand ∨ act = .encloseRiver ∨ act = .fillRiverLake) :
    breach.expected act occurred illegal = occurred := by
  rcases h with rfl | rfl | rfl <;> simp [breach]

theorem lawful_qualified_act_not_prohibited (act : Act) (illegal : Act → FactStatus)
    (h : act = .encroach ∨ act = .utilize ∨ act = .occupy)
    (lawful : illegal act = .negated) :
    breach.expected act .established illegal = .negated := by
  have hq := qualified_legality_controls act .established illegal h
  rw [hq, lawful]
  rfl

theorem occurrence_required (act : Act) (illegal : Act → FactStatus) :
    breach.expected act .negated illegal = .negated := by
  unfold breach
  cases act <;> rfl

/-! ## 第752条第2款 · 重要水生生物栖息地 -/

@[legal_source] def art752p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", 752, "2"⟩
  quotation := "国家对水生生物产卵场、索饵场、越冬场和洄游通道等重要栖息地，实行严格的保护和管理。"

@[legal_model, legal_non_action] inductive Habitat where
  | spawning | feeding | wintering | migration
  deriving DecidableEq

@[legal_model] def habitats : LegalModel (List Habitat) :=
  ⟨{ source := art752p2
     methods := [.literal]
     conclusion := "水生生物产卵场、索饵场、越冬场和洄游通道均属于本款须严格保护和管理的栖息地类型。"
     scopeNote := "只列明示四类；“等重要栖息地”保留其他重要栖息地的开放范围。"
     externalFacts := ["各类场所以及是否存在其他重要栖息地，由有权机关核定。"] },
   [.spawning, .feeding, .wintering, .migration]⟩

@[legal_model] def habitatTerms : LegalModel.EnumerationMapping habitats where
  entries := [("产卵场", [.spawning]), ("索饵场", [.feeding]),
              ("越冬场", [.wintering]), ("洄游通道", [.migration])]

/-- 第752条第2款严格保护和管理义务的范围判断。listed 逐类记录所列四类是否属于
重要栖息地，other 记录是否存在“等”所指其他重要栖息地；任一项成立即触发义务，
不要求四类同时具备。 -/
@[legal_model] def strictProtection :
    LegalModel ((Habitat → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := art752p2
     methods := [.literal, .systematic]
     conclusion := "产卵场、索饵场、越冬场、洄游通道及文末“等”所指其他重要栖息地，任一成立即纳入严格保护和管理范围。"
     scopeNote := "只判断保护和管理义务是否适用于该栖息地，不设具体保护措施、活动禁限、修复标准或处罚；是否属于“重要”由外部核定。"
     externalFacts := ["各列明场所是否属于重要栖息地，是否存在其他重要栖息地。"] },
   fun listed other =>
     habitats.expected.foldr (fun h acc => (listed h).or acc) other⟩

theorem important_habitat_scope (listed : Habitat → FactStatus) (other : FactStatus) :
    strictProtection.expected listed other = .established ↔
      listed .spawning = .established ∨ listed .feeding = .established ∨
      listed .wintering = .established ∨ listed .migration = .established ∨
      other = .established := by
  unfold strictProtection
  simp [habitats, or_established_iff]

/-! ## 第753条第2款 · 县级以上地方人民政府生态治理职责 -/

@[legal_source] def art753 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", 753, "1"⟩
  quotation := "国家加大对重要江河湖泊生态保护的支持力度。县级以上地方人民政府应当根据流域生态功能需要，因地制宜建设人工湿地、水源涵养林、沿江河湖泊植被缓冲带和隔离带等生态治理与保护工程，整治黑臭水体，提高流域生态环境的承载能力。"

@[legal_model, legal_non_action] inductive ProjectType where
  | artificialWetland | waterConservationForest | vegetationBuffer | isolationBelt
  deriving DecidableEq

@[legal_model] def projectTypes : LegalModel (List ProjectType) :=
  ⟨{ source := art753
     methods := [.literal]
     conclusion := "明示的生态治理与保护工程包括人工湿地、水源涵养林、沿江河湖泊植被缓冲带和隔离带等类型；“因地制宜”与“等”表明不要求全部类型齐备。"
     scopeNote := "只列工程类型示例，不限定具体规模、地点或设计标准。"
     externalFacts := ["各地实际建设了哪些类型的生态治理与保护工程。"] },
   [.artificialWetland, .waterConservationForest, .vegetationBuffer, .isolationBelt]⟩

@[legal_model] def projectTerms : LegalModel.EnumerationMapping projectTypes where
  entries := [("人工湿地", [.artificialWetland]), ("水源涵养林", [.waterConservationForest]),
              ("沿江河湖泊植被缓冲带", [.vegetationBuffer]), ("隔离带", [.isolationBelt])]

/-- 第753条第2款县级以上地方人民政府职责。need 为流域生态功能需要；
built 记录各列明工程类型是否建设，otherProject 记录是否建设其他生态治理与保护工程；
blackwaterPresent 为是否存在黑臭水体，remediated 为是否整治。依次输出：
未建设任何列明或其他生态治理与保护工程、未整治存在的黑臭水体。 -/
@[legal_model] def localDuties :
    LegalModel (FactStatus → (ProjectType → FactStatus) → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := art753
     methods := [.literal, .systematic]
     conclusion := "根据流域生态功能需要，因地制宜开展至少一项列明或其他生态治理与保护工程，并在存在黑臭水体时予以整治；不要求同时建设全部列名工程。"
     scopeNote := "只核工程是否开展与黑臭水体是否整治，不判断“因地制宜”适当性、治理标准或承载能力提升幅度；不以未整治不存在的水体为违反。"
     assumptions := ["列明工程与其他工程的任一开展即满足工程开展的最低类型要求，具体规模和质量另核。", "将“根据流域生态功能需要”理解为统摄工程建设与黑臭水体整治；如采仅修饰工程建设的读法，应另行明确候选解释。"]
     externalFacts := ["流域生态功能需要；各类型工程是否建设；其他工程是否建设；黑臭水体是否存在及是否整治。"] },
   fun need built otherProject blackwaterPresent remediated =>
     let anyProject := projectTypes.expected.foldr (fun p acc => (built p).or acc) otherProject
     (need.and anyProject.not,
      (need.and blackwaterPresent).and remediated.not)⟩

theorem local_duties_iff (need : FactStatus) (built : ProjectType → FactStatus)
    (otherProject blackwaterPresent remediated : FactStatus) :
    ((localDuties.expected need built otherProject blackwaterPresent remediated).1 = .established ↔
      need = .established ∧ built .artificialWetland = .negated ∧
      built .waterConservationForest = .negated ∧ built .vegetationBuffer = .negated ∧
      built .isolationBelt = .negated ∧ otherProject = .negated) ∧
    ((localDuties.expected need built otherProject blackwaterPresent remediated).2 = .established ↔
      need = .established ∧ blackwaterPresent = .established ∧ remediated = .negated) := by
  unfold localDuties
  simp [projectTypes, FactStatus.and_eq_established_iff, not_established_iff, or_negated_iff,
    and_assoc]

theorem no_need_no_duty (built : ProjectType → FactStatus) (otherProject blackwaterPresent
    remediated : FactStatus) :
    localDuties.expected .negated built otherProject blackwaterPresent remediated =
      (.negated, .negated) := by
  unfold localDuties
  rfl

-- 对照固定条号与款次，防止相邻条款或款项误引。
example :
    [art748p1, art748p2, art748p3, art749, art751p2, art752p2, art753].map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(748, "1"), (748, "2"), (748, "3"), (749, "1"), (751, "2"), (752, "2"), (753, "1")] := by
  decide

-- 边界对照：未确定指标与确定后未论证分别触发，未纳入任一所列因素即论证考虑不完整。
example :
    (indicator.expected .established .negated .established).1 = .established ∧
    (indicator.expected .established .established .negated).2 = .established ∧
    consideration.expected .established
      (fun f => if f = .waterResources then .negated else .established) .established = .established := by
  decide

-- 边界对照：合法利用不成立禁止违反；围湖造地等绝对禁止不问违法性。
example :
    breach.expected .utilize .established (fun _ => .negated) = .negated ∧
    breach.expected .reclaimLakeLand .established (fun _ => .negated) = .established ∧
    breach.expected .encroach .established (fun _ => .undetermined) = .undetermined := by
  decide

-- 边界对照：“等”所指其他重要栖息地同样触发保护；缺少流域生态功能需要时不触发地方治理职责。
example :
    strictProtection.expected (fun _ => .negated) .established = .established ∧
    localDuties.expected .negated (fun _ => .established) .established .established .negated =
      (.negated, .negated) := by
  decide

end CnLaw.Semantics.Ecology.EcologicalCode.RiverLakeProtection
