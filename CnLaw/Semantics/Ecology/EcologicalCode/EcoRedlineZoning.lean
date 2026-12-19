import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国生态环境法典》生态保护红线与分区管控

《中华人民共和国生态环境法典》编号 `cn_07_001`，自 2026-08-15 施行。本模块按仓内
全国骨架 `CnLawNational/S/Ecology/S001/Part001.lean` 与来源锚点
`lexifina/china-law@8cfb75cfc5` 的逐条原文，建模第 60、66、67 条中可判定的
义务、程序与禁止规则，引文均取该版别对应条文或款。

阅读导航：
- 第 60 条第 1 款：生态保护红线管理制度与优先划入区域，作为制度背景引用；
  不将该制度宣示改写为针对私人的禁止条款。
- 第 60 条第 2 款：开发利用自然资源或者从事影响生态环境建设活动的行为人负
  “严守生态保护红线”与“不得造成生态环境的损害”两项规则；“不得造成损害”
  的适用范围存在红线内说与全部受规范活动说两种待核读法，模型并列计算。
- 第 60 条第 3 款：省、自治区、直辖市人民政府对红线内人为活动的监督管理与
  定期评估保护成效两项义务。
- 第 66 条第 1 款：国家建立健全生态环境分区管控制度，作为制度背景引用，不
  改写为私人禁止。
- 第 66 条第 2 款：设区的市级以上地方人民政府制定和调整分区管控方案、报上一
  级生态环境主管部门备案后公布实施；第 3 款：方案与国土空间规划相衔接。
- 第 67 条第 1 款：分区管控方案应落实三项目标、划定三类单元、明确准入清单，
  并禁止违反生态环境准入清单规定进行生产建设活动。对“违反清单规定”并列
  保留“仅明文禁止”与“包括不符合条件”两种待核读法。

三值 `FactStatus.established` / `negated` / `undetermined` 分别表示所命名事实
成立、否定与未核定。禁止类结果成立表示禁止条件被触发，不表示行为合法；程序
与义务类结果成立表示相应义务未履行或程序缺口成立，不表示当然处罚。开放概念、
配套规范内容与未核定事实均留作外部输入，不自行补足。文件不判断许可、处罚、
管辖、生态修复或民事责任。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.EcoRedlineZoning

open CnLaw CnLaw.Organization

/-! ## 制度背景法源（不转为私人禁止） -/

@[legal_source] def redlineSystemText : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", 60, "1"⟩
  quotation := "国家建立健全生态保护红线管理制度，优先将生态功能极重要区域、生态极敏感脆弱区域等区域划入生态保护红线，实行严格保护。"

@[legal_source] def zoningSystemText : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", 66, "1"⟩
  quotation := "国家建立健全生态环境分区管控制度。"

/-! ## 第 60 条第 2 款：严守生态保护红线与不得造成生态环境损害 -/

/-- 一次开发利用自然资源或者影响生态环境的建设活动的外部事实。
`insideRedline` 表示活动位于生态保护红线内；`observesRedline` 表示该活动已遵守
其适用的生态保护红线管制要求；`causesDamage` 表示造成生态环境损害。 -/
@[legal_model] structure RedlineFacts where
  develops : FactStatus
  affectsConstruction : FactStatus
  insideRedline : FactStatus
  observesRedline : FactStatus
  causesDamage : FactStatus
  deriving DecidableEq

/-- 第 60 条第 2 款的三项输出：受规范活动是否成立、严守红线义务是否被违反、
以及“不得造成生态环境的损害”在两种待核范围读法下的违反状态。
`damageViolationInsideOnly` 与 `damageViolationAnyActivity` 并列保留，
不表示模型择一采纳。 -/
@[legal_model] structure RedlineResult where
  dutyTriggered : FactStatus
  redlineBreach : FactStatus
  damageViolationInsideOnly : FactStatus
  damageViolationAnyActivity : FactStatus
  deriving DecidableEq

@[legal_model] def redlineDuty : LegalModel (RedlineFacts → RedlineResult) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 60, "2"⟩,
        "开发利用自然资源或者从事影响生态环境的建设活动，应当严守生态保护红线，不得造成生态环境的损害。"⟩
     supporting := [⟨redlineSystemText, .relatedProvision,
       "第一款界定生态保护红线管理制度与优先划入区域，是第二款红线义务的制度背景；仅作体系引用，不将第一款视为私人禁止。"⟩]
     methods := [.literal, .systematic]
     conclusion := "以活动界定适用范围：开发利用自然资源或者从事影响生态环境的建设活动，任一成立即触发本款义务。活动位于红线内且未遵守其适用的红线管制要求时，违反严守生态保护红线义务。‘不得造成生态环境的损害’按红线内活动范围与全部受规范活动范围两种读法并列计算。"
     scopeNote := "只核对第2款义务与禁止的触发条件，不核定行政许可、损害程度、修复责任或处罚。第1款制度宣示不单独生成私人禁止。红线外活动造成损害是否落入后句，保留两种待核读法，不自行择一。"
     assumptions := ["将‘严守生态保护红线’具体化为活动位于红线内且未遵守其适用的红线管制要求；红线外活动不触发该项严守义务。"]
     externalFacts := ["是否开发利用自然资源、是否从事影响生态环境的建设活动、活动是否位于生态保护红线内、是否遵守适用红线管制要求、是否造成生态环境损害。"] },
   fun f =>
     let triggered := f.develops.or f.affectsConstruction
     let insideTriggered := triggered.and f.insideRedline
     ⟨triggered,
      insideTriggered.and f.observesRedline.not,
      insideTriggered.and f.causesDamage,
      triggered.and f.causesDamage⟩⟩

/-- 受规范活动由开发利用自然资源或者影响生态环境的建设活动任一成立即触发。 -/
theorem redline_duty_triggered_iff (f : RedlineFacts) :
    (redlineDuty.expected f).dutyTriggered = .established ↔
      f.develops = .established ∨ f.affectsConstruction = .established := by
  have orEst (a b : FactStatus) :
      a.or b = .established ↔ a = .established ∨ b = .established := by
    cases a <;> cases b <;> decide
  simp [redlineDuty, orEst]

/-- 严守红线义务的违反条件：受规范活动成立、位于红线内且未遵守适用要求。 -/
theorem redline_breach_iff (f : RedlineFacts) :
    (redlineDuty.expected f).redlineBreach = .established ↔
      (f.develops = .established ∨ f.affectsConstruction = .established) ∧
      f.insideRedline = .established ∧ f.observesRedline = .negated := by
  have orEst (a b : FactStatus) :
      a.or b = .established ↔ a = .established ∨ b = .established := by
    cases a <;> cases b <;> decide
  have notEst (a : FactStatus) : a.not = .established ↔ a = .negated := by
    cases a <;> decide
  simp [redlineDuty, FactStatus.and_eq_established_iff, orEst, notEst, and_assoc]

/-- 活动已核定不在红线内时，严守红线义务不成立违反，即使其他事实未核定。 -/
theorem redline_breach_negated_outside (f : RedlineFacts)
    (outside : f.insideRedline = .negated) :
    (redlineDuty.expected f).redlineBreach = .negated := by
  have andNegRight (a : FactStatus) : a.and .negated = .negated := by
    cases a <;> rfl
  have andNegLeft (a : FactStatus) : FactStatus.negated.and a = .negated := by
    cases a <;> rfl
  dsimp only [redlineDuty]
  rw [outside, andNegRight]
  exact andNegLeft _

/-! ### 第 60 条第 2 款后句的两种待核范围读法 -/

/-- 第 60 条第 2 款后句“不得造成生态环境的损害”的并列读法。两种候选均标记
`unverified`，仅比较其适用范围，不宣称任何一种已获有权解释确认。 -/
@[legal_model] def redlineDamageReadings :
    LegalModel (Interpretation.Candidate RedlineResult ×
      Interpretation.Candidate RedlineResult) :=
  ⟨{ source := redlineDuty.reading.source
     methods := [.literal, .systematic]
     conclusion := "后句是否限于红线内实施的活动存在两种待核读法：全部受规范活动说与红线内活动说。两说在活动位于红线外但造成损害时结论不同。"
     scopeNote := "只比较损害禁令的适用范围；严守生态保护红线义务不因本比较改变。两种读法均未经有权解释确认。"
     assumptions := ["将‘红线内活动说’限定为 activity 位于生态保护红线内；活动位于红线外但实际侵入红线等空间事实由 insideRedline 外部核定。"]
     externalFacts := ["活动是否位于生态保护红线内、是否造成生态环境损害。"] },
   ({ id := "damage-any-regulated-activity"
      provisionId := "cn_07_001:2026-08-15:60.2"
      methods := [.literal]
      basis := { kind := .statutoryText, sourceTitle := "生态环境法典第60条第2款"
                 scopeNote := "句首以开发利用自然资源或者从事影响生态环境的建设活动界定适用范围，后句未再限定于红线内。" }
      status := .unverified
      applies := fun _ => True
      holds := fun r => r.damageViolationAnyActivity = .established },
    { id := "damage-inside-redline-only"
      provisionId := "cn_07_001:2026-08-15:60.2"
      methods := [.systematic]
      basis := { kind := .statutoryText, sourceTitle := "生态环境法典第60条第2款"
                 scopeNote := "前句主题为严守生态保护红线，可读为损害禁令亦以红线内活动为限。" }
      status := .unverified
      applies := fun _ => True
      holds := fun r => r.damageViolationInsideOnly = .established })⟩

/-- 活动位于红线内时，两种损害禁令范围读法给出相同结论。 -/
theorem damage_scope_readings_agree_inside (f : RedlineFacts)
    (inside : f.insideRedline = .established) :
    redlineDamageReadings.expected.1.holds (redlineDuty.expected f) ↔
    redlineDamageReadings.expected.2.holds (redlineDuty.expected f) := by
  simp [redlineDamageReadings, redlineDuty, inside, FactStatus.and_established]

/-- 活动位于红线外但造成生态环境损害时，两种读法出现分歧：全部受规范活动说
认定违反，红线内活动说不认定违反。这是读法并列，不单方定性为法律漏洞。 -/
theorem damage_scope_readings_diverge :
    Interpretation.DisagreeOn (fun _ : RedlineResult => True)
      redlineDamageReadings.expected.1.holds
      redlineDamageReadings.expected.2.holds := by
  refine ⟨redlineDuty.expected
      { develops := .established, affectsConstruction := .negated,
        insideRedline := .negated, observesRedline := .established,
        causesDamage := .established }, trivial, Or.inl ⟨?_, ?_⟩⟩
  · simp [redlineDamageReadings, redlineDuty, FactStatus.and, FactStatus.or]
  · simp [redlineDamageReadings, redlineDuty, FactStatus.and, FactStatus.or]

/-- 两种损害范围读法均保持未核验状态，不自动进入现行可接受规则集。 -/
theorem damage_readings_open :
    redlineDamageReadings.expected.1.status = .unverified ∧
    redlineDamageReadings.expected.2.status = .unverified := by
  constructor <;> rfl

/-! ## 第 60 条第 3 款：省级政府监督管理与定期评估 -/

/-- 省级政府履行第 60 条第 3 款义务的外部事实。`assessmentDue` 表示按照适用
规定已到应定期评估保护成效的时点；具体周期不由本模型自行确定。 -/
@[legal_model] structure SupervisionFacts where
  humanActivityInRedline : FactStatus
  supervised : FactStatus
  assessmentDue : FactStatus
  assessed : FactStatus
  deriving DecidableEq

@[legal_model] structure SupervisionResult where
  supervisionBreach : FactStatus
  assessmentBreach : FactStatus
  deriving DecidableEq

@[legal_model] def redlineSupervision :
    LegalModel (SupervisionFacts → SupervisionResult) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 60, "3"⟩,
        "省、自治区、直辖市人民政府应当加强对生态保护红线内人为活动的监督管理，定期评估保护成效。"⟩
     supporting := [⟨redlineSystemText, .relatedProvision,
       "第一款红线管理制度界定省级政府监督管理与保护成效评估的对象背景。"⟩]
     methods := [.literal]
     conclusion := "省级政府负两项义务：对生态保护红线内人为活动加强监督管理；定期评估保护成效。存在红线内人为活动而未实施监督管理触发第一项；已到评估时点而未评估触发第二项，后者不以存在人为活动为前提。"
     scopeNote := "只核对省级政府两项义务的履行缺口，不判断具体监管措施、评估方法、评估结论或责任后果。‘定期’的周期及是否届期由外部规定与事实核定。"
     assumptions := ["以 assessmentDue 表示按适用规定已到应评估时点，不自行确定‘定期’的具体年限。"]
     externalFacts := ["是否存在生态保护红线内人为活动、是否实施监督管理、是否已到定期评估时点、是否完成评估。"] },
   fun s => ⟨s.humanActivityInRedline.and s.supervised.not,
      s.assessmentDue.and s.assessed.not⟩⟩

theorem supervision_breach_iff (s : SupervisionFacts) :
    (redlineSupervision.expected s).supervisionBreach = .established ↔
      s.humanActivityInRedline = .established ∧ s.supervised = .negated := by
  have notEst (a : FactStatus) : a.not = .established ↔ a = .negated := by
    cases a <;> decide
  simp [redlineSupervision, FactStatus.and_eq_established_iff, notEst]

theorem assessment_breach_iff (s : SupervisionFacts) :
    (redlineSupervision.expected s).assessmentBreach = .established ↔
      s.assessmentDue = .established ∧ s.assessed = .negated := by
  have notEst (a : FactStatus) : a.not = .established ↔ a = .negated := by
    cases a <;> decide
  simp [redlineSupervision, FactStatus.and_eq_established_iff, notEst]

/-- 定期评估义务不以红线内存在人为活动为前提；改变该事实不改变评估缺口。 -/
theorem assessment_independent_of_activity (activity supervised due assessed : FactStatus) :
    (redlineSupervision.expected
      { humanActivityInRedline := activity, supervised := supervised,
        assessmentDue := due, assessed := assessed }).assessmentBreach =
    (redlineSupervision.expected
      { humanActivityInRedline := .negated, supervised := supervised,
        assessmentDue := due, assessed := assessed }).assessmentBreach := by
  simp [redlineSupervision]

/-- 已核定不存在红线内人为活动时，监督管理义务不成立履行缺口。 -/
theorem no_activity_supervision_negated (supervised due assessed : FactStatus) :
    (redlineSupervision.expected
      { humanActivityInRedline := .negated, supervised := supervised,
        assessmentDue := due, assessed := assessed }).supervisionBreach = .negated := by
  simp [redlineSupervision, FactStatus.and]

/-! ## 第 66 条第 2、3 款：分区管控方案的制定、备案公布与规划衔接 -/

/-- 设区的市级以上地方人民政府制定、调整并报备公布分区管控方案的外部事实。
`basedOnLocalStatus` 表示方案根据本行政区域生态环境状况制定；`filedWithHigher`
表示已报上一级人民政府生态环境主管部门备案；`published` 表示已公布实施。 -/
@[legal_model] structure ZoningPlanFacts where
  municipalOrAbove : FactStatus
  planFormulated : FactStatus
  basedOnLocalStatus : FactStatus
  filedWithHigher : FactStatus
  published : FactStatus
  deriving DecidableEq

/-- 第 66 条第 2 款的五项程序/实体缺口：未制定、未根据本地生态环境状况、
未报备案、未公布实施、先公布实施而备案未完成。 -/
@[legal_model] structure ZoningPlanResult where
  formulationGap : FactStatus
  groundingGap : FactStatus
  filingGap : FactStatus
  publicationGap : FactStatus
  sequenceBreach : FactStatus
  deriving DecidableEq

@[legal_model] def zoningPlanProcess :
    LegalModel (ZoningPlanFacts → ZoningPlanResult) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 66, "2"⟩,
        "设区的市级以上地方人民政府根据本行政区域的生态环境状况，制定和调整生态环境分区管控方案，报上一级人民政府生态环境主管部门备案后公布实施。"⟩
     supporting := [⟨zoningSystemText, .relatedProvision,
       "第一款确立生态环境分区管控制度，第二款是该制度下设区的市级以上地方人民政府的方案制定、备案与公布实施义务。"⟩]
     methods := [.literal, .systematic]
     conclusion := "设区的市级以上地方人民政府负制定和调整分区管控方案义务；‘制定和调整’表明后续调整适用同一备案与公布实施程序。方案应依据本行政区域生态环境状况，报上一级人民政府生态环境主管部门备案后公布实施。未制定、未依据本地状况、未备案、未公布实施，以及未备案即公布实施，分别计算缺口。"
     scopeNote := "只核对第2款所列主体与程序缺口，不判断方案内容是否科学、调整的具体触发条件、备案是否受理或未按期履行的处罚。是否已到制定或调整期限由外部规范与事实核定。"
     assumptions := ["以 planFormulated 表示现行方案已经制定（含调整后的方案）；未另设无条件的必须调整义务，因调整触发条件由本行政区域生态环境状况变化等外部事实与配套规范核定。"]
     externalFacts := ["主体是否属于设区的市级以上地方人民政府、是否已制定或调整方案、方案是否根据本行政区域生态环境状况制定、是否已报上一级生态环境主管部门备案、是否已公布实施。"] },
   fun f =>
     let qualified := f.municipalOrAbove
     let formulated := qualified.and f.planFormulated
     ⟨qualified.and f.planFormulated.not,
      formulated.and f.basedOnLocalStatus.not,
      formulated.and f.filedWithHigher.not,
      formulated.and f.published.not,
      (formulated.and f.published).and f.filedWithHigher.not⟩⟩

theorem formulation_gap_iff (f : ZoningPlanFacts) :
    (zoningPlanProcess.expected f).formulationGap = .established ↔
      f.municipalOrAbove = .established ∧ f.planFormulated = .negated := by
  have notEst (a : FactStatus) : a.not = .established ↔ a = .negated := by
    cases a <;> decide
  simp [zoningPlanProcess, FactStatus.and_eq_established_iff, notEst]

theorem grounding_gap_iff (f : ZoningPlanFacts) :
    (zoningPlanProcess.expected f).groundingGap = .established ↔
      f.municipalOrAbove = .established ∧ f.planFormulated = .established ∧
      f.basedOnLocalStatus = .negated := by
  have notEst (a : FactStatus) : a.not = .established ↔ a = .negated := by
    cases a <;> decide
  simp [zoningPlanProcess, FactStatus.and_eq_established_iff, notEst, and_assoc]

theorem filing_gap_iff (f : ZoningPlanFacts) :
    (zoningPlanProcess.expected f).filingGap = .established ↔
      f.municipalOrAbove = .established ∧ f.planFormulated = .established ∧
      f.filedWithHigher = .negated := by
  have notEst (a : FactStatus) : a.not = .established ↔ a = .negated := by
    cases a <;> decide
  simp [zoningPlanProcess, FactStatus.and_eq_established_iff, notEst, and_assoc]

theorem publication_gap_iff (f : ZoningPlanFacts) :
    (zoningPlanProcess.expected f).publicationGap = .established ↔
      f.municipalOrAbove = .established ∧ f.planFormulated = .established ∧
      f.published = .negated := by
  have notEst (a : FactStatus) : a.not = .established ↔ a = .negated := by
    cases a <;> decide
  simp [zoningPlanProcess, FactStatus.and_eq_established_iff, notEst, and_assoc]

/-- 公布实施前未完成向上级生态环境主管部门备案即触发顺序违反。 -/
theorem sequence_breach_iff (f : ZoningPlanFacts) :
    (zoningPlanProcess.expected f).sequenceBreach = .established ↔
      f.municipalOrAbove = .established ∧ f.planFormulated = .established ∧
      f.published = .established ∧ f.filedWithHigher = .negated := by
  have notEst (a : FactStatus) : a.not = .established ↔ a = .negated := by
    cases a <;> decide
  simp [zoningPlanProcess, FactStatus.and_eq_established_iff, notEst, and_assoc]

/-- 主体合格、方案已制定、依据本地状况、已备案且已公布实施时，五项缺口均否定。 -/
theorem complete_plan_no_gap (f : ZoningPlanFacts)
    (qualified : f.municipalOrAbove = .established)
    (formulated : f.planFormulated = .established)
    (grounded : f.basedOnLocalStatus = .established)
    (filed : f.filedWithHigher = .established)
    (published : f.published = .established) :
    (zoningPlanProcess.expected f).formulationGap = .negated ∧
    (zoningPlanProcess.expected f).groundingGap = .negated ∧
    (zoningPlanProcess.expected f).filingGap = .negated ∧
    (zoningPlanProcess.expected f).publicationGap = .negated ∧
    (zoningPlanProcess.expected f).sequenceBreach = .negated := by
  simp [zoningPlanProcess, qualified, formulated, grounded, filed, published,
    FactStatus.and, FactStatus.not]

/-- 已备案但尚未公布实施时，只触发公布实施缺口，不触发顺序违反。 -/
theorem filed_but_unpublished_gap (f : ZoningPlanFacts)
    (qualified : f.municipalOrAbove = .established)
    (formulated : f.planFormulated = .established)
    (filed : f.filedWithHigher = .established)
    (unpublished : f.published = .negated) :
    (zoningPlanProcess.expected f).filingGap = .negated ∧
    (zoningPlanProcess.expected f).publicationGap = .established ∧
    (zoningPlanProcess.expected f).sequenceBreach = .negated := by
  simp [zoningPlanProcess, qualified, formulated, filed, unpublished,
    FactStatus.and, FactStatus.not]

/-- 第 66 条第 3 款：方案与国土空间规划的衔接义务。
`formulated` 表示方案已制定，`aligned` 表示方案已与国土空间规划相衔接。 -/
@[legal_model] def zoningAlignment :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 66, "3"⟩,
        "生态环境分区管控方案应当与国土空间规划相衔接。"⟩
     methods := [.literal, .systematic]
     conclusion := "已制定的生态环境分区管控方案负有与国土空间规划相衔接的义务；尚未制定方案时本项衔接义务不先行触发。"
     scopeNote := "只核对衔接义务的履行缺口，不判断国土空间规划内容、规划冲突解决或方案审批效力。"
     externalFacts := ["是否已制定生态环境分区管控方案、方案是否与国土空间规划相衔接。"] },
   fun formulated aligned => formulated.and aligned.not⟩

theorem alignment_gap_iff (formulated aligned : FactStatus) :
    zoningAlignment.expected formulated aligned = .established ↔
      formulated = .established ∧ aligned = .negated := by
  have notEst (a : FactStatus) : a.not = .established ↔ a = .negated := by
    cases a <;> decide
  simp [zoningAlignment, FactStatus.and_eq_established_iff, notEst]

theorem no_plan_no_alignment_gap (aligned : FactStatus) :
    zoningAlignment.expected .negated aligned = .negated := by
  simp [zoningAlignment, FactStatus.and]

/-! ## 第 67 条第 1 款前句：三项目标与三类管控单元 -/

@[legal_model, legal_non_action] inductive ZoningGoal where
  | redline | qualityFloor | resourceCeiling
  deriving DecidableEq

@[legal_model] def zoningGoals : LegalModel (List ZoningGoal) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 67, "1"⟩,
        "生态环境分区管控方案应当落实生态保护红线、环境质量底线、资源利用上线目标，划定优先保护、重点管控、一般管控单元，明确相应的生态环境准入清单。禁止违反生态环境准入清单规定进行生产建设活动。"⟩
     methods := [.literal]
     conclusion := "第67条前句明列分区管控方案应落实的三项目标：生态保护红线、环境质量底线、资源利用上线；本句无‘等’字，按三项完整列举。"
     scopeNote := "只列明方案应落实的三项目标的名称范围，不判断具体方案是否实际落实、目标数值或落实程度。"
     externalFacts := ["具体分区管控方案是否实际落实三项目标及其落实程度。"] },
   [ZoningGoal.redline, ZoningGoal.qualityFloor, ZoningGoal.resourceCeiling]⟩

@[legal_model] def zoningGoalTerms : LegalModel.EnumerationMapping zoningGoals where
  entries := [("生态保护红线", [.redline]),
    ("环境质量底线", [.qualityFloor]),
    ("资源利用上线", [.resourceCeiling])]

@[legal_model, legal_non_action] inductive ZoningUnit where
  | priorityProtection | keyControl | generalControl
  deriving DecidableEq

@[legal_model] def zoningUnits : LegalModel (List ZoningUnit) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 67, "1"⟩,
        "生态环境分区管控方案应当落实生态保护红线、环境质量底线、资源利用上线目标，划定优先保护、重点管控、一般管控单元，明确相应的生态环境准入清单。禁止违反生态环境准入清单规定进行生产建设活动。"⟩
     methods := [.literal]
     conclusion := "第67条前句明列分区管控方案应划定的三类单元：优先保护、重点管控、一般管控；本句无‘等’字，按三类完整列举。"
     scopeNote := "只列明三类管控单元的名称范围，不判断具体单元划定边界、各单元内具体措施或空间冲突。"
     externalFacts := ["具体分区管控方案是否实际划定三类单元及其空间范围。"] },
   [ZoningUnit.priorityProtection, ZoningUnit.keyControl, ZoningUnit.generalControl]⟩

@[legal_model] def zoningUnitTerms : LegalModel.EnumerationMapping zoningUnits where
  entries := [("优先保护", [.priorityProtection]),
    ("重点管控", [.keyControl]),
    ("一般管控", [.generalControl])]

theorem zoning_goals_complete (g : ZoningGoal) : g ∈ zoningGoals.expected := by
  cases g <;> simp [zoningGoals]

theorem zoning_units_complete (u : ZoningUnit) : u ∈ zoningUnits.expected := by
  cases u <;> simp [zoningUnits]

/-- 三类目标与三类单元均为有限全列举；该结果不表示任意方案已实际落实或划定。 -/
theorem zoning_enumeration_scope :
    (∀ g : ZoningGoal, g ∈ zoningGoals.expected) ∧
    (∀ u : ZoningUnit, u ∈ zoningUnits.expected) :=
  ⟨zoning_goals_complete, zoning_units_complete⟩

/-! ## 第 67 条第 1 款后句：违反生态环境准入清单从事生产建设活动禁令 -/

/-- 一次生产建设活动与生态环境准入清单的关系事实。`applicableList` 表示存在
适用于该活动的现行生态环境准入清单规定；`listedProhibited` 表示清单明文禁止
该活动；`failsListRequirements` 表示未被明文列举禁止但不符合清单规定的条件、
限制或要求。 -/
@[legal_model] structure AccessListFacts where
  productionOrConstruction : FactStatus
  applicableList : FactStatus
  listedProhibited : FactStatus
  failsListRequirements : FactStatus
  deriving DecidableEq

/-- 第 67 条后句禁令的两种读法输出：仅明文禁止活动的违反状态，
以及涵盖不符合清单条件、限制或要求的违反状态。 -/
@[legal_model] structure AccessListResult where
  explicitBreach : FactStatus
  noncomplianceBreach : FactStatus
  deriving DecidableEq

@[legal_model] def accessListProhibition :
    LegalModel (AccessListFacts → AccessListResult) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 67, "1"⟩,
        "生态环境分区管控方案应当落实生态保护红线、环境质量底线、资源利用上线目标，划定优先保护、重点管控、一般管控单元，明确相应的生态环境准入清单。禁止违反生态环境准入清单规定进行生产建设活动。"⟩
     supporting := [⟨zoningSystemText, .relatedProvision,
       "第66条第1款确立生态环境分区管控制度，是本条准入清单禁令的制度前提。"⟩,
       ⟨zoningPlanProcess.reading.source, .relatedProvision,
       "第66条第2款要求制定和调整分区管控方案，方案为本条准入清单的载体；不据此判断具体清单内容。"⟩]
     methods := [.literal, .systematic]
     conclusion := "禁止违反生态环境准入清单规定进行生产建设活动。以属于生产建设活动且存在适用清单为前提。对‘违反清单规定’并列计算两种待核读法：其一限于清单明文禁止的活动；其二涵盖不符合清单规定的条件、限制或要求的情形。"
     scopeNote := "只核对禁令条件的触发，不判断行为主体、主观过错、处罚、许可或民事责任。‘生产建设活动’、‘准入清单规定’及‘违反’的具体范围由外部事实与配套规范核定；未核定即保持未定。"
     assumptions := ["以 applicableList 表示存在适用于该活动的现行生态环境准入清单规定；清单尚未制定或未覆盖该活动时，不据本模型推定违反。" ]
     externalFacts := ["是否属于生产建设活动、是否存在适用的生态环境准入清单规定、清单是否明文禁止该活动、该活动是否符合清单规定的条件与限制。"] },
   fun f =>
     let scope := f.productionOrConstruction.and f.applicableList
     ⟨scope.and f.listedProhibited,
      scope.and (f.listedProhibited.or f.failsListRequirements)⟩⟩

theorem explicit_breach_iff (f : AccessListFacts) :
    (accessListProhibition.expected f).explicitBreach = .established ↔
      f.productionOrConstruction = .established ∧ f.applicableList = .established ∧
      f.listedProhibited = .established := by
  simp [accessListProhibition, FactStatus.and_eq_established_iff, and_assoc]

theorem noncompliance_breach_iff (f : AccessListFacts) :
    (accessListProhibition.expected f).noncomplianceBreach = .established ↔
      f.productionOrConstruction = .established ∧ f.applicableList = .established ∧
      (f.listedProhibited = .established ∨ f.failsListRequirements = .established) := by
  have orEst (a b : FactStatus) :
      a.or b = .established ↔ a = .established ∨ b = .established := by
    cases a <;> cases b <;> decide
  simp [accessListProhibition, FactStatus.and_eq_established_iff, orEst, and_assoc]

/-- 已核定不属于生产建设活动时，两种读法下禁令均不触发。 -/
theorem no_production_no_access_list_breach (f : AccessListFacts)
    (notProduction : f.productionOrConstruction = .negated) :
    (accessListProhibition.expected f).explicitBreach = .negated ∧
    (accessListProhibition.expected f).noncomplianceBreach = .negated := by
  simp [accessListProhibition, notProduction, FactStatus.and, FactStatus.or]

/-- 无适用的现行准入清单规定时，两种读法下均不能认定违反清单。 -/
theorem no_applicable_list_no_access_list_breach (f : AccessListFacts)
    (noList : f.applicableList = .negated) :
    (accessListProhibition.expected f).explicitBreach = .negated ∧
    (accessListProhibition.expected f).noncomplianceBreach = .negated := by
  have scopeNeg : f.productionOrConstruction.and f.applicableList = .negated := by
    rw [noList]
    cases f.productionOrConstruction <;> rfl
  simp only [accessListProhibition]
  rw [scopeNeg]
  simp [FactStatus.and]

/-- 第 67 条后句“违反清单规定”的两种待核读法。两种候选均标记 `unverified`，
仅在“未被明文禁止但不符合条件、限制或要求”时发生分歧。 -/
@[legal_model] def accessListReadings :
    LegalModel (Interpretation.Candidate AccessListResult ×
      Interpretation.Candidate AccessListResult) :=
  ⟨{ source := accessListProhibition.reading.source
     methods := [.literal, .systematic]
     conclusion := "‘违反生态环境准入清单规定’可读为仅指清单明文禁止的生产建设活动，也可读为涵盖不符合清单规定的条件、限制或要求的情形。两者在仅不符合条件而未被明文禁止时结论分歧。"
     scopeNote := "只比较该禁令中‘违反’的范围；不改变生产建设活动及适用清单前提。两项读法均未经有权解释确认，保留待核。"
     assumptions := ["将两种读法限定为‘明文禁止’与‘任何不符合条件’两端，不排除有权解释采用其他中间标准。"]
     externalFacts := ["活动是否被清单明文禁止、是否不符合清单规定的条件或限制。"] },
   ({ id := "listed-prohibition-only"
      provisionId := "cn_07_001:2026-08-15:67.1"
      methods := [.literal]
      basis := { kind := .statutoryText, sourceTitle := "生态环境法典第67条第1款"
                 scopeNote := "‘禁止违反…规定’以清单明确禁止的活动为限。" }
      status := .unverified
      applies := fun _ => True
      holds := fun r => r.explicitBreach = .established },
    { id := "any-noncompliance"
      provisionId := "cn_07_001:2026-08-15:67.1"
      methods := [.systematic]
      basis := { kind := .statutoryText, sourceTitle := "生态环境法典第67条第1款"
                 scopeNote := "准入清单除以禁止列举外还包含条件与限制，违反条件亦属违反清单规定。" }
      status := .unverified
      applies := fun _ => True
      holds := fun r => r.noncomplianceBreach = .established })⟩

/-- 活动被清单明文禁止时，两种读法结论一致。 -/
theorem access_list_readings_agree_when_listed_prohibited (f : AccessListFacts)
    (listed : f.listedProhibited = .established) :
    accessListReadings.expected.1.holds (accessListProhibition.expected f) ↔
    accessListReadings.expected.2.holds (accessListProhibition.expected f) := by
  simp [accessListReadings, accessListProhibition, listed, FactStatus.and, FactStatus.or]

/-- 未被明文禁止但不符合清单条件、限制或要求时，两种读法出现分歧：
“明文禁止”读法不认定违反，“包括不符合条件”读法认定违反。 -/
theorem access_list_readings_diverge :
    Interpretation.DisagreeOn (fun _ : AccessListResult => True)
      accessListReadings.expected.1.holds
      accessListReadings.expected.2.holds := by
  refine ⟨accessListProhibition.expected
      { productionOrConstruction := .established, applicableList := .established,
        listedProhibited := .negated, failsListRequirements := .established },
    trivial, Or.inr ⟨?_, ?_⟩⟩
  · simp [accessListReadings, accessListProhibition, FactStatus.and, FactStatus.or]
  · simp [accessListReadings, accessListProhibition, FactStatus.and, FactStatus.or]

/-- 两种准入清单违反读法均保持未核验状态，不自动进入现行可接受规则集。 -/
theorem access_list_readings_open :
    accessListReadings.expected.1.status = .unverified ∧
    accessListReadings.expected.2.status = .unverified := by
  constructor <;> rfl

/-- 关键场景回归：红线外活动造成损害仅触发全部受规范活动说；已被清单明文禁止
的活动在两种读法下均触发；仅不符合条件但不被明文禁止时只在包括条件说下触发。 -/
example :
    let outside := redlineDuty.expected
      { develops := .established, affectsConstruction := .negated,
        insideRedline := .negated, observesRedline := .established,
        causesDamage := .established }
    redlineDamageReadings.expected.1.holds outside ∧
    ¬ redlineDamageReadings.expected.2.holds outside ∧
    let listed := accessListProhibition.expected
      { productionOrConstruction := .established, applicableList := .established,
        listedProhibited := .established, failsListRequirements := .negated }
    accessListReadings.expected.1.holds listed ∧
    accessListReadings.expected.2.holds listed ∧
    let conditional := accessListProhibition.expected
      { productionOrConstruction := .established, applicableList := .established,
        listedProhibited := .negated, failsListRequirements := .established }
    ¬ accessListReadings.expected.1.holds conditional ∧
    accessListReadings.expected.2.holds conditional := by
  dsimp only
  simp [redlineDamageReadings, accessListReadings, redlineDuty,
    accessListProhibition, FactStatus.and, FactStatus.or, FactStatus.not]

end CnLaw.Semantics.Ecology.EcologicalCode.EcoRedlineZoning
