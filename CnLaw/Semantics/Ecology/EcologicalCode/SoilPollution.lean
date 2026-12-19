import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国生态环境法典》土壤污染防治专题（第394–463条）

## 法源与版本
- 官方法名：《中华人民共和国生态环境法典》，法律编号 `cn_07_001`。
- 版本边界：`2026-08-15` 施行的现行文本；本模块不处理此前的单行土壤污染防治法。
- 文本核对：固定语料锚点 `lexifina/china-law@8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f`
  的 `法律/生态环境法典/第0XXX条.md`（第0394–0463条）。

## 阅读导航与已建模条款
1. **预防义务（第397条）**：土地使用权人从事土地开发利用活动，或者企业事业单位和其他
   生产经营者从事生产经营活动时，负有采取有效措施防止、减少土壤污染的义务；对所造成的
   土壤污染依法承担责任。区分两类主体及各自的活动要件。
2. **责任主体顺位（第439条第1款、第463条）**：土壤污染责任人负有实施义务；无法认定
   责任人时由土地使用权人实施；未核定能否认定时不得提前转移。土地被地方人民政府收回且
   责任人为原土地使用权人时，由地方人民政府组织实施。
3. **农用地修复（第452条第1、3款）**：农产品污染物含量超标且需要实施修复的农用地地块，
   责任人应当编制并备案、实施修复方案；风险管控、修复活动完成后，另行委托效果评估并备案。
4. **建设用地名录移出与施工禁止（第461条）**：达到目标即可申请移出；达到目标且可以安全
   利用才触发及时移出；未达到目标或者未按规定开展相关活动的地块，禁止开工与风险管控、
   修复无关的项目，已经开工的应当立即停止施工。

## 共用计算口径与模型边界
- 全部法律判断使用三值 `FactStatus`（证实、否定、未核定），未知不推定为成立，也不推定
  为不成立。
- “有效措施”“可以安全利用”“需要实施修复”等开放概念与标准外事实由外部核定，本模块
  不发明数值阈值或技术标准。
- 仅建模上述条文的核心触发与禁令结构；不决定处罚、费用承担、基金申请、信息公开期限、
  评审程序细节、其他法律补充责任或个案裁量。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.SoilPollution

open CnLaw CnLaw.LawSource
open CnLaw.Organization (FactStatus)

/-! ### 三值逻辑化简引理（不设定法律要件） -/

@[legal_auxiliary "三值强 Kleene 否定的证实条件，仅为证明化简"]
private theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值强 Kleene 析取的证实条件，仅为证明化简"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值强 Kleene 合取的否定条件，仅为证明化简"]
private theorem and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

/-! ## 一、第397条：预防义务与污染责任触发 -/

/-- 核定第397条所需的主体、活动与事实。事实均由外部证据核定，未核定保留未定。 -/
@[legal_model] structure Art397Facts where
  /-- 行为人是否为土地使用权人。 -/
  landUseRightHolder : FactStatus
  /-- 是否从事土地开发利用活动。 -/
  landDevelopment : FactStatus
  /-- 是否为企业事业单位或者其他生产经营者。 -/
  productionOperator : FactStatus
  /-- 是否从事生产经营活动。 -/
  productionActivity : FactStatus
  /-- 是否已采取有效措施。 -/
  effectiveMeasures : FactStatus
  /-- 所造成的土壤污染是否由该主体活动造成。 -/
  pollutionCausedBySubject : FactStatus
  deriving DecidableEq, Repr

/-- 第397条的两类主体—活动要件。任一组合成立即进入本条义务范围。 -/
@[legal_model] def art397SubjectEngaged (f : Art397Facts) : FactStatus :=
  (f.landUseRightHolder.and f.landDevelopment).or
    (f.productionOperator.and f.productionActivity)

/-- 第397条的结果：预防义务违反与污染责任触发分别判断。 -/
@[legal_model] structure Art397Outcome where
  /-- 进入义务范围但未采取有效措施。 -/
  preventionBreach : FactStatus
  /-- 进入义务范围且污染由该主体造成，触发“依法承担责任”。 -/
  liabilityTriggered : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art397Outcome (f : Art397Facts) : Art397Outcome :=
  let subject := art397SubjectEngaged f
  { preventionBreach := subject.and f.effectiveMeasures.not
    liabilityTriggered := subject.and f.pollutionCausedBySubject }

/-- 第397条：义务主体以“身份＋活动”双要件限定；未采取有效措施与造成污染分别触发。 -/
@[legal_model] def art397Model : LegalModel (Art397Facts → Art397Outcome) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15",
        ArticleId.ordinary 397, "1"⟩,
        "土地使用权人从事土地开发利用活动，企业事业单位和其他生产经营者从事生产经营活动，应当采取有效措施，防止、减少土壤污染，对所造成的土壤污染依法承担责任。"⟩
     methods := [.literal, .systematic]
     conclusion := "土地使用权人须同时从事土地开发利用活动，企业事业单位和其他生产经营者须同时从事生产经营活动，才进入本条预防义务范围；未采取有效措施构成预防义务违反，造成土壤污染的另行触发依法承担责任。"
     scopeNote := "仅判断义务触发与责任触发；不决定“有效措施”的具体标准、污染责任形式或处罚。"
     assumptions := ["“有效措施”是否具备作为外部事实核定，不以措施数量或成本代替有效性判断。"]
     externalFacts := ["主体身份、是否从事相应活动、措施是否有效、土壤污染是否由该主体造成。"] },
   art397Outcome⟩

/-- 第397条的两项结论均由主体—活动要件与各自事实分别决定。 -/
theorem art397_spec (f : Art397Facts) :
    ((art397Model.expected f).preventionBreach = .established ↔
      (art397SubjectEngaged f = .established ∧ f.effectiveMeasures = .negated)) ∧
    ((art397Model.expected f).liabilityTriggered = .established ↔
      (art397SubjectEngaged f = .established ∧
        f.pollutionCausedBySubject = .established)) := by
  constructor
  · change (art397SubjectEngaged f).and f.effectiveMeasures.not = .established ↔ _
    rw [FactStatus.and_eq_established_iff, not_eq_established_iff]
  · change (art397SubjectEngaged f).and f.pollutionCausedBySubject = .established ↔ _
    rw [FactStatus.and_eq_established_iff]

/-! ## 二、第439条：责任人、土地使用权人与认定未决边界 -/

/-- 第439条第1款的认定状态。`responsiblePersonIdentified` 的否定表示“无法认定”
已经核定；未定表示尚不能确认是否属于无法认定，不能提前转移实施义务。 -/
@[legal_model] structure Art439Facts where
  responsiblePersonIdentified : FactStatus
  deriving DecidableEq, Repr

/-- 第439条第1款的两项实施主体判断。二者不是对潜在责任人的实体免责或责任否定。 -/
@[legal_model] structure Art439Outcome where
  /-- 已认定的土壤污染责任人是否为该款实施主体。 -/
  responsiblePersonImplementer : FactStatus
  /-- 土地使用权人是否为该款实施主体。 -/
  landUseRightHolderImplementer : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art439Outcome (f : Art439Facts) : Art439Outcome :=
  { responsiblePersonImplementer := f.responsiblePersonIdentified
    landUseRightHolderImplementer := f.responsiblePersonIdentified.not }

/-- 第439条第1款：责任人已认定时由其实施；无法认定时由土地使用权人实施。 -/
@[legal_model] def art439Model : LegalModel (Art439Facts → Art439Outcome) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15",
        ArticleId.ordinary 439, "1"⟩,
        "土壤污染责任人负有实施土壤污染风险管控和修复的义务。土壤污染责任人无法认定的，土地使用权人应当实施土壤污染风险管控和修复。"⟩
     methods := [.literal, .systematic]
     conclusion := "责任人已认定时，实施义务落在责任人；责任人无法认定时，土地使用权人成为该款实施主体；是否无法认定尚未核定时，两者均不得提前认定为应当实施。"
     scopeNote := "仅判断第1款实施主体顺位。第2款地方政府可以组织实施、第3款国家鼓励自愿实施，以及第440条费用承担均不在本模型内；责任人后来被发现的追责不因本款未触发而消灭。"
     externalFacts := ["土壤污染责任人是否已经认定，或者是否已经依法确认无法认定。"] },
   art439Outcome⟩

/-- 已认定与无法认定两个方向均被精确刻画。 -/
theorem art439_implementer_iff (f : Art439Facts) :
    ((art439Model.expected f).responsiblePersonImplementer = .established ↔
      f.responsiblePersonIdentified = .established) ∧
    ((art439Model.expected f).landUseRightHolderImplementer = .established ↔
      f.responsiblePersonIdentified = .negated) := by
  constructor
  · rfl
  · change f.responsiblePersonIdentified.not = .established ↔
      f.responsiblePersonIdentified = .negated
    rw [not_eq_established_iff]

/-- 认定状态未核清时，不推定为责任人已认定，也不推定为无法认定。 -/
theorem art439_unresolved_no_shift (f : Art439Facts)
    (h : f.responsiblePersonIdentified = .undetermined) :
    (art439Model.expected f).responsiblePersonImplementer = .undetermined ∧
    (art439Model.expected f).landUseRightHolderImplementer = .undetermined := by
  simp [art439Model, art439Outcome, h, FactStatus.not]

/-! ## 三、第463条：土地被收回且责任人为原土地使用权人的特别实施安排 -/

/-- 第463条的两个并列条件。 -/
@[legal_model] structure Art463Facts where
  /-- 土地使用权是否已经被地方人民政府收回。 -/
  landUseRightReclaimed : FactStatus
  /-- 土壤污染责任人是否为原土地使用权人。 -/
  responsiblePersonIsOriginalHolder : FactStatus
  deriving DecidableEq, Repr

/-- 特别安排是否适用，以及不适用时是否回到第439条一般顺位。 -/
@[legal_model] structure Art463Outcome where
  /-- 由地方人民政府组织实施。 -/
  localGovernmentOrganizes : FactStatus
  /-- 适用第439条一般实施顺位。 -/
  generalArticle439Applies : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art463Outcome (f : Art463Facts) : Art463Outcome :=
  let special := f.landUseRightReclaimed.and f.responsiblePersonIsOriginalHolder
  { localGovernmentOrganizes := special
    generalArticle439Applies := special.not }

/-- 第463条：土地被收回且责任人为原土地使用权人时，由地方人民政府组织实施；
特别条件被明确否定时回到第439条一般顺位，尚未核定时不强行归入任一顺位。 -/
@[legal_model] def art463Model : LegalModel (Art463Facts → Art463Outcome) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15",
        ArticleId.ordinary 463, "1"⟩,
        "土地使用权已经被地方人民政府收回，土壤污染责任人为原土地使用权人的，由地方人民政府组织实施土壤污染风险管控和修复。"⟩
     methods := [.literal, .systematic]
     supporting :=
       [⟨art439Model.reading.source, .relatedProvision,
          "第439条第1款规定责任人实施及无法认定时由土地使用权人实施的一般顺位；第463条针对土地已被收回且责任人为原土地使用权人的情形另定组织实施主体。"⟩]
     conclusion := "土地被收回与责任人为原土地使用权人两项均成立时，由地方人民政府组织实施；任一条件被明确否定时，适用第439条一般顺位；条件未核定时，特别安排与一般顺位均不先行成立。"
     scopeNote := "仅判断组织实施主体。不决定原土地使用权人是否仍承担第440条费用、地方人民政府内部部门分工、追偿或基金申请。"
     externalFacts := ["土地使用权是否已被地方人民政府收回，土壤污染责任人是否为原土地使用权人。"] },
   art463Outcome⟩

/-- 特别安排与一般顺位的精确边界。一般顺位仅在两条件之一被明确否定时成立，
不因条件未核定而视为回归一般顺位。 -/
theorem art463_route_iff (f : Art463Facts) :
    ((art463Model.expected f).localGovernmentOrganizes = .established ↔
      (f.landUseRightReclaimed = .established ∧
        f.responsiblePersonIsOriginalHolder = .established)) ∧
    ((art463Model.expected f).generalArticle439Applies = .established ↔
      (f.landUseRightReclaimed = .negated ∨
        f.responsiblePersonIsOriginalHolder = .negated)) := by
  constructor
  · change f.landUseRightReclaimed.and f.responsiblePersonIsOriginalHolder = .established ↔ _
    rw [FactStatus.and_eq_established_iff]
  · change (f.landUseRightReclaimed.and
        f.responsiblePersonIsOriginalHolder).not = .established ↔ _
    rw [not_eq_established_iff, and_eq_negated_iff]

/-! ## 四、第452条：农用地修复方案与效果评估 -/

/-- 第452条第1款修复方案义务的事实。 -/
@[legal_model] structure Art452PlanFacts where
  /-- 产出的农产品污染物含量是否超标。 -/
  productExceeds : FactStatus
  /-- 是否需要实施修复。 -/
  needsRepair : FactStatus
  /-- 是否编制修复方案。 -/
  planPrepared : FactStatus
  /-- 是否报农业农村、林业草原主管部门备案。 -/
  planFiled : FactStatus
  /-- 是否实施修复方案。 -/
  planImplemented : FactStatus
  deriving DecidableEq, Repr

/-- 第452条第1款方案义务的触发与违反。 -/
@[legal_model] structure Art452PlanOutcome where
  planDutyTriggered : FactStatus
  planBreach : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art452PlanOutcome (f : Art452PlanFacts) : Art452PlanOutcome :=
  let duty := f.productExceeds.and f.needsRepair
  { planDutyTriggered := duty
    planBreach := duty.and
      ((f.planPrepared.not).or ((f.planFiled.not).or f.planImplemented.not)) }

/-- 第452条第1款：农产品超标且需要修复两个要件同时成立才触发方案义务；
编制、备案、实施三项任一未履行即构成本款义务违反。 -/
@[legal_model] def art452PlanModel : LegalModel (Art452PlanFacts → Art452PlanOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15",
        ArticleId.ordinary 452, "1"⟩,
        "对产出的农产品污染物含量超标，需要实施修复的农用地地块，土壤污染责任人应当编制修复方案，报地方人民政府农业农村主管部门、林业草原主管部门备案并实施。修复方案应当包括地下水污染防治的内容。"⟩
     methods := [.literal]
     conclusion := "农产品污染物含量超标与需要实施修复两项均成立时，土壤污染责任人应当编制修复方案、报农业农村和林业草原主管部门备案并实施；三项要求任一未履行即构成本款义务违反。"
     scopeNote := "仅判断方案义务触发与三项基本要求是否违反；不决定“需要实施修复”的技术认定、修复方案内容是否完整、地下水污染防治具体内容、修复措施选择或法律后果。"
     externalFacts := ["农产品污染物含量是否超标、是否需要实施修复，以及方案编制、备案和实施事实。"] },
   art452PlanOutcome⟩

theorem art452_plan_iff (f : Art452PlanFacts) :
    ((art452PlanModel.expected f).planDutyTriggered = .established ↔
      (f.productExceeds = .established ∧ f.needsRepair = .established)) ∧
    ((art452PlanModel.expected f).planBreach = .established ↔
      (f.productExceeds = .established ∧ f.needsRepair = .established ∧
        (f.planPrepared = .negated ∨ f.planFiled = .negated ∨
          f.planImplemented = .negated))) := by
  constructor
  · change f.productExceeds.and f.needsRepair = .established ↔ _
    rw [FactStatus.and_eq_established_iff]
  · change (f.productExceeds.and f.needsRepair).and
      ((f.planPrepared.not).or ((f.planFiled.not).or f.planImplemented.not)) =
        .established ↔ _
    rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff,
      or_eq_established_iff, or_eq_established_iff,
      not_eq_established_iff, not_eq_established_iff, not_eq_established_iff]
    constructor
    · rintro ⟨⟨hp, hr⟩, hbreach⟩
      exact ⟨hp, hr, hbreach⟩
    · rintro ⟨hp, hr, hbreach⟩
      exact ⟨⟨hp, hr⟩, hbreach⟩

/-- 第452条第3款效果评估义务的事实。 -/
@[legal_model] structure Art452EvaluationFacts where
  /-- 风险管控、修复活动是否已经完成。 -/
  activityCompleted : FactStatus
  /-- 是否另行委托有关单位评估。 -/
  separatelyCommissioned : FactStatus
  /-- 是否将效果评估报告备案。 -/
  reportFiled : FactStatus
  deriving DecidableEq, Repr

/-- 第452条第3款评估义务的触发与违反。 -/
@[legal_model] structure Art452EvaluationOutcome where
  evaluationDutyTriggered : FactStatus
  evaluationBreach : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art452EvaluationOutcome
    (f : Art452EvaluationFacts) : Art452EvaluationOutcome :=
  { evaluationDutyTriggered := f.activityCompleted
    evaluationBreach := f.activityCompleted.and
      ((f.separatelyCommissioned.not).or f.reportFiled.not) }

/-- 第452条第3款：风险管控、修复活动完成后，责任人应当另行委托效果评估
并将评估报告备案；活动是否完成未核定时不推定评估义务已触发。 -/
@[legal_model] def art452EvaluationModel :
    LegalModel (Art452EvaluationFacts → Art452EvaluationOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15",
        ArticleId.ordinary 452, "3"⟩,
        "风险管控、修复活动完成后，土壤污染责任人应当另行委托有关单位对风险管控效果、修复效果进行评估，并将效果评估报告报地方人民政府农业农村主管部门、林业草原主管部门备案。"⟩
     methods := [.literal, .systematic]
     supporting :=
       [⟨art452PlanModel.reading.source, .relatedProvision,
          "第1款界定需要实施修复的农用地地块及责任人修复方案义务；第3款接续活动完成后的效果评估与备案。"⟩]
     conclusion := "风险管控、修复活动完成后，土壤污染责任人应当另行委托有关单位评估，并将效果评估报告报农业农村、林业草原主管部门备案；两项要求任一未履行即构成本款义务违反。"
     scopeNote := "仅判断第3款评估委托与备案义务的触发和违反；不判断“另行委托”的具体资质、评估结论是否合格或备案机关内部办理程序。本款在农用地风险管控与修复语境下适用，是否仅指第452条修复活动须结合体系解释另行核定。"
     assumptions := ["活动完成事实限于农用地土壤污染风险管控、修复语境。"]
     externalFacts := ["风险管控、修复活动是否完成，是否另行委托评估，效果评估报告是否备案。"] },
   art452EvaluationOutcome⟩

theorem art452_evaluation_iff (f : Art452EvaluationFacts) :
    ((art452EvaluationModel.expected f).evaluationDutyTriggered = .established ↔
      f.activityCompleted = .established) ∧
    ((art452EvaluationModel.expected f).evaluationBreach = .established ↔
      (f.activityCompleted = .established ∧
        (f.separatelyCommissioned = .negated ∨ f.reportFiled = .negated))) := by
  constructor
  · rfl
  · change f.activityCompleted.and
      ((f.separatelyCommissioned.not).or f.reportFiled.not) = .established ↔ _
    rw [FactStatus.and_eq_established_iff, or_eq_established_iff,
      not_eq_established_iff, not_eq_established_iff]

/-! ## 五、第461条：建设用地名录移出与施工禁止 -/

/-- 第461条第1、2款移出判断的事实。模型以地块已列入建设用地土壤污染风险管控和
修复名录为适用前提。 -/
@[legal_model] structure Art461DelistFacts where
  /-- 是否达到风险评估报告确定的风险管控、修复目标。 -/
  targetReached : FactStatus
  /-- 是否可以安全利用。 -/
  safeForUse : FactStatus
  deriving DecidableEq, Repr

/-- 申请移出与及时移出的不同条件。 -/
@[legal_model] structure Art461DelistOutcome where
  /-- 责任人、土地使用权人是否可以申请移出。 -/
  applicationAvailable : FactStatus
  /-- 主管部门是否应当及时移出。 -/
  delistMandatory : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art461DelistOutcome
    (f : Art461DelistFacts) : Art461DelistOutcome :=
  { applicationAvailable := f.targetReached
    delistMandatory := f.targetReached.and f.safeForUse }

/-- 第461条第1、2款：达到目标即可申请移出；达到目标且可以安全利用才触发
主管部门及时移出的义务。 -/
@[legal_model] def art461DelistModel :
    LegalModel (Art461DelistFacts → Art461DelistOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15",
        ArticleId.ordinary 461, "2"⟩,
        "省级人民政府生态环境主管部门会同自然资源等有关部门对风险管控效果评估报告、修复效果评估报告组织评审，及时将达到土壤污染风险评估报告确定的风险管控、修复目标且可以安全利用的地块移出建设用地土壤污染风险管控和修复名录，按照规定向社会公开，并定期向国务院生态环境主管部门、自然资源主管部门报告。"⟩
     methods := [.literal, .systematic]
     supporting :=
       [⟨⟨⟨.registered "cn_07_001", "2026-08-15",
            ArticleId.ordinary 461, "1"⟩,
          "对达到土壤污染风险评估报告确定的风险管控、修复目标的建设用地地块，土壤污染责任人、土地使用权人可以申请省级人民政府生态环境主管部门移出建设用地土壤污染风险管控和修复名录。"⟩,
          .relatedProvision,
          "第1款规定申请移出以达到目标为条件；第2款规定主管部门及时移出还须可以安全利用。"⟩]
     conclusion := "达到风险评估报告确定的风险管控、修复目标时，责任人和土地使用权人可以申请移出；主管部门及时移出还须同时具备可以安全利用。可以安全利用未核定时，不推定为应当移出。"
     scopeNote := "以地块已列入建设用地土壤污染风险管控和修复名录为适用前提；仅判断申请资格与及时移出条件，不决定评审程序、公开期限、报告义务或未列入名录地块的处理。"
     assumptions := ["模型仅处理已列入建设用地土壤污染风险管控和修复名录的地块。"]
     externalFacts := ["是否达到风险评估报告确定的管控、修复目标，是否可以安全利用。"] },
   art461DelistOutcome⟩

theorem art461_delist_iff (f : Art461DelistFacts) :
    ((art461DelistModel.expected f).applicationAvailable = .established ↔
      f.targetReached = .established) ∧
    ((art461DelistModel.expected f).delistMandatory = .established ↔
      (f.targetReached = .established ∧ f.safeForUse = .established)) := by
  constructor
  · rfl
  · change f.targetReached.and f.safeForUse = .established ↔ _
    rw [FactStatus.and_eq_established_iff]

/-- 第461条第3款施工禁止的事实。“按照规定进行了风险管控、修复等应当进行的活动”
作为外部事实核定，具体哪些阶段应当进行由风险评估报告与适用规范确定。 -/
@[legal_model] structure Art461ProhibitionFacts where
  /-- 是否达到风险评估报告确定的管控、修复目标。 -/
  targetReached : FactStatus
  /-- 是否按照规定进行了土壤污染状况调查、风险评估、风险管控、修复、
  效果评估等应当进行的活动。 -/
  requiredProceduresDone : FactStatus
  /-- 拟开工建设项目是否与风险管控、修复无关。 -/
  projectUnrelated : FactStatus
  /-- 是否已经开工建设。 -/
  constructionStarted : FactStatus
  deriving DecidableEq, Repr

/-- 第461条第3款的禁止开工与立即停工义务。 -/
@[legal_model] structure Art461ProhibitionOutcome where
  constructionProhibited : FactStatus
  stopRequired : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art461ProhibitionOutcome
    (f : Art461ProhibitionFacts) : Art461ProhibitionOutcome :=
  let failure := (f.targetReached.not).or (f.requiredProceduresDone.not)
  let prohibited := failure.and f.projectUnrelated
  { constructionProhibited := prohibited
    stopRequired := prohibited.and f.constructionStarted }

/-- 第461条第3款：未达到目标或者未按规定进行相关活动的地块，禁止开工建设
与风险管控、修复无关的项目；已经开工的应当立即停止施工。 -/
@[legal_model] def art461ProhibitionModel :
    LegalModel (Art461ProhibitionFacts → Art461ProhibitionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15",
        ArticleId.ordinary 461, "3"⟩,
        "未达到土壤污染风险评估报告确定的风险管控、修复目标，或者未按照规定进行土壤污染状况调查和土壤污染风险评估、风险管控、修复、风险管控效果评估、修复效果评估的建设用地地块，禁止开工建设任何与风险管控、修复无关的项目；已经开工建设的，应当立即停止施工。"⟩
     methods := [.literal, .systematic]
     conclusion := "未达到目标或者未按规定进行相关活动（任一成立）且拟建项目与风险管控、修复无关时，禁止开工建设；已经开工建设的，同时触发立即停止施工要求。与风险管控、修复相关的项目不在本句禁止范围内。"
     scopeNote := "仅判断本句禁止开工与立即停工要件；不决定“与风险管控、修复无关”的分类标准、其他法律对相关项目的要求、未开工时是否另有行政命令或处罚。"
     assumptions := ["本句所列各阶段是否应当进行以及是否按规定完成，由风险评估报告和适用规范外部核定；模型以聚合事实表示“未按规定进行相关活动”。"]
     externalFacts := ["是否达到目标，是否按规定完成应当进行的调查、评估、管控、修复、效果评估等活动，项目是否与风险管控、修复无关，以及是否已经开工建设。"] },
   art461ProhibitionOutcome⟩

theorem art461_prohibition_iff (f : Art461ProhibitionFacts) :
    ((art461ProhibitionModel.expected f).constructionProhibited = .established ↔
      ((f.targetReached = .negated ∨ f.requiredProceduresDone = .negated) ∧
        f.projectUnrelated = .established)) ∧
    ((art461ProhibitionModel.expected f).stopRequired = .established ↔
      ((f.targetReached = .negated ∨ f.requiredProceduresDone = .negated) ∧
        f.projectUnrelated = .established ∧
        f.constructionStarted = .established)) := by
  constructor
  · change ((f.targetReached.not).or (f.requiredProceduresDone.not)).and
      f.projectUnrelated = .established ↔ _
    rw [FactStatus.and_eq_established_iff, or_eq_established_iff,
      not_eq_established_iff, not_eq_established_iff]
  · change (((f.targetReached.not).or (f.requiredProceduresDone.not)).and
      f.projectUnrelated).and f.constructionStarted = .established ↔ _
    rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff,
      or_eq_established_iff, not_eq_established_iff, not_eq_established_iff]
    constructor
    · rintro ⟨⟨hfail, hunrelated⟩, hstarted⟩
      exact ⟨hfail, hunrelated, hstarted⟩
    · rintro ⟨hfail, hunrelated, hstarted⟩
      exact ⟨⟨hfail, hunrelated⟩, hstarted⟩

/-! ## 六、合成边界对照 -/

/-- 责任人与土地使用权人顺位、落实目标与安全利用差异的合成例。 -/
example :
    (art439Model.expected ⟨.negated⟩).landUseRightHolderImplementer = .established ∧
    (art439Model.expected ⟨.undetermined⟩).landUseRightHolderImplementer = .undetermined ∧
    (art461DelistModel.expected ⟨.established, .undetermined⟩).applicationAvailable =
      .established ∧
    (art461DelistModel.expected ⟨.established, .undetermined⟩).delistMandatory =
      .undetermined := by
  decide

/-- 名录移出与施工禁止的合成边界：未达标但项目相关、已达标但未开工。 -/
example :
    (art461ProhibitionModel.expected
      ⟨.negated, .established, .negated, .established⟩).constructionProhibited =
        .negated ∧
    (art461ProhibitionModel.expected
      ⟨.negated, .established, .established, .negated⟩).stopRequired = .negated ∧
    (art461ProhibitionModel.expected
      ⟨.negated, .established, .established, .established⟩).stopRequired =
        .established := by
  decide

end CnLaw.Semantics.Ecology.EcologicalCode.SoilPollution
