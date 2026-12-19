import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国生态环境法典》生态修复专题（第924、927、928、936条）

2026 年 8 月 15 日起施行，法律编号 `cn_07_001`。逐条原文核对锚点
`lexifina/china-law@8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f`（法律/生态环境法典/第0924、0927、0928、0936条.md）。

本模块只处理生态修复章中可判定的规划与项目方案程序、竣工验收到后期管护的衔接，
以及采矿权人的矿区生态修复义务。第920条界定本章适用范围，第929、930条的鼓励、
支持与政策保障不建模为义务；第931至935条按生态系统类型分别规定的修复职责不与
其他专题重叠。所有“依法”“按照规定”“充分”“科学”“不同特点”“等”等开放表述
均由外部核定，不在模型内自行设定标准。

时点、主体资格和开放概念作为三值事实输入：已证实、已否定、未核定（含证据冲突）。
模型不推定未核定事实成立，也不把未核定事实当作否定；未开始开采、未竣工或超出
职责范围等法定前提未成立时，不触发相应义务。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.EcologicalRestoration
open CnLaw CnLaw.Organization

/-- 第924条要求确定的生态修复内容。末项“等”保留开放的残余项目，
是否另有必须确定的内容由外部核定。 -/
@[legal_model, legal_non_action] inductive PlanElement where
  | goal | content | implementation | technicalMeasures | other
  deriving DecidableEq

@[legal_model] def planElements : LegalModel (List PlanElement) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 924 "1"
        "编制生态修复规划、设计项目方案，应当充分征求有关方面的意见、科学论证，确定生态修复的目标、内容、实施方案、修复技术措施等。"
     methods := [.literal]
     conclusion := "前四项为原文明列内容，末项保留“等”所指向的其他项目。"
     scopeNote := "仅核第924条要求确定的内容类型，不判断规划或方案的实质科学性；末项为开放残余项，是否存在其他必须确定的内容由外部核定，不因“等”字自动增设固定事项。" },
   [.goal, .content, .implementation, .technicalMeasures, .other]⟩

@[legal_model] def planElementTerms : LegalModel.EnumerationMapping planElements where
  entries := [("生态修复的目标", [.goal]),
              ("内容", [.content]),
              ("实施方案", [.implementation]),
              ("修复技术措施", [.technicalMeasures]),
              ("等", [.other])]

/-- 第924条规划编制或项目方案设计程序与内容义务。返回（义务触发，义务未满足）。
`consulted` 与 `demonstrated` 分别表示“充分征求有关方面的意见”“科学论证”是否符合
开放标准，由有权机关或复核者核定，不把“征求意见”简化为是否开过会。 -/
@[legal_model] def planDesign :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      (PlanElement → FactStatus) → FactStatus × FactStatus) :=
  ⟨{ source := planElements.reading.source
     methods := [.literal, .systematic]
     conclusion := "编制生态修复规划或设计项目方案任一活动出现时触发本条义务；须同时满足充分征求意见、科学论证并确定明列及开放内容。"
     scopeNote := "只判断触发与是否满足本条的拼接要求，不判断规划或方案是否获批、是否属于生态修复规划或项目方案；其他活动不属于本条。"
     externalFacts := ["是否正在编制生态修复规划或设计项目方案；征求意见是否充分、论证是否科学；各项内容是否已经确定；“等”所指其他项目是否存在及是否已确定，确无其他适用事项或已确定时末项方可按已满足处理。"] },
   fun planning designing consulted demonstrated elements =>
     let enabled := planning.or designing
     let contents := FactStatus.all (planElements.expected.map elements)
     let fulfilled := consulted.and (demonstrated.and contents)
     (enabled, enabled.and fulfilled.not)⟩

theorem planDesign_spec (planning designing consulted demonstrated : FactStatus)
    (elements : PlanElement → FactStatus) :
    (planDesign.expected planning designing consulted demonstrated elements).1 =
        planning.or designing ∧
    ((planDesign.expected planning designing consulted demonstrated elements).2 = .established ↔
      (planning.or designing) = .established ∧
        (consulted = .negated ∨ demonstrated = .negated ∨
          ∃ x : PlanElement, elements x = .negated)) ∧
    ((planning.or designing) = .negated →
      (planDesign.expected planning designing consulted demonstrated elements).2 = .negated) := by
  have andNeg : ∀ a b : FactStatus,
      a.and b = .negated ↔ a = .negated ∨ b = .negated := by
    intro a b; cases a <;> cases b <;> decide
  have allNeg : ∀ xs : List FactStatus,
      FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated := by
    intro xs
    induction xs with
    | nil => simp [FactStatus.all]
    | cons x xs ih =>
      simp only [FactStatus.all, List.mem_cons, exists_eq_or_imp]
      rw [andNeg, ih]
  have memElements : ∀ x : PlanElement, x ∈ planElements.expected := by
    intro x; cases x <;> simp [planElements]
  have anyNeg : FactStatus.all (planElements.expected.map elements) = .negated ↔
      ∃ x : PlanElement, elements x = .negated := by
    rw [allNeg]
    constructor
    · rintro ⟨z, hz, hneg⟩
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hz
      exact ⟨x, hneg⟩
    · rintro ⟨x, hx⟩
      exact ⟨elements x, List.mem_map.mpr ⟨x, memElements x, rfl⟩, hx⟩
  have notNeg : ∀ a : FactStatus, a.not = .established ↔ a = .negated := by
    intro a; cases a <;> decide
  unfold planDesign
  dsimp only
  have reqNeg : (consulted.and (demonstrated.and
      (FactStatus.all (planElements.expected.map elements)))).not = .established ↔
      consulted = .negated ∨ demonstrated = .negated ∨
        ∃ x : PlanElement, elements x = .negated := by
    rw [notNeg, andNeg, andNeg, anyNeg]
  refine ⟨rfl, ?_, ?_⟩
  · rw [FactStatus.and_eq_established_iff, reqNeg]
  · intro h
    rw [h]
    rfl

/-- 第927条竣工后组织验收义务的触发。`inDuties` 表示该机关属于县级以上人民政府
有关部门且该项目验收事项在其职责范围内。组织验收不等于验收合格。 -/
@[legal_model] def acceptanceDuty :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 927 "1"
        "生态修复项目竣工后，县级以上人民政府有关部门在各自职责范围内针对各类生态修复项目的不同特点，组织开展生态修复项目的验收。"
     methods := [.literal, .systematic]
     conclusion := "竣工是时点门槛，县级以上人民政府有关部门在各自职责范围内是主体与权限边界；两者均成立才触发组织验收义务。"
     scopeNote := "只判断组织验收义务是否触发，不判断验收是否合格、验收标准或具体承办机关；针对各类项目不同特点的验收方式由外部核定。"
     externalFacts := ["项目是否竣工；该机关是否属于县级以上人民政府有关部门且验收事项属于其职责范围。"] },
   fun completed inDuties => completed.and inDuties⟩

theorem acceptanceDuty_spec (completed inDuties : FactStatus) :
    (acceptanceDuty.expected completed inDuties = .established ↔
      completed = .established ∧ inDuties = .established) ∧
    (inDuties = .negated → acceptanceDuty.expected completed inDuties = .negated) ∧
    (completed = .negated → acceptanceDuty.expected completed inDuties = .negated) := by
  cases completed <;> cases inDuties <;> decide

/-- 第928条第2款后期管护事项。原文明列责任主体、内容、措施、周期、资金来源，
“等”保留其他管护事项。 -/
@[legal_model, legal_non_action] inductive PostCareElement where
  | responsibleSubject | content | measures | period | funding | other
  deriving DecidableEq

@[legal_model] def postCareElements : LegalModel (List PostCareElement) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 928 "2"
        "生态修复项目验收合格后，县级以上人民政府及其有关部门应当确定后期管护责任主体，明确管护内容、管护措施、管护周期和资金来源等。"
     methods := [.literal]
     supporting := [
       ⟨(.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 928 "1" "国家实施生态修复项目后期管护制度。"),
        .relatedProvision, "第1款宣示后期管护制度，第2款在验收合格后落实具体确定与明确义务。"⟩]
     conclusion := "责任主体与前四项管护要素为原文明列事项，末项保留“等”所指的其他管护内容。"
     scopeNote := "只列第2款要求确定或明确的事项，不判断管护标准、期限长短或资金来源是否充足；末项为开放残余项，是否存在其他管护事项由外部核定，不因“等”字自动增设固定事项。" },
   [.responsibleSubject, .content, .measures, .period, .funding, .other]⟩

@[legal_model] def postCareElementTerms : LegalModel.EnumerationMapping postCareElements where
  entries := [("后期管护责任主体", [.responsibleSubject]),
              ("管护内容", [.content]),
              ("管护措施", [.measures]),
              ("管护周期", [.period]),
              ("资金来源", [.funding]),
              ("等", [.other])]

/-- 第928条第2款后期管护确定义务。返回（义务触发，义务未满足）。
`passed` 表示验收合格，`qualifiedActor` 表示该机关属于县级以上人民政府及其有关
部门且对该项目后期管护负有职责。验收不合格或未验收不触发本款义务。 -/
@[legal_model] def postCare :
    LegalModel (FactStatus → FactStatus → (PostCareElement → FactStatus) →
      FactStatus × FactStatus) :=
  ⟨{ source := postCareElements.reading.source
     methods := [.literal, .systematic]
     supporting := postCareElements.reading.supporting
     conclusion := "验收合格是触发门槛，且须由符合条件的县级以上人民政府或其有关部门确定责任主体并明确各项管护要素；任一明列事项未确定即未满足。"
     scopeNote := "只判断验收合格后的确定与明确义务是否满足，不判断责任主体具体由哪一级机关或哪个部门担任，不判断管护周期、资金来源是否合理，亦不判断验收结论本身。"
     externalFacts := ["项目是否验收合格；该机关是否属于本条主体范围且对项目后期管护负有职责；各项管护事项是否已经确定或明确；“等”所指其他事项是否存在及是否已确定，确无其他适用事项或已确定时末项方可按已满足处理。"] },
   fun passed qualifiedActor elements =>
     let enabled := passed.and qualifiedActor
     let contents := FactStatus.all (postCareElements.expected.map elements)
     (enabled, enabled.and contents.not)⟩

theorem postCare_spec (passed qualifiedActor : FactStatus)
    (elements : PostCareElement → FactStatus) :
    (postCare.expected passed qualifiedActor elements).1 = passed.and qualifiedActor ∧
    ((postCare.expected passed qualifiedActor elements).2 = .established ↔
      passed = .established ∧ qualifiedActor = .established ∧
        ∃ x : PostCareElement, elements x = .negated) ∧
    (passed = .negated →
      (postCare.expected passed qualifiedActor elements).1 = .negated ∧
      (postCare.expected passed qualifiedActor elements).2 = .negated) := by
  have andNeg : ∀ a b : FactStatus,
      a.and b = .negated ↔ a = .negated ∨ b = .negated := by
    intro a b; cases a <;> cases b <;> decide
  have allNeg : ∀ xs : List FactStatus,
      FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated := by
    intro xs
    induction xs with
    | nil => simp [FactStatus.all]
    | cons x xs ih =>
      simp only [FactStatus.all, List.mem_cons, exists_eq_or_imp]
      rw [andNeg, ih]
  have memElements : ∀ x : PostCareElement, x ∈ postCareElements.expected := by
    intro x; cases x <;> simp [postCareElements]
  have anyNeg : FactStatus.all (postCareElements.expected.map elements) = .negated ↔
      ∃ x : PostCareElement, elements x = .negated := by
    rw [allNeg]
    constructor
    · rintro ⟨z, hz, hneg⟩
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hz
      exact ⟨x, hneg⟩
    · rintro ⟨x, hx⟩
      exact ⟨elements x, List.mem_map.mpr ⟨x, memElements x, rfl⟩, hx⟩
  have notNeg : ∀ a : FactStatus, a.not = .established ↔ a = .negated := by
    intro a; cases a <;> decide
  unfold postCare
  dsimp only
  have reqNeg : (passed.and qualifiedActor).and
      (FactStatus.all (postCareElements.expected.map elements)).not = .established ↔
      passed = .established ∧ qualifiedActor = .established ∧
        ∃ x : PostCareElement, elements x = .negated := by
    rw [FactStatus.and_eq_established_iff, notNeg, anyNeg,
      FactStatus.and_eq_established_iff]
    exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
  refine ⟨rfl, reqNeg, ?_⟩
  intro h
  rw [h]
  simp [FactStatus.and]

/-- 第936条第1款前半句：开采前编制矿区生态修复方案。 -/
@[legal_model] def minePlanBreach :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 936 "1"
        "开采矿产资源前，采矿权人应当依法编制矿区生态修复方案。"
     methods := [.literal]
     conclusion := "负编制义务的主体是采矿权人，义务时点为开采矿产资源前；尚未开始开采时不触发本项违反。"
     scopeNote := "只判断开采前是否依法编制方案，不判断方案审批、方案内容或编制程序，也不判断开采本身合法性；未查明开采是否开始或方案是否编制时保留未定。"
     externalFacts := ["行为人是否为采矿权人、是否已开始开采矿产资源、开采前是否已依法编制矿区生态修复方案。"] },
   fun miningStarted prepared => miningStarted.and prepared.not⟩

theorem minePlanBreach_iff (miningStarted prepared : FactStatus) :
    minePlanBreach.expected miningStarted prepared = .established ↔
      miningStarted = .established ∧ prepared = .negated := by
  cases miningStarted <;> cases prepared <;> decide

/-- 第936条第1款后半句：按经批准方案修复。缺少经批准方案时没有可对照的批准
文本基准，不推定违反也不推定已履行。 -/
@[legal_model] def mineRestorationBreach :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 936 "1"
        "采矿权人应当按照经批准的矿区生态修复方案进行矿区生态修复。"
     methods := [.literal, .systematic]
     conclusion := "修复须按经批准的矿区生态修复方案进行；存在经批准方案时才形成可对照的批准文本基准，仅在该基准成立且实际修复未按方案时成立违反。"
     scopeNote := "无经批准方案时保留未定，不推定违反本句也不推定已履行；方案未批准、被退回或审批程序争议另核，不替代对前句编制义务的判断。"
     externalFacts := ["采矿权人身份、是否存在经批准的矿区生态修复方案、实际修复是否按照该方案实施。"] },
   fun approved followed =>
     match approved with
     | .established => followed.not
     | .negated => .undetermined
     | .undetermined => .undetermined⟩

theorem mineRestorationBreach_spec (approved followed : FactStatus) :
    (mineRestorationBreach.expected approved followed = .established ↔
      approved = .established ∧ followed = .negated) ∧
    (approved ≠ .established →
      mineRestorationBreach.expected approved followed = .undetermined) := by
  cases approved <;> cases followed <;> decide

/-- 第936条第2款前半句：按规定提取矿区生态修复费用。 -/
@[legal_model] def mineFundExtractionBreach :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 936 "2"
        "采矿权人应当按照规定提取矿区生态修复费用，专门用于矿区生态修复。"
     methods := [.literal]
     conclusion := "采矿权人负按规定提取矿区生态修复费用的义务；未按规定提取才触发本项违反。"
     scopeNote := "只判断提取义务，“按照规定”指向的提取规范及合规判断须外部核定；不判断提取比例、数额、账户或监管程序，也不与专款专用的用途违反混同。"
     externalFacts := ["采矿权人身份、适用的提取规定内容、是否按规定提取矿区生态修复费用。"] },
   fun holder extractionCompliant => holder.and extractionCompliant.not⟩

theorem mineFundExtraction_iff (holder extractionCompliant : FactStatus) :
    mineFundExtractionBreach.expected holder extractionCompliant = .established ↔
      holder = .established ∧ extractionCompliant = .negated := by
  cases holder <;> cases extractionCompliant <;> decide

/-- 第936条第2款后半句：已提取费用专门用于矿区生态修复。 -/
@[legal_model] def mineFundDiversionBreach :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 936 "2"
        "采矿权人应当按照规定提取矿区生态修复费用，专门用于矿区生态修复。"
     methods := [.literal, .systematic]
     conclusion := "已提取的矿区生态修复费用须专门用于矿区生态修复；确认已提取且未全部专款专用时才触发本项违反。"
     scopeNote := "只判断已提取费用的用途；未提取时不成立本项违反，另见提取义务。何为矿区生态修复用途的支出范围须外部核定。"
     externalFacts := ["是否已实际提取矿区生态修复费用、已提取费用是否全部专门用于矿区生态修复。"] },
   fun extracted exclusivelyUsed => extracted.and exclusivelyUsed.not⟩

theorem mineFundDiversion_iff (extracted exclusivelyUsed : FactStatus) :
    mineFundDiversionBreach.expected extracted exclusivelyUsed = .established ↔
      extracted = .established ∧ exclusivelyUsed = .negated := by
  cases extracted <;> cases exclusivelyUsed <;> decide

/-! ## 边界对照（非公开定理，不登记覆盖） -/
-- 未竣工或超出职责范围不触发第927条组织验收义务。
example :
    acceptanceDuty.expected .negated .established = .negated ∧
    acceptanceDuty.expected .established .negated = .negated ∧
    acceptanceDuty.expected .undetermined .established = .undetermined := by decide

-- 第928条：验收不合格不触发后期管护确定义务；验收合格但缺一项即未满足；
-- 验收结果未定时，即使存在缺项也不能确认义务已违反。
example :
    (postCare.expected .negated .established (fun _ => .negated)).1 = .negated ∧
    (postCare.expected .negated .established (fun _ => .negated)).2 = .negated ∧
    (postCare.expected .established .established
      (fun x => if x = .funding then .negated else .established)).2 = .established ∧
    (postCare.expected .undetermined .established
      (fun x => if x = .funding then .negated else .established)).2 = .undetermined := by
  decide

-- 第936条：未开始开采不构成未编制方案；方案未获批准时不能据本句确认违反；
-- 未提取不成立挪用，但可成立未按规定提取。
example :
    minePlanBreach.expected .negated .negated = .negated ∧
    mineRestorationBreach.expected .negated .negated = .undetermined ∧
    mineFundExtractionBreach.expected .established .negated = .established ∧
    mineFundDiversionBreach.expected .negated .negated = .negated := by decide

end CnLaw.Semantics.Ecology.EcologicalCode.EcologicalRestoration
