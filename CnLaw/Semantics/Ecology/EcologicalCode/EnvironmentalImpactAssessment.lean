import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国生态环境法典》· 建设项目环境影响评价核心规则

《中华人民共和国生态环境法典》自 2026-08-15 施行（`cn_07_001`）。本模块锚定
全国骨架 `CnLawNational/S/Ecology/S001` 与固定来源锚点
`lexifina/china-law@8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f` 中
`法律/生态环境法典/第0083条.md` 等逐条原文，建模第 83、95、96、98、99、100、
101、108、109 条中可判定的建设项目环评义务、禁令与责任分配。

阅读导航：
- 第83条：开发利用规划与影响项目的评价义务；未依法评价不得组织实施、不得开工建设；
- 第95条：按可能影响程度分档，重大影响编报告书、轻度影响编报告表、影响很小填登记表；
- 第96条：报告书八项内容要求（第八项为法律规定的其他内容，由外部核定）；
- 第98条：委托或自行编制的授权、自行编制的技术能力条件及遵守标准技术规范义务；
- 第99条：技术单位独立客观公正、质量控制、报告质量、信用与利益回避、人员资格及备案义务；
- 第100条：建设单位与接受委托技术单位的责任分配；任何单位和个人不得为建设单位指定技术单位；
- 第101条：重大影响报告书项目建设单位报批前公众参与，以及附具意见采纳或不采纳说明；
- 第108条：建设、运行过程中实施报告书、报告表及审批意见所提生态保护对策措施；
- 第109条：产生不符合经审批报告书、报告表情形时的后评价、改进措施与备案义务。

建模口径：事实一律用三值 `FactStatus`；`established` 表示已查明成立，`negated`
表示已查明不成立，`undetermined` 表示证据不足或须由外部认定。禁止类或义务违反类
模型的 `established` 表示禁止条件被触发或义务违反成立，不代表行为合法；授权、许可类
模型的 `established` 只表示本条授权条件具备，不表示应当实施。开放概念、法律规范内容、
“重大”“充分”“良好”“相应”等评价性要件以及适用分类管理名录的结果均作为外部输入，
不自行设定数值阈值。

本模块不建模第102、106、107条（审批时限、重新报批、重新审核及未获批准不得开工等），
亦不把第100条第2、3款与第103、104、105、110条中的公权力监督、审批、处罚或公示职责
转写为建设单位或技术单位的私人义务。第98条、第109条中的“可以”仅按授权性裁量处理，
不转换为义务。第101条第2款附具说明义务是否受第1款“国家规定不予公开的情形”例外
约束存在两种合法读法，本模块并列保留并显式证明分歧，不指定优先解释。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.EnvironmentalImpactAssessment
open CnLaw CnLaw.Organization

/-! ## 共用三值逻辑引理 -/

@[legal_auxiliary "三值逻辑析取成立的等价式，与具体法条及事实内容无关"]
private theorem or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑否定与负状态的等价式，与具体法条及事实内容无关"]
private theorem not_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值逻辑合取为负状态的等价式，与具体法条及事实内容无关"]
private theorem and_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

/-! ## 第83条：评价义务与未依法评价的两类禁令 -/

@[legal_model, legal_non_action] inductive EiaSubject where
  | developmentPlan | constructionProject
  deriving DecidableEq

@[legal_model] def eiaSubjects : LegalModel (List EiaSubject) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 83 "1"
        "编制有关开发利用规划，建设对生态环境有影响的项目，应当依法进行生态环境影响评价。"
     methods := [.literal]
     conclusion := "第1款把依法进行生态环境影响评价的对象分为开发利用规划与对生态环境有影响的建设项目。"
     scopeNote := "只列本款两类评价对象；不列举第86、87条具体规划类型，也不判断具体项目是否属于本款范围。"
     externalFacts := ["具体规划是否属于有关开发利用规划；具体项目是否对生态环境有影响。"] },
   [.developmentPlan, .constructionProject]⟩

@[legal_model] def eiaSubjectTerms : LegalModel.EnumerationMapping eiaSubjects :=
  { entries := [("开发利用规划", [.developmentPlan]),
      ("对生态环境有影响的项目", [.constructionProject])] }

/-- 成立表示本款评价义务适用于该对象；开发利用规划一律适用，建设项目以影响成立为条件。 -/
@[legal_model] def assessmentDuty : LegalModel (EiaSubject → FactStatus → FactStatus) :=
  ⟨{ eiaSubjects.reading with
     conclusion := "开发利用规划一律触发评价义务；建设项目仅在对生态环境有影响时触发评价义务，影响未核定时义务是否成立未定。"
     scopeNote := "只判断本款评价义务的适用；不判断分类管理、编制方式、审批或备案程序。"
     externalFacts := ["具体项目是否对生态环境有影响。"] },
   fun subject impact => match subject with
     | .developmentPlan => .established
     | .constructionProject => impact⟩

theorem assessment_duty_iff (subject : EiaSubject) (impact : FactStatus) :
    assessmentDuty.expected subject impact = .established ↔
      subject = .developmentPlan ∨ (subject = .constructionProject ∧ impact = .established) := by
  cases subject <;> cases impact <;> decide

/-- 第2款前半句：未依法进行环评的开发利用规划不得组织实施。 -/
@[legal_model] def planImplementationProhibition :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 83 "2"
        "未依法进行生态环境影响评价的开发利用规划，不得组织实施；未依法进行生态环境影响评价的建设项目，不得开工建设。"
     methods := [.literal]
     conclusion := "开发利用规划未依法进行生态环境影响评价且组织实施时，触发不得组织实施禁令。"
     scopeNote := "只判断第2款前半句；不判断规划审批结果，也不将‘已依法评价’直接等同于‘已获审批’。"
     externalFacts := ["该开发利用规划是否已依法进行生态环境影响评价（含依法应适用的程序与实体要求）；是否组织实施。"] },
   fun lawfulEia implemented => lawfulEia.not.and implemented⟩

/-- 第2款后半句：未依法进行环评的建设项目不得开工建设。仅以是否依法评价为外部事实，
不在此重述第102、106、107条的审批、重新报批或重新审核规则。 -/
@[legal_model] def projectCommencementProhibition :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 83 "2"
        "未依法进行生态环境影响评价的开发利用规划，不得组织实施；未依法进行生态环境影响评价的建设项目，不得开工建设。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 83 "1"
          "编制有关开发利用规划，建设对生态环境有影响的项目，应当依法进行生态环境影响评价。",
          .relatedProvision, "第1款以对生态环境有影响作为建设项目评价义务的前提。"⟩]
     conclusion := "对生态环境有影响的建设项目未依法进行生态环境影响评价且开工建设时，触发不得开工建设禁令。"
     scopeNote := "只判断第2款后半句；不包含第102、106、107条的审批期限、重新报批、重新审核或未获批准不得开工等要求。‘依法进行评价’作为外部事实输入，本模型不推导审批结论。"
     externalFacts := ["项目是否对生态环境有影响；是否已依法进行生态环境影响评价；是否已开工建设。"] },
   fun impact lawfulEia commenced =>
     (assessmentDuty.expected .constructionProject impact).and (lawfulEia.not.and commenced)⟩

theorem plan_implementation_prohibition_iff (lawfulEia implemented : FactStatus) :
    planImplementationProhibition.expected lawfulEia implemented = .established ↔
      lawfulEia = .negated ∧ implemented = .established := by
  cases lawfulEia <;> cases implemented <;> decide

theorem project_commencement_prohibition_iff
    (impact lawfulEia commenced : FactStatus) :
    projectCommencementProhibition.expected impact lawfulEia commenced = .established ↔
      impact = .established ∧ lawfulEia = .negated ∧ commenced = .established := by
  cases impact <;> cases lawfulEia <;> cases commenced <;> decide

theorem lawful_assessment_excludes_bans (impact implemented : FactStatus) :
    planImplementationProhibition.expected .established implemented = .negated ∧
    projectCommencementProhibition.expected impact .established implemented = .negated := by
  constructor
  · cases implemented <;> rfl
  · cases impact <;> cases implemented <;> rfl

theorem unknown_assessment_not_established (impact implemented : FactStatus) :
    planImplementationProhibition.expected .undetermined implemented ≠ .established ∧
    projectCommencementProhibition.expected impact .undetermined implemented ≠ .established := by
  constructor
  · cases implemented <;> decide
  · cases impact <;> cases implemented <;> decide

/-! ## 第95条：建设项目环境影响评价分类管理 -/

@[legal_model, legal_non_action] inductive ImpactDegree where
  | major | light | minor
  deriving DecidableEq

@[legal_model] def impactDegrees : LegalModel (List ImpactDegree) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 95 "2"
        "建设单位应当按照下列规定组织编制生态环境影响报告书、生态环境影响报告表或者填报生态环境影响登记表："
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 95 "1"
          "国家根据建设项目对生态环境的影响程度，对建设项目的生态环境影响评价实行分类管理。",
          .relatedProvision, "分类管理以建设项目对生态环境的影响程度为分档基础。"⟩,
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 95 "2.1"
          "（一）可能造成重大生态环境影响的，应当编制生态环境影响报告书，对产生的生态环境影响进行全面评价；",
          .relatedProvision, "重大影响档。"⟩,
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 95 "2.2"
          "（二）可能造成轻度生态环境影响的，应当编制生态环境影响报告表，对产生的生态环境影响进行分析或者专项评价；",
          .relatedProvision, "轻度影响档。"⟩,
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 95 "2.3"
          "（三）对生态环境影响很小，不需要编制生态环境影响报告书、生态环境影响报告表的，应当填报生态环境影响登记表。",
          .relatedProvision, "影响很小档。"⟩]
     conclusion := "本条第1、2款按影响程度列出重大、轻度、很小三档影响程度。"
     scopeNote := "只列第95条三档影响程度；具体项目的环境影响程度及分类管理名录归类由外部核定。"
     externalFacts := ["建设项目对生态环境的影响程度及分类管理名录的具体归类。"] },
   [.major, .light, .minor]⟩

@[legal_model] def impactDegreeTerms : LegalModel.EnumerationMapping impactDegrees :=
  { entries := [("可能造成重大生态环境影响", [.major]),
      ("可能造成轻度生态环境影响", [.light]),
      ("对生态环境影响很小", [.minor])] }

@[legal_model, legal_non_action] inductive EiaDocument where
  | reportBook | reportForm | registrationForm
  deriving DecidableEq

@[legal_model] def eiaDocuments : LegalModel (List EiaDocument) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 95 "2"
        "建设单位应当按照下列规定组织编制生态环境影响报告书、生态环境影响报告表或者填报生态环境影响登记表："
     methods := [.literal]
     conclusion := "第2款列出生态环境影响报告书、报告表、登记表三类法定文件。"
     scopeNote := "只列本条第2款三类文件；报告表、登记表的具体内容和格式另由国务院生态环境主管部门制定。"
     externalFacts := ["具体建设项目应当编制或填报的文件类别。"] },
   [.reportBook, .reportForm, .registrationForm]⟩

@[legal_model] def eiaDocumentTerms : LegalModel.EnumerationMapping eiaDocuments :=
  { entries := [("生态环境影响报告书", [.reportBook]),
      ("生态环境影响报告表", [.reportForm]),
      ("生态环境影响登记表", [.registrationForm])] }

/-- 重大、轻度、很小三档分别对应报告书、报告表、登记表。 -/
@[legal_model] def requiredDocument : LegalModel (ImpactDegree → EiaDocument) :=
  ⟨{ impactDegrees.reading with
     conclusion := "可能造成重大生态环境影响的编制报告书；可能造成轻度生态环境影响的编制报告表；对生态环境影响很小且不需报告书、报告表的填报登记表。"
     scopeNote := "本函数只表达法定三档对应关系；具体项目落档和名录适用由外部核定。"
     externalFacts := ["具体建设项目的影响程度分档。"] },
   fun
     | .major => .reportBook
     | .light => .reportForm
     | .minor => .registrationForm⟩

/-- 分类未确定时义务内容待定；“履行状态”表示是否已按对应类别组织编制或填报该文件。
成立表示未完成对应法定文件义务。 -/
@[legal_model] def classificationBreach :
    LegalModel (Option ImpactDegree → (EiaDocument → FactStatus) → FactStatus) :=
  ⟨{ impactDegrees.reading with
     conclusion := "已确定影响程度分档的，应当履行该档唯一对应的法定文件义务；对应文件已完成的未违反，明确未完成的构成违反；分档未确定时保持未定。"
     scopeNote := "只判断第2款文件类别义务；不判断影响程度分档本身、名录归类、报告内容质量或审批备案程序。"
     externalFacts := ["建设项目影响程度是否已确定及属于哪一档；报告书、报告表是否已组织编制，登记表是否已填报。"] },
   fun degree performed =>
     match degree with
     | none => .undetermined
     | some d => (performed (requiredDocument.expected d)).not⟩

theorem required_document_iff (d : ImpactDegree) :
    (requiredDocument.expected d = .reportBook ↔ d = .major) ∧
    (requiredDocument.expected d = .reportForm ↔ d = .light) ∧
    (requiredDocument.expected d = .registrationForm ↔ d = .minor) := by
  cases d <;> decide

theorem classification_breach_some_iff (d : ImpactDegree)
    (performed : EiaDocument → FactStatus) :
    classificationBreach.expected (some d) performed = .established ↔
      performed (requiredDocument.expected d) = .negated := by
  cases d <;> simp [classificationBreach, requiredDocument, not_established_iff]

theorem classification_breach_none (performed : EiaDocument → FactStatus) :
    classificationBreach.expected none performed = .undetermined := by
  rfl

/-! ## 第96条：建设项目环境影响报告书的内容 -/

@[legal_model, legal_non_action] inductive ReportContent where
  | projectOverview | surroundingStatus | impactAnalysis | protectionMeasures
  | economicAnalysis | monitoringSuggestions | conclusion | otherLegalContent
  deriving DecidableEq

@[legal_model] def reportContents : LegalModel (List ReportContent) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 96 "1"
        "建设项目的生态环境影响报告书应当包括下列内容："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 96 "1.1"
          "（一）建设项目概况；", .relatedProvision, "报告书第一项内容。"⟩,
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 96 "1.2"
          "（二）建设项目周围生态环境现状；", .relatedProvision, "报告书第二项内容。"⟩,
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 96 "1.3"
          "（三）建设项目对生态环境可能造成影响的分析、预测和评估；",
          .relatedProvision, "报告书第三项内容。"⟩,
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 96 "1.4"
          "（四）建设项目生态环境保护措施及其技术、经济论证；",
          .relatedProvision, "报告书第四项内容。"⟩,
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 96 "1.5"
          "（五）建设项目对生态环境影响的经济损益分析；",
          .relatedProvision, "报告书第五项内容。"⟩,
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 96 "1.6"
          "（六）对建设项目实施生态环境监测和排放管理的建议；",
          .relatedProvision, "报告书第六项内容。"⟩,
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 96 "1.7"
          "（七）生态环境影响评价的结论；", .relatedProvision, "报告书第七项内容。"⟩,
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 96 "1.8"
          "（八）法律规定的其他内容。", .relatedProvision, "开放条款，具体范围依法外部核定。"⟩]
     conclusion := "第1款报告书内容包括前七项具体内容与第八项法律规定的其他内容，共八项。"
     scopeNote := "只列第1款报告书内容项目；第八项为开放兜底，不自行扩张其内容；不涉及第2款报告表、登记表内容和格式。"
     externalFacts := ["第八项‘法律规定的其他内容’具体指向哪些法律规定及内容。"] },
   [.projectOverview, .surroundingStatus, .impactAnalysis, .protectionMeasures,
    .economicAnalysis, .monitoringSuggestions, .conclusion, .otherLegalContent]⟩

@[legal_model] def reportContentTerms : LegalModel.EnumerationMapping reportContents :=
  { entries := [("建设项目概况", [.projectOverview]),
      ("建设项目周围生态环境现状", [.surroundingStatus]),
      ("建设项目对生态环境可能造成影响的分析、预测和评估", [.impactAnalysis]),
      ("建设项目生态环境保护措施及其技术、经济论证", [.protectionMeasures]),
      ("建设项目对生态环境影响的经济损益分析", [.economicAnalysis]),
      ("对建设项目实施生态环境监测和排放管理的建议", [.monitoringSuggestions]),
      ("生态环境影响评价的结论", [.conclusion]),
      ("法律规定的其他内容", [.otherLegalContent])] }

/-- 报告书应当包括全部八项法定内容；各项分别取证，缺项即不完整。 -/
@[legal_model] def reportContentCoverage :
    LegalModel ((ReportContent → FactStatus) → FactStatus) :=
  ⟨{ reportContents.reading with
     conclusion := "报告书须同时包括第1款所列八项内容；任一项未包含即不满足本款内容要求，任何一项未核定则整体未定。"
     scopeNote := "只判断第1款报告书内容是否齐备；不判断各项内容编制深度或技术质量，也不判断第2款报告表、登记表内容与格式。"
     externalFacts := ["第八项‘法律规定的其他内容’的具体范围；各项内容是否实际包含于报告书。"] },
   fun included => FactStatus.all (reportContents.expected.map included)⟩

theorem report_content_complete_iff (included : ReportContent → FactStatus) :
    reportContentCoverage.expected included = .established ↔
      ∀ item, included item = .established := by
  simp only [reportContentCoverage, reportContents, FactStatus.all_eq_established_iff,
    List.mem_map]
  constructor
  · intro h item
    apply h
    exact ⟨item, by cases item <;> simp, rfl⟩
  · rintro h _ ⟨item, _, rfl⟩
    exact h item

/-- 前七项具体内容均已具备时，整体是否满足仅取决于第八项开放内容。 -/
theorem report_content_open_item_external (included : ReportContent → FactStatus)
    (allButOther : ∀ item, item ≠ .otherLegalContent → included item = .established) :
    reportContentCoverage.expected included = .established ↔
      included .otherLegalContent = .established := by
  rw [report_content_complete_iff]
  constructor
  · intro h
    exact h .otherLegalContent
  · intro h item
    by_cases ho : item = .otherLegalContent
    · subst ho
      exact h
    · exact allButOther item ho

/-! ## 第98条：编制方式的授权及标准技术规范义务 -/

@[legal_model, legal_non_action] inductive PreparationMode where
  | entrusted | self
  deriving DecidableEq

@[legal_model] def preparationModes : LegalModel (List PreparationMode) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 98 "1"
        "建设单位可以委托技术单位对其建设项目开展生态环境影响评价，编制建设项目生态环境影响报告书、生态环境影响报告表；建设单位具备生态环境影响评价技术能力的，可以自行对其建设项目开展生态环境影响评价，编制建设项目生态环境影响报告书、生态环境影响报告表。"
     methods := [.literal]
     conclusion := "第1款列出委托技术单位编制与自行编制两种方式，两者均为‘可以’的授权性规定。"
     scopeNote := "只列第1款两种编制方式；‘可以’不创设必须委托或必须自行编制的义务，也不改变建设单位对报告内容和结论的责任。"
     externalFacts := ["建设单位是否具备生态环境影响评价技术能力。"] },
   [.entrusted, .self]⟩

@[legal_model] def preparationModeTerms : LegalModel.EnumerationMapping preparationModes :=
  { entries := [("委托技术单位", [.entrusted]), ("自行", [.self])] }

/-- 成立表示该编制方式在第1款下被允许，不表示应当采用该方式。
委托技术单位始终被允许；自行编制以建设单位具备技术能力为条件。 -/
@[legal_model] def preparationPermission :
    LegalModel (PreparationMode → FactStatus → FactStatus) :=
  ⟨{ preparationModes.reading with
     conclusion := "委托技术单位在本款下不附加能力条件；自行编制以建设单位具备生态环境影响评价技术能力为条件。否定只表示本条授权前提不成立，不表示另有一般禁止。"
     scopeNote := "只判断第1款两种方式的授权条件；‘可以’不是义务，不要求建设单位必须委托或必须自行编制；不排除其他法律另有规定的编制要求。"
     externalFacts := ["建设单位是否具备生态环境影响评价技术能力。"] },
   fun mode capable => match mode with
     | .entrusted => .established
     | .self => capable⟩

theorem preparation_permission_iff (mode : PreparationMode) (capable : FactStatus) :
    preparationPermission.expected mode capable = .established ↔
      mode = .entrusted ∨ (mode = .self ∧ capable = .established) := by
  cases mode <;> cases capable <;> decide

/-- 第2款：编制报告书、报告表应当遵守国家有关评价标准、技术规范等规定。
成立表示编制行为存在且未遵守相关标准、技术规范，构成义务违反。 -/
@[legal_model] def standardsBreach :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 98 "2"
        "编制建设项目生态环境影响报告书、生态环境影响报告表应当遵守国家有关生态环境影响评价标准、技术规范等规定。"
     methods := [.literal]
     conclusion := "编制建设项目报告书或报告表的行为存在，且未遵守国家有关生态环境影响评价标准、技术规范等规定的，构成第2款义务违反。"
     scopeNote := "只判断第2款标准规范遵守义务；‘等规定’为开放列举，具体标准、技术规范的内容、效力及适用范围由外部依适用规范核定。本款不覆盖登记表。"
     externalFacts := ["是否正在或已经编制报告书、报告表；是否遵守国家有关生态环境影响评价标准、技术规范等规定。"] },
   fun compiling complied => compiling.and complied.not⟩

theorem standards_breach_iff (compiling complied : FactStatus) :
    standardsBreach.expected compiling complied = .established ↔
      compiling = .established ∧ complied = .negated := by
  cases compiling <;> cases complied <;> decide

/-! ## 第99条：接受委托编制报告书、报告表的技术单位义务 -/

/-- 第1款：依法独立客观公正开展业务、建立健全质量控制制度，确保报告客观、真实、准确。
任一质量义务未满足即构成违反。 -/
@[legal_model] def reportingQualityBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 99 "1"
        "接受委托为建设单位编制建设项目生态环境影响报告书、生态环境影响报告表的技术单位应当依法独立客观公正开展业务，建立健全质量控制制度，确保所出具的生态环境影响报告书、生态环境影响报告表客观、真实、准确。"
     methods := [.literal]
     conclusion := "技术单位接受委托编制报告书或报告表后，未依法独立客观公正开展业务、未建立健全质量控制制度，或所出具报告不客观、真实、准确，任一成立即构成第1款义务违反。"
     scopeNote := "只判断第1款技术单位业务质量义务；不判断报告审批结果、建设单位自身责任或具体法律责任形式。‘依法’‘客观’‘独立’‘公正’及报告质量由外部核定。"
     externalFacts := ["主体是否为接受委托为建设单位编制报告书、报告表的技术单位；是否依法独立客观公正开展业务；是否建立健全质量控制制度；所出具报告是否客观、真实、准确。"] },
   fun entrusted compliantConduct qualityControl reportReliable =>
     entrusted.and ((compliantConduct.not).or ((qualityControl.not).or reportReliable.not))⟩

theorem reporting_quality_breach_iff
    (entrusted compliantConduct qualityControl reportReliable : FactStatus) :
    reportingQualityBreach.expected entrusted compliantConduct qualityControl reportReliable =
        .established ↔
      entrusted = .established ∧
        (compliantConduct = .negated ∨ qualityControl = .negated ∨
          reportReliable = .negated) := by
  cases entrusted <;> cases compliantConduct <;> cases qualityControl <;>
    cases reportReliable <;> decide

/-- 第2款：信用记录、利益关系回避与关键岗位人员条件。
任一条件不满足即构成违反。 -/
@[legal_model] def technicalUnitIntegrityBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 99 "2"
        "接受委托为建设单位编制建设项目生态环境影响报告书、生态环境影响报告表的技术单位和人员，应当具有良好的信用记录，不得与负责审批建设项目生态环境影响报告书、生态环境影响报告表的生态环境主管部门或者其他有关审批部门存在任何利益关系，编制、审核等关键岗位人员应当具有相关专业技术水平和从业经历。"
     methods := [.literal]
     conclusion := "接受委托的技术单位或人员信用记录不良、与负责审批的生态环境主管部门或其他有关审批部门存在利益关系，或关键岗位人员不具备相关专业技术水平和从业经历，任一成立即构成第2款义务违反。"
     scopeNote := "只判断第2款技术单位和人员条件；不判断审批部门范围、利益关系具体认定，也不将审批部门监督管理职责纳入。‘等关键岗位’为开放式列举，具体岗位范围外部核定。"
     externalFacts := ["主体是否为接受委托编制报告书、报告表的技术单位或人员；信用记录是否良好；是否与负责审批的生态环境主管部门或者其他有关审批部门存在任何利益关系；编制、审核等关键岗位人员是否具有相关专业技术水平和从业经历。"] },
   fun entrusted creditGood interestRelation keyQualified =>
     entrusted.and ((creditGood.not).or (interestRelation.or (keyQualified.not)))⟩

theorem technical_unit_integrity_breach_iff
    (entrusted creditGood interestRelation keyQualified : FactStatus) :
    technicalUnitIntegrityBreach.expected entrusted creditGood interestRelation keyQualified =
        .established ↔
      entrusted = .established ∧
        (creditGood = .negated ∨ interestRelation = .established ∨
          keyQualified = .negated) := by
  cases entrusted <;> cases creditGood <;> cases interestRelation <;>
    cases keyQualified <;> decide

/-- 第3款前段：接受委托编制报告书、报告表的技术单位应当向生态环境主管部门备案。 -/
@[legal_model] def technicalUnitFilingBreach :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 99 "3"
        "接受委托为建设单位编制建设项目生态环境影响报告书、生态环境影响报告表的技术单位，应当报生态环境主管部门备案"
     methods := [.literal]
     conclusion := "接受委托编制报告书、报告表的技术单位未向生态环境主管部门备案的，构成第3款备案义务违反。"
     scopeNote := "只判断第3款前段技术单位备案义务；不判断备案具体程序，也不将同款生态环境主管部门监督管理职责转写为私人义务。"
     externalFacts := ["是否接受委托编制报告书或报告表；是否已报生态环境主管部门备案。"] },
   fun entrusted filed => entrusted.and filed.not⟩

theorem technical_unit_filing_breach_iff (entrusted filed : FactStatus) :
    technicalUnitFilingBreach.expected entrusted filed = .established ↔
      entrusted = .established ∧ filed = .negated := by
  cases entrusted <;> cases filed <;> decide

/-! ## 第100条：责任分配与禁止指定技术单位 -/

/-- 第一分量表示建设单位对报告内容和结论负责；第二分量表示接受委托编制报告的
技术单位对其编制的报告承担相应责任。委托不转移建设单位的责任。 -/
@[legal_model] def responsibilityAllocation :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 100 "1"
        "建设单位应当对建设项目生态环境影响报告书、生态环境影响报告表的内容和结论负责，接受委托编制建设项目生态环境影响报告书、生态环境影响报告表的技术单位对其编制的建设项目生态环境影响报告书、生态环境影响报告表承担相应责任。"
     methods := [.literal]
     conclusion := "建设单位对报告书、报告表的内容和结论负责，不因委托而免除；接受委托编制报告书、报告表的技术单位对其实际编制的报告承担相应责任。"
     scopeNote := "只标识两类主体对报告内容结论的责任归属；不判断具体责任种类、归责要件、处罚幅度或‘相应责任’的具体范围。"
     externalFacts := ["建设单位是否已形成报告书或报告表；技术单位是否接受委托并实际编制该报告书或报告表。"] },
   fun hasReport technicalUnitPrepared => (hasReport, hasReport.and technicalUnitPrepared)⟩

theorem construction_unit_responsible_iff (hasReport technicalUnitPrepared : FactStatus) :
    (responsibilityAllocation.expected hasReport technicalUnitPrepared).1 = .established ↔
      hasReport = .established := by
  rfl

theorem technical_unit_responsible_iff (hasReport technicalUnitPrepared : FactStatus) :
    (responsibilityAllocation.expected hasReport technicalUnitPrepared).2 = .established ↔
      hasReport = .established ∧ technicalUnitPrepared = .established := by
  cases hasReport <;> cases technicalUnitPrepared <;> decide

@[legal_model, legal_non_action] inductive Designator where
  | unit | individual
  deriving DecidableEq

@[legal_model] def designators : LegalModel (List Designator) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 100 "4"
        "任何单位和个人不得为建设单位指定编制建设项目生态环境影响报告书、生态环境影响报告表的技术单位。"
     methods := [.literal]
     conclusion := "第4款禁止主体为任何单位和个人，涵盖单位和自然人两类。"
     scopeNote := "只列第4款两类禁止主体；条文无主体类别例外。"
     externalFacts := ["行为主体是否属于单位或者个人。"] },
   [.unit, .individual]⟩

@[legal_model] def designatorTerms : LegalModel.EnumerationMapping designators :=
  { entries := [("任何单位", [.unit]), ("个人", [.individual])] }

/-- 任何单位和个人为建设单位指定编制报告书、报告表技术单位的，触发第4款禁令，
不因主体类别不同而存在例外。 -/
@[legal_model] def designationProhibition :
    LegalModel (Designator → FactStatus → FactStatus) :=
  ⟨{ source := designators.reading.source
     methods := [.literal]
     conclusion := "单位或者个人为建设单位指定编制生态环境影响报告书、报告表的技术单位的，触发第4款禁止；条文未设主体或同意例外。"
     scopeNote := "只判断第4款‘为建设单位指定技术单位’禁令；不判断推荐、信息提供等是否构成‘指定’，该认定由外部核定；不判断审批机关监督职责。"
     externalFacts := ["行为主体属于单位还是个人；是否存在为建设单位指定编制报告书、报告表技术单位的行为。"] },
   fun _ designated => designated⟩

theorem designation_prohibition_iff (who : Designator) (designated : FactStatus) :
    designationProhibition.expected who designated = .established ↔
      designated = .established := by
  cases who <;> cases designated <;> decide

/-! ## 第101条：重大影响报告书项目的公众参与与说明附具 -/

@[legal_model] structure MajorProjectConsultation where
  majorImpact : FactStatus
  reportBookRequired : FactStatus
  nonDisclosure : FactStatus
  heldForum : FactStatus
  explainedToAffected : FactStatus
  fullySolicited : FactStatus
  beforeSubmission : FactStatus
  deriving DecidableEq

/-- 第1款公众参与义务。第1款句首“除国家规定不予公开的情形外”为例外，
例外成立时第1款义务不成立。成立表示义务违反。 -/
@[legal_model] def publicConsultationBreach :
    LegalModel (MajorProjectConsultation → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 101 "1"
        "除国家规定不予公开的情形外，对生态环境可能造成重大影响、应当编制生态环境影响报告书的建设项目，建设单位应当在报批建设项目生态环境影响报告书前，举行论证会、听证会，或者采取其他形式，向可能受影响的公众说明情况，充分征求有关单位、专家和公众的意见。"
     methods := [.literal]
     conclusion := "对可能造成重大生态环境影响且应编制报告书的建设项目，除国家规定不予公开情形外，建设单位应在报批报告书前举行论证会、听证会或采取其他形式，向可能受影响公众说明情况，并充分征求有关单位、专家和公众意见；任一要件未满足即构成第1款义务违反。"
     scopeNote := "只判断第1款报批前公众参与程序义务；不判断‘重大影响’‘充分征求’的实体标准，也不判断审批结果。例外仅限‘国家规定不予公开的情形’，其认定由外部核定。"
     externalFacts := ["项目是否可能造成重大生态环境影响；是否应当编制生态环境影响报告书；是否存在国家规定不予公开的情形；是否举行论证会、听证会或者采取其他形式；是否向可能受影响的公众说明情况；是否充分征求有关单位、专家和公众的意见；前述参与是否在报批报告书之前完成。"] },
   fun f =>
     let scope := f.majorImpact.and f.reportBookRequired
     let compliance := f.heldForum.and
       (f.explainedToAffected.and (f.fullySolicited.and f.beforeSubmission))
     scope.and (f.nonDisclosure.not.and compliance.not)⟩

theorem public_consultation_breach_iff (f : MajorProjectConsultation) :
    publicConsultationBreach.expected f = .established ↔
      f.majorImpact = .established ∧ f.reportBookRequired = .established ∧
      f.nonDisclosure = .negated ∧
      (f.heldForum = .negated ∨ f.explainedToAffected = .negated ∨
        f.fullySolicited = .negated ∨ f.beforeSubmission = .negated) := by
  simp only [publicConsultationBreach]
  rw [FactStatus.and_eq_established_iff]
  constructor
  · rintro ⟨hscope, hexception⟩
    rw [FactStatus.and_eq_established_iff] at hscope
    rw [FactStatus.and_eq_established_iff, not_established_iff, not_established_iff] at hexception
    rcases hscope with ⟨hmajor, hreport⟩
    rcases hexception with ⟨hexception', hcompliance⟩
    rw [and_negated_iff] at hcompliance
    rcases hcompliance with hheld | hrest
    · exact ⟨hmajor, hreport, hexception', Or.inl hheld⟩
    · rw [and_negated_iff] at hrest
      rcases hrest with hexplained | hrest2
      · exact ⟨hmajor, hreport, hexception', Or.inr (Or.inl hexplained)⟩
      · rw [and_negated_iff] at hrest2
        rcases hrest2 with hsolicited | hbefore
        · exact ⟨hmajor, hreport, hexception',
            Or.inr (Or.inr (Or.inl hsolicited))⟩
        · exact ⟨hmajor, hreport, hexception',
            Or.inr (Or.inr (Or.inr hbefore))⟩
  · rintro ⟨hmajor, hreport, hexception, hdisjunction⟩
    constructor
    · exact (FactStatus.and_eq_established_iff _ _).mpr ⟨hmajor, hreport⟩
    · apply (FactStatus.and_eq_established_iff _ _).mpr
      constructor
      · exact (not_established_iff _).mpr hexception
      · apply (not_established_iff _).mpr
        rcases hdisjunction with hheld | hexplained | hsolicited | hbefore
        · exact (and_negated_iff _ _).mpr (Or.inl hheld)
        · exact (and_negated_iff _ _).mpr
            (Or.inr ((and_negated_iff _ _).mpr (Or.inl hexplained)))
        · exact (and_negated_iff _ _).mpr
            (Or.inr ((and_negated_iff _ _).mpr
              (Or.inr ((and_negated_iff _ _).mpr (Or.inl hsolicited)))))
        · exact (and_negated_iff _ _).mpr
            (Or.inr ((and_negated_iff _ _).mpr
              (Or.inr ((and_negated_iff _ _).mpr (Or.inr hbefore)))))

@[legal_model] structure AttachmentFacts where
  nonDisclosure : FactStatus
  submitted : FactStatus
  attachedExplanation : FactStatus
  deriving DecidableEq

/-- 第2款附具说明义务。Bool 为读法选择而非案件事实：
- `false`：仅按第2款文字，报批报告书未附具说明即违反，不考虑第1款不予公开例外；
- `true`：第1款句首不予公开例外及于第2款，存在不予公开情形时本款义务不成立。
两种读法并列保留，不指定优先解释。 -/
@[legal_model] def attachmentRequirement :
    LegalModel (Bool → AttachmentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 101 "2"
        "建设单位报批的生态环境影响报告书应当附具对有关单位、专家和公众的意见采纳或者不采纳的说明。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 101 "1"
          "除国家规定不予公开的情形外，对生态环境可能造成重大影响、应当编制生态环境影响报告书的建设项目，建设单位应当在报批建设项目生态环境影响报告书前，举行论证会、听证会，或者采取其他形式，向可能受影响的公众说明情况，充分征求有关单位、专家和公众的意见。",
          .relatedProvision, "第1款句首规定不予公开例外；其是否及于第2款附具说明义务存在两种读法。"⟩]
     conclusion := "第2款要求报批报告书附具对有关单位、专家和公众意见采纳或者不采纳的说明。读法 false 按本款文字独立适用；读法 true 将第1款句首不予公开例外及于本款。"
     scopeNote := "Bool 只表示解释读法，不是事实输入；两读法并列保留，不指定优先解释。已附具说明且提交成立时，两种读法均不构成违反。"
     assumptions := ["读法 false：第2款不以第1款不予公开为例外。读法 true：不予公开时第2款附具说明义务不适用。"]
     externalFacts := ["是否存在国家规定不予公开的情形；是否报批生态环境影响报告书；是否附具对有关单位、专家和公众意见采纳或者不采纳的说明。"] },
   fun exceptionCovers f =>
     let rectified :=
       if exceptionCovers then f.nonDisclosure.not.and f.attachedExplanation.not
       else f.attachedExplanation.not
     f.submitted.and rectified⟩

theorem attachment_breach_iff (exceptionCovers : Bool) (f : AttachmentFacts) :
    attachmentRequirement.expected exceptionCovers f = .established ↔
      f.submitted = .established ∧
      (if exceptionCovers then f.nonDisclosure = .negated else True) ∧
      f.attachedExplanation = .negated := by
  rcases f with ⟨nonDisclosure, submitted, attachedExplanation⟩
  cases exceptionCovers <;> cases nonDisclosure <;> cases submitted <;>
    cases attachedExplanation <;> decide

theorem attachment_exception_readings_diverge :
    attachmentRequirement.expected true ⟨.established, .established, .negated⟩ = .negated ∧
    attachmentRequirement.expected false ⟨.established, .established, .negated⟩ = .established := by
  decide

theorem attachment_readings_agree_without_exception (f : AttachmentFacts) :
    attachmentRequirement.expected true { f with nonDisclosure := .negated } =
      attachmentRequirement.expected false { f with nonDisclosure := .negated } := by
  rcases f with ⟨_, submitted, attachedExplanation⟩
  cases submitted <;> cases attachedExplanation <;> rfl

/-- 两种例外适用范围读法的候选解释，均未经有权解释确认。 -/
@[legal_model] def attachmentScopeCandidates :
    LegalModel (Bool → Interpretation.Candidate AttachmentFacts) :=
  ⟨{ attachmentRequirement.reading with
     conclusion := "将第1款句首‘国家规定不予公开的情形’例外是否及于第2款附具说明义务列为两个并列候选读法。"
     scopeNote := "只比较该例外对第2款附具说明义务的适用范围；不判断审批或说明内容充分性。"
     assumptions := ["候选状态均为 unverified，尚未获有权解释确认，不进入现行规则集。"] },
   fun exceptionCovers => {
     id := if exceptionCovers then "attachment.exception-applies" else "attachment.paragraph-only"
     provisionId := "cn_07_001:2026-08-15:101.2"
     methods := if exceptionCovers then [.literal, .systematic] else [.literal]
     basis := { kind := .statutoryText,
                sourceTitle := "中华人民共和国生态环境法典第一百零一条",
                scopeNote := if exceptionCovers then
                  "第1款句首‘除国家规定不予公开的情形外’及于第2款附具说明义务。" else
                  "第2款未规定例外，按本款文字独立适用。" }
     status := .unverified
     applies := fun _ => True
     holds := fun f => attachmentRequirement.expected exceptionCovers f = .established
   }⟩

theorem attachment_candidates_pending :
    (attachmentScopeCandidates.expected false).isCurrent = false ∧
    (attachmentScopeCandidates.expected true).isCurrent = false := by
  simp [attachmentScopeCandidates, Interpretation.Candidate.isCurrent,
    Interpretation.CandidateStatus.inCurrentRuleSet]

/-! ## 第108条：建设、运行过程中实施对策措施 -/

/-- 成立表示未实施报告书、报告表或审批意见提出的对策措施，构成义务违反。 -/
@[legal_model] def measureImplementationBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 108 "1"
        "建设项目建设、运行过程中，建设单位应当实施生态环境影响报告书、生态环境影响报告表及其审批部门审批意见中提出的生态环境保护对策措施。"
     methods := [.literal]
     conclusion := "建设项目处于建设、运行过程中，建设单位未实施报告书或报告表中的生态环境保护对策措施，或未实施审批部门审批意见中提出的生态环境保护对策措施的，构成第108条义务违反。"
     scopeNote := "只判断建设单位在建设、运行过程中实施已提出对策措施的义务；不判断审批程序、报告质量或措施技术可行性。报告书、报告表中的措施与审批意见中的措施分别取证。"
     externalFacts := ["项目是否处于建设或者运行过程中；报告书或报告表提出的生态环境保护对策措施是否已全部实施；审批部门审批意见中提出的生态环境保护对策措施是否已全部实施。"] },
   fun inPhase reportCompliance approvalCompliance =>
     inPhase.and ((reportCompliance.not).or approvalCompliance.not)⟩

theorem measure_implementation_breach_iff
    (inPhase reportCompliance approvalCompliance : FactStatus) :
    measureImplementationBreach.expected inPhase reportCompliance approvalCompliance =
        .established ↔
      inPhase = .established ∧
        (reportCompliance = .negated ∨ approvalCompliance = .negated) := by
  cases inPhase <;> cases reportCompliance <;> cases approvalCompliance <;> decide

/-- 报告措施已实施不能替代审批意见措施的实施义务。 -/
theorem approval_measures_independent (inPhase approvalCompliance : FactStatus) :
    measureImplementationBreach.expected inPhase .established approvalCompliance =
      inPhase.and approvalCompliance.not := by
  cases inPhase <;> cases approvalCompliance <;> rfl

/-! ## 第109条：不符合经审批报告书、报告表情形后的后评价与备案 -/

/-- 第1分句：建设、运行过程中产生不符合经审批报告书、报告表情形时，建设单位应组织
后评价、采取改进措施并报规定部门备案。末句原审批部门“可以责成”属授权性裁量，
不转写为建设单位或审批部门的强制义务。 -/
@[legal_model] def postEvaluationBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 109 "1"
        "建设项目建设、运行过程中产生不符合经审批的生态环境影响报告书、生态环境影响报告表的情形的，建设单位应当组织生态环境影响的后评价，采取改进措施，并报原生态环境影响报告书、生态环境影响报告表审批部门和建设项目审批部门备案"
     methods := [.literal, .systematic]
     conclusion := "建设、运行过程中产生不符合经审批报告书、报告表情形时，建设单位未组织生态环境影响后评价、未采取改进措施或未向规定部门备案，任一成立即构成第109条义务违反。"
     scopeNote := "只判断第一分句建设单位的主动义务；不判断‘不符合’的具体认定，也不将末句原审批部门‘可以责成’转写为建设单位或审批部门的强制义务。经审批状态作为外部事实，不在此重述审批程序。"
     externalFacts := ["项目是否处于建设或运行过程中；是否产生不符合经审批报告书、报告表的情形；是否组织生态环境影响后评价；是否采取改进措施；是否向原报告书、报告表审批部门和建设项目审批部门备案（同一部门时按一次备案处理）。"] },
   fun inPhase inconsistent postEvaluation improvement filed =>
     let trigger := inPhase.and inconsistent
     let compliance := postEvaluation.and (improvement.and filed)
     trigger.and compliance.not⟩

theorem post_evaluation_breach_iff
    (inPhase inconsistent postEvaluation improvement filed : FactStatus) :
    postEvaluationBreach.expected inPhase inconsistent postEvaluation improvement filed =
        .established ↔
      inPhase = .established ∧ inconsistent = .established ∧
        (postEvaluation = .negated ∨ improvement = .negated ∨ filed = .negated) := by
  simp only [postEvaluationBreach]
  rw [FactStatus.and_eq_established_iff]
  constructor
  · rintro ⟨htrigger, hcompliance⟩
    rw [FactStatus.and_eq_established_iff] at htrigger
    rw [not_established_iff, and_negated_iff] at hcompliance
    rcases htrigger with ⟨hinPhase, hinconsistent⟩
    rcases hcompliance with hpost | hrest
    · exact ⟨hinPhase, hinconsistent, Or.inl hpost⟩
    · rw [and_negated_iff] at hrest
      rcases hrest with himprove | hfiled
      · exact ⟨hinPhase, hinconsistent, Or.inr (Or.inl himprove)⟩
      · exact ⟨hinPhase, hinconsistent, Or.inr (Or.inr hfiled)⟩
  · rintro ⟨hinPhase, hinconsistent, hdisjunction⟩
    constructor
    · exact (FactStatus.and_eq_established_iff _ _).mpr ⟨hinPhase, hinconsistent⟩
    · apply (not_established_iff _).mpr
      rcases hdisjunction with hpost | himprove | hfiled
      · exact (and_negated_iff _ _).mpr (Or.inl hpost)
      · exact (and_negated_iff _ _).mpr (Or.inr ((and_negated_iff _ _).mpr (Or.inl himprove)))
      · exact (and_negated_iff _ _).mpr (Or.inr ((and_negated_iff _ _).mpr (Or.inr hfiled)))

/-- 模型绑定回归：各模型主法源条号与候选读法的方法标记不得漂移。
本示例不是实体法命题，只校验编译后模型绑定元数据。 -/
example :
    eiaSubjects.provision.article = ArticleId.ordinary 83 ∧
    planImplementationProhibition.provision.article = ArticleId.ordinary 83 ∧
    projectCommencementProhibition.provision.article = ArticleId.ordinary 83 ∧
    impactDegrees.provision.article = ArticleId.ordinary 95 ∧
    eiaDocuments.provision.article = ArticleId.ordinary 95 ∧
    reportContents.provision.article = ArticleId.ordinary 96 ∧
    preparationModes.provision.article = ArticleId.ordinary 98 ∧
    standardsBreach.provision.article = ArticleId.ordinary 98 ∧
    reportingQualityBreach.provision.article = ArticleId.ordinary 99 ∧
    technicalUnitIntegrityBreach.provision.article = ArticleId.ordinary 99 ∧
    technicalUnitFilingBreach.provision.article = ArticleId.ordinary 99 ∧
    responsibilityAllocation.provision.article = ArticleId.ordinary 100 ∧
    designators.provision.article = ArticleId.ordinary 100 ∧
    publicConsultationBreach.provision.article = ArticleId.ordinary 101 ∧
    attachmentRequirement.provision.article = ArticleId.ordinary 101 ∧
    attachmentScopeCandidates.provision.article = ArticleId.ordinary 101 ∧
    measureImplementationBreach.provision.article = ArticleId.ordinary 108 ∧
    postEvaluationBreach.provision.article = ArticleId.ordinary 109 ∧
    (attachmentScopeCandidates.expected true).methods = [.literal, .systematic] ∧
    (attachmentScopeCandidates.expected false).methods = [.literal] := by
  decide

end CnLaw.Semantics.Ecology.EcologicalCode.EnvironmentalImpactAssessment
