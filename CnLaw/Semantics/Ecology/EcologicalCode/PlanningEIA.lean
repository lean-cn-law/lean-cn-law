import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国生态环境法典》· 规划环境影响评价核心规则

《中华人民共和国生态环境法典》自 2026-08-15 施行（`cn_07_001`）。本模块锚定
仓库固定来源锚点 `lexifina/china-law@8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f`
中 `法律/生态环境法典/第0086条.md` 至 `第0094条.md` 的逐条原文，并与全国骨架
`CnLawNational/S/Ecology/S001/Part001.lean` 的条、款、项编号交叉核对，建模
规划环境影响评价专题中可判定的义务、审查程序、公众参与、审批禁令与跟踪评价规则。

阅读导航：
- 第86条：国土空间规划及区域、流域、海域建设开发利用规划，由法定编制机关在编制
  过程中组织环评并编写篇章或者说明；篇章或者说明的内容与随草案报送要求；未编写者
  审批机关不予审批；
- 第87条：法定专项规划编制机关在编制过程中组织环评并提出报告书；其中指导性规划
  依第2款转致第86条；
- 第88条：规划具体范围的确定主体与国务院批准程序；省级政府要求县级规划环评的
  裁量授权及具体办法制定；
- 第89条：专项规划环境影响报告书的三项法定内容；
- 第90条：特定专项规划报批前公众参与及不予公开例外；认真考虑意见并附具采纳或者
  不采纳说明；
- 第91条：专项规划编制机关报批时一并附送报告书；未附送者审批机关不予审批；
- 第92条：设区的市级以上人民政府审批前组织审查小组并取得书面审查意见；专家随机
  抽取；省级以上部门审批的专项规划审查办法制定主体；
- 第93条：审查小组提出修改意见后的修改完善、采纳说明与不采纳理由；审批决策依据；
  未采纳报告书结论及审查意见的说明与存档；
- 第94条：重大影响规划实施后的跟踪评价、报告通报及明显不良影响时的改进措施。

建模口径：事实一律用三值 `FactStatus`。义务违反类、禁止类模型中的 `established`
表示义务违反成立或禁止条件被触发，不代表行为合法；授权、权限配置类模型中的
`established` 只表示法定主体、条件或授权配置具备，不表示相应机关必须行使该权力，
也不表示已有实际行为。开放概念、机关实际职权与程序事实、“重大影响”“明显不良”
“及时”“重要依据”等评价性要件以及规划具体范围等均由外部核定，不自行设定数值
阈值或代替机关判断。

本模块不重复建设项目环评专题覆盖的第83、95、96、98至101、108、109条，亦不建模
开放上游 PR 已覆盖的第102、106、107条。第84条（客观公开公正原则与国家鼓励参与）
与第85条（基础数据库、评价指标体系与科学研究鼓励）属原则性、政策性表述，未在本
模块转写为私人义务。第86至94条中的公权力组织、审查、审批与权限配置规则按其
法定文字建模，仅判断法定条件是否具备或程序义务是否违反，不将政策性鼓励、授权性
“可以”或机关内部职责转换为私人义务。第90条第2款附具说明义务是否受第1款句末
“国家规定不予公开的情形”例外约束存在两种合法读法，本模块并列保留并显式证明
分歧，不指定优先解释。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.PlanningEIA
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

@[legal_auxiliary "三值逻辑否定为负状态与原状态成立的等价式，与具体法条及事实内容无关"]
private theorem not_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

@[legal_auxiliary "三值逻辑合取为负状态的等价式，与具体法条及事实内容无关"]
private theorem and_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑三项合取为负状态的等价式，与具体法条及事实内容无关"]
private theorem conjunction3_negated_iff (a b c : FactStatus) :
    a.and (b.and c) = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated := by
  cases a <;> cases b <;> cases c <;> decide

@[legal_auxiliary "三值逻辑四项合取为负状态的等价式，与具体法条及事实内容无关"]
private theorem conjunction4_negated_iff (a b c d : FactStatus) :
    a.and (b.and (c.and d)) = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated ∨ d = .negated := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-! ## 第86条：一般规划篇章或者说明义务、内容与审批禁令 -/

@[legal_model, legal_non_action] inductive PlanDraftingAuthority where
  | stateCouncilDepartment
  | localGovernmentAtOrAboveDistrictedCity
  | localGovernmentDepartmentAtOrAboveDistrictedCity
  deriving DecidableEq

@[legal_model] def planningAuthorities : LegalModel (List PlanDraftingAuthority) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 86 "1"
        "国务院有关部门、设区的市级以上地方人民政府及其有关部门，对其组织编制的国土空间规划，区域、流域、海域的建设、开发利用规划，应当在规划编制过程中组织进行生态环境影响评价，编写该规划有关生态环境影响的篇章或者说明。"
     methods := [.literal]
     conclusion := "第86条第1款所列规划编制机关包括国务院有关部门、设区的市级以上地方人民政府及其有关部门三类。"
     scopeNote := "只列本款规定的规划编制机关类别；不判断具体机关是否为国务院有关部门或设区的市级以上地方人民政府及其有关部门，该主体资格由外部核定。"
     externalFacts := ["具体机关是否属于国务院有关部门、设区的市级以上地方人民政府或者其有关部门。"] },
   [.stateCouncilDepartment, .localGovernmentAtOrAboveDistrictedCity,
    .localGovernmentDepartmentAtOrAboveDistrictedCity]⟩

@[legal_model] def planningAuthorityTerms :
    LegalModel.EnumerationMapping planningAuthorities :=
  { entries := [
      ("国务院有关部门", [.stateCouncilDepartment]),
      ("设区的市级以上地方人民政府", [.localGovernmentAtOrAboveDistrictedCity]),
      ("设区的市级以上地方人民政府及其有关部门",
        [.localGovernmentDepartmentAtOrAboveDistrictedCity])] }

@[legal_model, legal_non_action] inductive GeneralPlan where
  | territorialSpatial
  | regionalBasinSeaDevelopment
  deriving DecidableEq

@[legal_model] def generalPlans : LegalModel (List GeneralPlan) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 86 "1"
        "国务院有关部门、设区的市级以上地方人民政府及其有关部门，对其组织编制的国土空间规划，区域、流域、海域的建设、开发利用规划，应当在规划编制过程中组织进行生态环境影响评价，编写该规划有关生态环境影响的篇章或者说明。"
     methods := [.literal]
     conclusion := "第86条第1款适用篇章或者说明义务的规划包括国土空间规划以及区域、流域、海域的建设、开发利用规划。"
     scopeNote := "只列第86条第1款明列的规划类别；具体规划是否属于上述类别及是否由法定机关组织编制，由外部核定。"
     externalFacts := ["具体规划是否属于国土空间规划或者区域、流域、海域的建设、开发利用规划。"] },
   [.territorialSpatial, .regionalBasinSeaDevelopment]⟩

@[legal_model] def generalPlanTerms : LegalModel.EnumerationMapping generalPlans :=
  { entries := [
      ("国土空间规划", [.territorialSpatial]),
      ("区域、流域、海域的建设、开发利用规划", [.regionalBasinSeaDevelopment])] }

/-- 第86条第1款义务违反：法定编制机关就法定规划在编制过程中未组织进行生态环境
影响评价，或者未编写有关生态环境影响的篇章或者说明。成立表示义务违反。 -/
@[legal_model] def generalPlanEiaBreach :
    LegalModel (PlanDraftingAuthority → GeneralPlan →
      FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 86 "1"
        "国务院有关部门、设区的市级以上地方人民政府及其有关部门，对其组织编制的国土空间规划，区域、流域、海域的建设、开发利用规划，应当在规划编制过程中组织进行生态环境影响评价，编写该规划有关生态环境影响的篇章或者说明。"
     methods := [.literal]
     conclusion := "法定编制机关对其组织编制的法定一般规划，在规划编制过程中未组织进行生态环境影响评价，或者未编写规划有关生态环境影响的篇章或者说明的，任一成立即构成第86条第1款义务违反。"
     scopeNote := "只判断第86条第1款组织评价与编写篇章或者说明两项义务；不判断篇章或者说明的内容质量、是否随草案报送或审批结果。规划是否处于编制过程以及是否由该机关组织编制由外部核定。"
     externalFacts := ["具体规划是否处于编制过程中；是否由该机关组织编制；是否已组织进行生态环境影响评价；是否已编写有关生态环境影响的篇章或者说明。"] },
   fun _ _ inPreparation assessed wroteChapterOrExplanation =>
     inPreparation.and (assessed.not.or wroteChapterOrExplanation.not)⟩

theorem general_plan_eia_breach_iff
    (authority : PlanDraftingAuthority) (plan : GeneralPlan)
    (inPreparation assessed wroteChapterOrExplanation : FactStatus) :
    generalPlanEiaBreach.expected authority plan inPreparation assessed
        wroteChapterOrExplanation = .established ↔
      inPreparation = .established ∧
        (assessed = .negated ∨ wroteChapterOrExplanation = .negated) := by
  simp only [generalPlanEiaBreach, FactStatus.and_eq_established_iff,
    or_established_iff, not_established_iff]

@[legal_model, legal_non_action] inductive ChapterContent where
  | impactAnalysisPredictionAssessment
  | preventionAndMitigationMeasures
  deriving DecidableEq

@[legal_model] def chapterContents : LegalModel (List ChapterContent) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 86 "2"
        "规划有关生态环境影响的篇章或者说明，应当对规划实施后可能造成的生态环境影响作出分析、预测和评估，提出预防或者减轻不良生态环境影响的对策和措施，作为规划草案的组成部分一并报送规划审批机关。"
     methods := [.literal]
     conclusion := "第86条第2款要求篇章或者说明包括对规划实施后可能造成的生态环境影响作出分析、预测和评估，以及提出预防或者减轻不良生态环境影响的对策和措施两项内容。"
     scopeNote := "只列第86条第2款篇章或者说明的两项实体内容；不判断分析、预测、评估的具体方法、深度或措施的技术可行性。"
     externalFacts := ["篇章或者说明是否实际包含各法定内容。"] },
   [.impactAnalysisPredictionAssessment, .preventionAndMitigationMeasures]⟩

@[legal_model] def chapterContentTerms : LegalModel.EnumerationMapping chapterContents :=
  { entries := [
      ("对规划实施后可能造成的生态环境影响作出分析、预测和评估",
        [.impactAnalysisPredictionAssessment]),
      ("提出预防或者减轻不良生态环境影响的对策和措施",
        [.preventionAndMitigationMeasures])] }

/-- 第86条第2款篇章或者说明内容完整性：两项内容须同时具备；任一项未包含即不满足，
任一项未核定则整体未定。 -/
@[legal_model] def chapterContentCoverage :
    LegalModel ((ChapterContent → FactStatus) → FactStatus) :=
  ⟨{ chapterContents.reading with
     conclusion := "篇章或者说明须同时包括第86条第2款所列两项内容；任一项未包含即不满足本款内容要求，任一项未核定则整体未定。"
     scopeNote := "只判断第86条第2款篇章或者说明的内容齐备性；不判断各项分析、预测、评估和措施的实质质量，也不判断是否作为规划草案组成部分报送。"
     externalFacts := ["篇章或者说明是否实际包含各项法定内容。"] },
   fun included => FactStatus.all (chapterContents.expected.map included)⟩

theorem chapter_content_complete_iff (included : ChapterContent → FactStatus) :
    chapterContentCoverage.expected included = .established ↔
      ∀ item, included item = .established := by
  simp only [chapterContentCoverage, chapterContents,
    FactStatus.all_eq_established_iff, List.mem_map]
  constructor
  · intro h item
    apply h
    exact ⟨item, by cases item <;> simp, rfl⟩
  · rintro h _ ⟨item, _, rfl⟩
    exact h item

/-- 第86条第2款后段：篇章或者说明应作为规划草案的组成部分一并报送规划审批机关。
成立表示在报送规划草案时未将该篇章或者说明作为组成部分一并报送的义务违反。 -/
@[legal_model] def chapterSubmissionBreach :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 86 "2"
        "规划有关生态环境影响的篇章或者说明，应当对规划实施后可能造成的生态环境影响作出分析、预测和评估，提出预防或者减轻不良生态环境影响的对策和措施，作为规划草案的组成部分一并报送规划审批机关。"
     methods := [.literal]
     conclusion := "报送规划草案时，未将有关生态环境影响的篇章或者说明作为规划草案的组成部分一并报送规划审批机关的，构成第86条第2款后段义务违反。"
     scopeNote := "只判断报送草案时的随附义务；未报送规划草案本身不依本模型判断。不判断篇章或者说明内容质量或审批结果。"
     externalFacts := ["是否向规划审批机关报送规划草案；是否将篇章或者说明作为规划草案的组成部分一并报送。"] },
   fun draftSubmitted submittedAsPart =>
     draftSubmitted.and submittedAsPart.not⟩

theorem chapter_submission_breach_iff (draftSubmitted submittedAsPart : FactStatus) :
    chapterSubmissionBreach.expected draftSubmitted submittedAsPart = .established ↔
      draftSubmitted = .established ∧ submittedAsPart = .negated := by
  simp only [chapterSubmissionBreach, FactStatus.and_eq_established_iff,
    not_established_iff]

/-- 第86条第3款审批禁令：未编写篇章或者说明的规划草案，审批机关不予审批。
成立表示该审批禁令的条件被触发，即审批机关不得审批该规划草案。 -/
@[legal_model] def approvalWithoutChapterProhibition :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 86 "3"
        "未编写有关生态环境影响的篇章或者说明的规划草案，审批机关不予审批。"
     methods := [.literal]
     conclusion := "规划草案未编写有关生态环境影响的篇章或者说明，且审批机关正在审批该规划草案的，触发第86条第3款不予审批禁令。"
     scopeNote := "只判断第86条第3款审批机关不予审批的禁令条件；不判断编制机关是否已构成第86条第1款义务违反，也不判断审批机关的内部审批程序。"
     externalFacts := ["规划草案是否未编写有关生态环境影响的篇章或者说明；审批机关是否正在审批该规划草案。"] },
   fun lacksChapterOrExplanation underApproval =>
     lacksChapterOrExplanation.and underApproval⟩

theorem approval_without_chapter_prohibition_iff
    (lacksChapterOrExplanation underApproval : FactStatus) :
    approvalWithoutChapterProhibition.expected lacksChapterOrExplanation
        underApproval = .established ↔
      lacksChapterOrExplanation = .established ∧ underApproval = .established := by
  simp only [approvalWithoutChapterProhibition, FactStatus.and_eq_established_iff]

/-- 已编写篇章或者说明时，第86条第3款不予审批禁令不成立。 -/
theorem complete_chapter_excludes_approval_prohibition (underApproval : FactStatus) :
    approvalWithoutChapterProhibition.expected .negated underApproval = .negated := by
  cases underApproval <;> rfl

/-! ## 第87条：专项规划报告书义务与指导性规划转致 -/

@[legal_model, legal_non_action] inductive SpecialPlanField where
  | industry
  | agriculture
  | forestry
  | energy
  | waterConservancy
  | transportation
  | urbanAndIndustrialParkConstruction
  | tourism
  | naturalResourceDevelopment
  deriving DecidableEq

@[legal_model] def specialPlanFields : LegalModel (List SpecialPlanField) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 87 "1"
        "国务院有关部门、设区的市级以上地方人民政府及其有关部门，对其组织编制的工业、农业、林业、能源、水利、交通、城市和产业园区建设、旅游、自然资源开发的有关专项规划，应当在规划编制过程中组织进行生态环境影响评价，并向审批该专项规划的机关提出生态环境影响报告书。"
     methods := [.literal]
     conclusion := "第87条第1款所列专项规划领域包括工业、农业、林业、能源、水利、交通、城市和产业园区建设、旅游、自然资源开发九类。"
     scopeNote := "只列第87条第1款明列的九类专项规划领域；具体规划是否属于专项规划及相应领域、是否由法定机关组织编制，由外部核定。"
     externalFacts := ["具体专项规划所属领域及是否由法定机关组织编制。"] },
   [.industry, .agriculture, .forestry, .energy, .waterConservancy,
    .transportation, .urbanAndIndustrialParkConstruction, .tourism,
    .naturalResourceDevelopment]⟩

@[legal_model] def specialPlanFieldTerms :
    LegalModel.EnumerationMapping specialPlanFields :=
  { entries := [
      ("工业", [.industry]),
      ("农业", [.agriculture]),
      ("林业", [.forestry]),
      ("能源", [.energy]),
      ("水利", [.waterConservancy]),
      ("交通", [.transportation]),
      ("城市和产业园区建设", [.urbanAndIndustrialParkConstruction]),
      ("旅游", [.tourism]),
      ("自然资源开发", [.naturalResourceDevelopment])] }

@[legal_model, legal_non_action] inductive SpecialPlanKind where
  | reportBookSpecialPlan
  | guidingSpecialPlan
  deriving DecidableEq

@[legal_model] def specialPlanKinds : LegalModel (List SpecialPlanKind) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 87 "1"
        "国务院有关部门、设区的市级以上地方人民政府及其有关部门，对其组织编制的工业、农业、林业、能源、水利、交通、城市和产业园区建设、旅游、自然资源开发的有关专项规划，应当在规划编制过程中组织进行生态环境影响评价，并向审批该专项规划的机关提出生态环境影响报告书。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 87 "2"
          "前款所列专项规划中的指导性规划，依照本法第八十六条规定进行生态环境影响评价。",
          .relatedProvision, "第87条第2款将前款专项规划中的指导性规划转致第86条。"⟩]
     conclusion := "第87条第1款‘有关专项规划’原则上属于提出生态环境影响报告书的专项规划；第2款将其中‘指导性规划’区分出来，转致第86条进行生态环境影响评价。"
     scopeNote := "只区分适用第87条第1款报告书程序的专项规划与适用第87条第2款转致第86条的指导性规划；‘指导性规划’的认定由外部核定。"
     externalFacts := ["具体专项规划是否属于指导性规划。"] },
   [.reportBookSpecialPlan, .guidingSpecialPlan]⟩

@[legal_model] def specialPlanKindTerms :
    LegalModel.EnumerationMapping specialPlanKinds :=
  { entries := [
      ("有关专项规划", [.reportBookSpecialPlan]),
      ("指导性规划", [.guidingSpecialPlan])] }

@[legal_model, legal_non_action] inductive PlanEiaOutput where
  | chapterOrExplanation
  | reportBook
  deriving DecidableEq

@[legal_model] def planEiaOutputs : LegalModel (List PlanEiaOutput) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 87 "2"
        "前款所列专项规划中的指导性规划，依照本法第八十六条规定进行生态环境影响评价。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 86 "1"
          "国务院有关部门、设区的市级以上地方人民政府及其有关部门，对其组织编制的国土空间规划，区域、流域、海域的建设、开发利用规划，应当在规划编制过程中组织进行生态环境影响评价，编写该规划有关生态环境影响的篇章或者说明。",
          .relatedProvision, "第87条第2款转致的第86条要求编写有关生态环境影响的篇章或者说明。"⟩,
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 87 "1"
          "国务院有关部门、设区的市级以上地方人民政府及其有关部门，对其组织编制的工业、农业、林业、能源、水利、交通、城市和产业园区建设、旅游、自然资源开发的有关专项规划，应当在规划编制过程中组织进行生态环境影响评价，并向审批该专项规划的机关提出生态环境影响报告书。",
          .relatedProvision, "第87条第1款要求专项规划提出生态环境影响报告书。"⟩]
     conclusion := "规划生态环境影响评价的法定成果形式包括篇章或者说明与生态环境影响报告书；第86条一般规划采用篇章或者说明，第87条第1款专项规划采用报告书，第87条第2款指导性规划转致第86条采用篇章或者说明。"
     scopeNote := "只列出第86、87条涉及的两种规划环评成果形式；不判断具体成果内容质量、审批或审查结果。"
     externalFacts := ["具体规划应提出的法定成果形式。"] },
   [.chapterOrExplanation, .reportBook]⟩

@[legal_model] def planEiaOutputTerms : LegalModel.EnumerationMapping planEiaOutputs :=
  { entries := [
      ("篇章或者说明", [.chapterOrExplanation]),
      ("生态环境影响报告书", [.reportBook])] }

/-- 第87条转致后成果形式：非指导性专项规划对应报告书；指导性专项规划依第2款
转致第86条，对应篇章或者说明。 -/
@[legal_model] def specialPlanRequiredOutput :
    LegalModel (SpecialPlanKind → PlanEiaOutput) :=
  ⟨{ specialPlanKinds.reading with
     conclusion := "非指导性专项规划依第87条第1款提出生态环境影响报告书；指导性专项规划依第87条第2款转致第86条，提交篇章或者说明。"
     scopeNote := "只判断第87条两类专项规划对应的法定成果形式；不判断具体规划是否应提出报告书以外内容，也不排除其他法律另有要求。"
     externalFacts := ["具体专项规划是否属于指导性规划。"] },
   fun kind => match kind with
     | .reportBookSpecialPlan => .reportBook
     | .guidingSpecialPlan => .chapterOrExplanation⟩

theorem special_plan_required_output_iff (kind : SpecialPlanKind) :
    (specialPlanRequiredOutput.expected kind = .reportBook ↔
      kind = .reportBookSpecialPlan) ∧
    (specialPlanRequiredOutput.expected kind = .chapterOrExplanation ↔
      kind = .guidingSpecialPlan) := by
  cases kind <;> decide

/-- 第87条义务违反：非指导性专项规划在编制过程中未组织环评或者未向审批机关提出
报告书的；指导性专项规划未组织环评或者未按第86条编写篇章或者说明的。
成立表示义务违反。 -/
@[legal_model] def specialPlanEiaBreach :
    LegalModel (SpecialPlanField → SpecialPlanKind →
      FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 87 "1"
        "国务院有关部门、设区的市级以上地方人民政府及其有关部门，对其组织编制的工业、农业、林业、能源、水利、交通、城市和产业园区建设、旅游、自然资源开发的有关专项规划，应当在规划编制过程中组织进行生态环境影响评价，并向审批该专项规划的机关提出生态环境影响报告书。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 87 "2"
          "前款所列专项规划中的指导性规划，依照本法第八十六条规定进行生态环境影响评价。",
          .relatedProvision, "指导性规划依第87条第2款转致第86条，应编写篇章或者说明。"⟩]
     conclusion := "非指导性专项规划在编制过程中未组织进行生态环境影响评价，或者未向审批该专项规划的机关提出生态环境影响报告书的，构成第87条第1款义务违反；指导性专项规划未组织评价或者未依第86条编写篇章或者说明的，构成转致后的义务违反。"
     scopeNote := "只判断第87条第1款报告书义务及第2款转致第86条的篇章或者说明义务；指导性专项规划的随草案报送等第86条第2款其他要求另由第86条模型判断。不判断报告书内容质量、审查或审批结果。"
     externalFacts := ["具体专项规划所属领域及是否属于指导性规划；是否处于编制过程中；是否已组织进行生态环境影响评价；是否已向审批机关提出生态环境影响报告书；是否已编写篇章或者说明。"] },
   fun _ kind inPreparation assessed submittedReportBook wroteChapterOrExplanation =>
     match kind with
     | .reportBookSpecialPlan =>
         inPreparation.and (assessed.not.or submittedReportBook.not)
     | .guidingSpecialPlan =>
         inPreparation.and (assessed.not.or wroteChapterOrExplanation.not)⟩

theorem special_plan_eia_breach_iff
    (field : SpecialPlanField) (kind : SpecialPlanKind)
    (inPreparation assessed submittedReportBook wroteChapterOrExplanation : FactStatus) :
    specialPlanEiaBreach.expected field kind inPreparation assessed
        submittedReportBook wroteChapterOrExplanation = .established ↔
      inPreparation = .established ∧
        (match kind with
         | .reportBookSpecialPlan =>
             assessed = .negated ∨ submittedReportBook = .negated
         | .guidingSpecialPlan =>
             assessed = .negated ∨ wroteChapterOrExplanation = .negated) := by
  cases kind <;> simp only [specialPlanEiaBreach, FactStatus.and_eq_established_iff,
    or_established_iff, not_established_iff]

/-! ## 第88条：规划具体范围确定与省级裁量授权 -/

/-- 第88条第1款：第86、87条规划的具体范围由国务院生态环境主管部门会同有关部门
规定，报国务院批准。成立表示法定权限配置条件具备，不表示相关机关负有作为义务。 -/
@[legal_model] def scopeDesignationValidity :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 88 "1"
        "依照本法第八十六条、第八十七条规定进行生态环境影响评价的规划的具体范围，由国务院生态环境主管部门会同有关部门规定，报国务院批准。"
     methods := [.literal]
     conclusion := "第86、87条规划具体范围的规定权限属于国务院生态环境主管部门会同有关部门，并须报国务院批准；三项条件均具备方符合本款权限配置。"
     scopeNote := "只判断第88条第1款规划具体范围确定权限配置的三项法定条件；不判断具体范围内容是否合理，也不将权限配置表述转为对私人主体的义务。"
     externalFacts := ["是否由国务院生态环境主管部门规定；是否会同有关部门规定；是否报国务院批准。"] },
   fun ecologyDepartment jointRelevantDepartments stateCouncilApproved =>
     ecologyDepartment.and (jointRelevantDepartments.and stateCouncilApproved)⟩

theorem scope_designation_validity_iff
    (ecologyDepartment jointRelevantDepartments stateCouncilApproved : FactStatus) :
    scopeDesignationValidity.expected ecologyDepartment jointRelevantDepartments
        stateCouncilApproved = .established ↔
      ecologyDepartment = .established ∧
        jointRelevantDepartments = .established ∧
        stateCouncilApproved = .established := by
  simp only [scopeDesignationValidity, FactStatus.and_eq_established_iff]

/-- 第88条第2款前句：省级政府可以根据本地实际情况，要求对本辖区县级人民政府
编制的规划进行生态环境影响评价。成立表示该裁量授权的适用条件具备，不表示省级
政府负有必须要求的义务。 -/
@[legal_model] def provincialExtensionPermission :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 88 "2"
        "省、自治区、直辖市人民政府可以根据本地实际情况，要求对本辖区的县级人民政府编制的规划进行生态环境影响评价。具体办法由省、自治区、直辖市参照本节规定制定。"
     methods := [.literal]
     conclusion := "省、自治区、直辖市人民政府根据本地实际情况，要求对本辖区县级人民政府编制的规划进行生态环境影响评价，属于裁量授权；主体为省级政府、基于本地实际情况且提出该项要求时，授权适用条件具备。"
     scopeNote := "只判断第88条第2款前句裁量授权的适用条件；‘可以’不创设必须提出要求的义务，也不改变县级规划依第86、87条是否本来属于评价范围的判断。"
     externalFacts := ["行为主体是否为省、自治区、直辖市人民政府；是否根据本地实际情况；是否提出对本辖区县级人民政府编制规划进行生态环境影响评价的要求。"] },
   fun provincialGovernment basedOnLocalConditions requiresCountyEia =>
     provincialGovernment.and (basedOnLocalConditions.and requiresCountyEia)⟩

theorem provincial_extension_permission_iff
    (provincialGovernment basedOnLocalConditions requiresCountyEia : FactStatus) :
    provincialExtensionPermission.expected provincialGovernment
        basedOnLocalConditions requiresCountyEia = .established ↔
      provincialGovernment = .established ∧
        basedOnLocalConditions = .established ∧
        requiresCountyEia = .established := by
  simp only [provincialExtensionPermission, FactStatus.and_eq_established_iff]

/-- 第88条第2款后句：具体办法由省、自治区、直辖市参照本节规定制定。成立表示
省级政府制定具体办法的法定权限配置条件具备，不将“具体办法由……制定”转写为
可对私人强制执行的义务或推定省级政府已制定办法。 -/
@[legal_model] def provincialMeasureAuthority :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 88 "2"
        "省、自治区、直辖市人民政府可以根据本地实际情况，要求对本辖区的县级人民政府编制的规划进行生态环境影响评价。具体办法由省、自治区、直辖市参照本节规定制定。"
     methods := [.literal]
     conclusion := "省级人民政府制定本辖区县级规划评价具体办法的权限，须由省、自治区、直辖市人民政府行使并参照本节规定制定。"
     scopeNote := "只判断第88条第2款后句的权限配置条件；不判断具体办法是否已经制定、内容是否合法，也不创设私人义务。"
     externalFacts := ["制定主体是否为省、自治区、直辖市人民政府；是否参照本节规定制定。"] },
   fun provincialGovernment referencedThisSection =>
     provincialGovernment.and referencedThisSection⟩

theorem provincial_measure_authority_iff
    (provincialGovernment referencedThisSection : FactStatus) :
    provincialMeasureAuthority.expected provincialGovernment
        referencedThisSection = .established ↔
      provincialGovernment = .established ∧ referencedThisSection = .established := by
  simp only [provincialMeasureAuthority, FactStatus.and_eq_established_iff]

/-! ## 第89条：专项规划环境影响报告书的法定内容 -/

@[legal_model, legal_non_action] inductive PlanReportContent where
  | impactAnalysisPredictionAssessment
  | preventionAndMitigationMeasures
  | eiaConclusion
  deriving DecidableEq

@[legal_model] def planReportContents : LegalModel (List PlanReportContent) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 89 "1"
        "专项规划的生态环境影响报告书应当包括下列内容："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 89 "1.1"
          "（一）实施该规划对生态环境可能造成影响的分析、预测和评估；",
          .relatedProvision, "报告书第一项法定内容。"⟩,
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 89 "1.2"
          "（二）预防或者减轻不良生态环境影响的对策和措施；",
          .relatedProvision, "报告书第二项法定内容。"⟩,
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 89 "1.3"
          "（三）生态环境影响评价的结论。",
          .relatedProvision, "报告书第三项法定内容。"⟩]
     conclusion := "第89条专项规划生态环境影响报告书应当包括实施规划可能造成影响的分析预测评估、预防或者减轻不良影响的对策和措施、生态环境影响评价结论三项内容。"
     scopeNote := "只列第89条明列的三项报告书内容；不判断各项内容的实质深度、技术质量或报告书审批审查结论。"
     externalFacts := ["报告书是否实际包含各项法定内容。"] },
   [.impactAnalysisPredictionAssessment, .preventionAndMitigationMeasures,
    .eiaConclusion]⟩

@[legal_model] def planReportContentTerms :
    LegalModel.EnumerationMapping planReportContents :=
  { entries := [
      ("实施该规划对生态环境可能造成影响的分析、预测和评估",
        [.impactAnalysisPredictionAssessment]),
      ("预防或者减轻不良生态环境影响的对策和措施",
        [.preventionAndMitigationMeasures]),
      ("生态环境影响评价的结论", [.eiaConclusion])] }

/-- 第89条报告书内容完整性：三项法定内容须同时具备。 -/
@[legal_model] def planReportContentCoverage :
    LegalModel ((PlanReportContent → FactStatus) → FactStatus) :=
  ⟨{ planReportContents.reading with
     conclusion := "专项规划生态环境影响报告书须同时包括第89条所列三项内容；任一项未包含即不满足本条内容要求，任一项未核定则整体未定。"
     scopeNote := "只判断第89条报告书三项内容是否齐备；不判断各项内容质量或审批审查结论。"
     externalFacts := ["报告书是否实际包含各项法定内容。"] },
   fun included => FactStatus.all (planReportContents.expected.map included)⟩

theorem plan_report_content_complete_iff (included : PlanReportContent → FactStatus) :
    planReportContentCoverage.expected included = .established ↔
      ∀ item, included item = .established := by
  simp only [planReportContentCoverage, planReportContents,
    FactStatus.all_eq_established_iff, List.mem_map]
  constructor
  · intro h item
    apply h
    exact ⟨item, by cases item <;> simp, rfl⟩
  · rintro h _ ⟨item, _, rfl⟩
    exact h item

/-! ## 第90条：专项规划公众参与与意见采纳说明 -/

@[legal_model] structure PlanPublicConsultationFacts where
  adverseImpactPossible : FactStatus
  directlyConcernsPublicRights : FactStatus
  nonDisclosure : FactStatus
  beforeSubmission : FactStatus
  heldProcess : FactStatus
  solicitedOpinions : FactStatus
  consideredOpinions : FactStatus
  submittedReportForReview : FactStatus
  attachedExplanation : FactStatus
  deriving DecidableEq

/-- 第90条第1款公众参与义务：可能造成不良生态环境影响并直接涉及公众生态环境权益
的专项规划，除国家规定不予公开情形外，应在规划草案报送审批前举行论证会、听证会
或者采取其他形式，征求有关单位、专家和公众对生态环境影响报告书草案的意见。
成立表示义务违反。 -/
@[legal_model] def planPublicConsultationBreach :
    LegalModel (PlanPublicConsultationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 90 "1"
        "专项规划的编制机关对可能造成不良生态环境影响并直接涉及公众生态环境权益的规划，应当在该规划草案报送审批前，举行论证会、听证会，或者采取其他形式，征求有关单位、专家和公众对生态环境影响报告书草案的意见。但是，国家规定不予公开的情形除外。"
     methods := [.literal]
     conclusion := "对可能造成不良生态环境影响并直接涉及公众生态环境权益的专项规划，除国家规定不予公开情形外，编制机关未在规划草案报送审批前举行论证会、听证会或者采取其他形式，或者未征求有关单位、专家和公众对生态环境影响报告书草案意见的，构成第90条第1款义务违反。"
     scopeNote := "只判断第90条第1款报批前公众参与程序义务；不判断‘可能造成不良生态环境影响’‘直接涉及公众生态环境权益’的实体认定，也不判断不予公开情形是否成立。例外仅限‘国家规定不予公开的情形’，由外部核定。"
     externalFacts := ["规划是否可能造成不良生态环境影响；是否直接涉及公众生态环境权益；是否存在国家规定不予公开的情形；是否在规划草案报送审批前举行论证会、听证会或者采取其他形式；是否征求有关单位、专家和公众对生态环境影响报告书草案的意见。"] },
   fun f =>
     let trigger := f.adverseImpactPossible.and f.directlyConcernsPublicRights
     let compliance := f.beforeSubmission.and
       (f.heldProcess.and f.solicitedOpinions)
     trigger.and (f.nonDisclosure.not.and compliance.not)⟩

theorem plan_public_consultation_breach_iff
    (f : PlanPublicConsultationFacts) :
    planPublicConsultationBreach.expected f = .established ↔
      f.adverseImpactPossible = .established ∧
      f.directlyConcernsPublicRights = .established ∧
      f.nonDisclosure = .negated ∧
      (f.beforeSubmission = .negated ∨ f.heldProcess = .negated ∨
        f.solicitedOpinions = .negated) := by
  simp only [planPublicConsultationBreach]
  rw [FactStatus.and_eq_established_iff]
  constructor
  · rintro ⟨htrigger, hexception⟩
    rw [FactStatus.and_eq_established_iff] at htrigger
    rw [FactStatus.and_eq_established_iff, not_established_iff, not_established_iff]
      at hexception
    obtain ⟨hnonDisclosure, hcompliance⟩ := hexception
    obtain ⟨hadverse, hdirect⟩ := htrigger
    rw [conjunction3_negated_iff] at hcompliance
    exact ⟨hadverse, hdirect, hnonDisclosure, hcompliance⟩
  · rintro ⟨hadverse, hdirect, hnonDisclosure, hcompliance⟩
    constructor
    · exact (FactStatus.and_eq_established_iff _ _).mpr ⟨hadverse, hdirect⟩
    · refine (FactStatus.and_eq_established_iff _ _).mpr ⟨?_, ?_⟩
      · exact (not_established_iff _).mpr hnonDisclosure
      · exact (not_established_iff _).mpr
          ((conjunction3_negated_iff _ _ _).mpr hcompliance)

/-- 第90条第2款意见处理与附具说明义务。Bool 为读法选择而非案件事实：
- `false`：第2款按本款文字独立适用，不以第1款句末“国家规定不予公开的情形”
  例外为条件；
- `true`：第1款句末不予公开例外及于第2款，存在不予公开情形时第2款义务不适用。
两种读法并列保留，不指定优先解释。附具说明义务以报送审查报告书为适用情形；
未报送报告书时依第91条判断。 -/
@[legal_model] def planOpinionHandlingBreach :
    LegalModel (Bool → PlanPublicConsultationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 90 "2"
        "编制机关应当认真考虑有关单位、专家和公众对生态环境影响报告书草案的意见，并在报送审查的生态环境影响报告书中附具对意见采纳或者不采纳的说明。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 90 "1"
          "专项规划的编制机关对可能造成不良生态环境影响并直接涉及公众生态环境权益的规划，应当在该规划草案报送审批前，举行论证会、听证会，或者采取其他形式，征求有关单位、专家和公众对生态环境影响报告书草案的意见。但是，国家规定不予公开的情形除外。",
          .relatedProvision, "第1款句末规定‘国家规定不予公开的情形’例外；其是否及于第2款附具说明义务存在两种读法。"⟩]
     conclusion := "第2款要求编制机关认真考虑有关单位、专家和公众对报告书草案的意见，并在报送审查的报告书中附具对意见采纳或者不采纳的说明。读法 false 按本款文字独立适用；读法 true 将第1款句末不予公开例外及于本款。"
     scopeNote := "Bool 只表示解释读法，不是事实输入；两读法并列保留，不指定优先解释。附具说明义务按报送审查的报告书是否附具说明判断；未报送报告书本身不依本模型判断。"
     assumptions := [
       "读法 false：第2款不以第1款不予公开例外为条件。",
       "读法 true：存在国家规定不予公开的情形时，第2款意见处理与附具说明义务不适用。"]
     externalFacts := ["规划是否可能造成不良生态环境影响；是否直接涉及公众生态环境权益；是否存在国家规定不予公开的情形；是否认真考虑有关单位、专家和公众的意见；是否报送审查生态环境影响报告书；报告书是否附具对意见采纳或者不采纳的说明。"] },
   fun exceptionCovers f =>
     let trigger := f.adverseImpactPossible.and f.directlyConcernsPublicRights
     let applicable :=
       if exceptionCovers then trigger.and f.nonDisclosure.not else trigger
     let compliance := f.consideredOpinions.and
       (f.submittedReportForReview.not.or f.attachedExplanation)
     applicable.and compliance.not⟩

theorem plan_opinion_handling_breach_iff (exceptionCovers : Bool)
    (f : PlanPublicConsultationFacts) :
    planOpinionHandlingBreach.expected exceptionCovers f = .established ↔
      f.adverseImpactPossible = .established ∧
      f.directlyConcernsPublicRights = .established ∧
      (if exceptionCovers then f.nonDisclosure = .negated else True) ∧
      (f.consideredOpinions = .negated ∨
        (f.submittedReportForReview = .established ∧
          f.attachedExplanation = .negated)) := by
  rcases f with ⟨adverse, direct, nonDisclosure, before, held, solicited,
    considered, submitted, attached⟩
  cases exceptionCovers
  · simp only [planOpinionHandlingBreach, Bool.false_eq_true, ite_false]
    rw [FactStatus.and_eq_established_iff]
    constructor
    · rintro ⟨htrigger, hcomp⟩
      rw [FactStatus.and_eq_established_iff] at htrigger
      rw [not_established_iff, and_negated_iff, FactStatus.or_eq_negated_iff,
        not_negated_iff] at hcomp
      exact ⟨htrigger.1, htrigger.2, trivial, hcomp⟩
    · rintro ⟨hadverse, hdirect, _, hrest⟩
      constructor
      · exact (FactStatus.and_eq_established_iff _ _).mpr ⟨hadverse, hdirect⟩
      · apply (not_established_iff _).mpr
        rcases hrest with hconsidered | ⟨hsubmittedEst, hattached⟩
        · exact (and_negated_iff _ _).mpr (Or.inl hconsidered)
        · apply (and_negated_iff _ _).mpr
          right
          exact (FactStatus.or_eq_negated_iff _ _).mpr
            ⟨(not_negated_iff _).mpr hsubmittedEst, hattached⟩
  · simp only [planOpinionHandlingBreach, ite_true]
    rw [FactStatus.and_eq_established_iff]
    constructor
    · rintro ⟨happlicable, hcomp⟩
      rw [FactStatus.and_eq_established_iff] at happlicable
      obtain ⟨htrigger, hnonDisclosure⟩ := happlicable
      rw [FactStatus.and_eq_established_iff] at htrigger
      rw [not_established_iff] at hnonDisclosure
      rw [not_established_iff, and_negated_iff, FactStatus.or_eq_negated_iff,
        not_negated_iff] at hcomp
      exact ⟨htrigger.1, htrigger.2, hnonDisclosure, hcomp⟩
    · rintro ⟨hadverse, hdirect, hnonDisclosure, hrest⟩
      constructor
      · apply (FactStatus.and_eq_established_iff _ _).mpr
        constructor
        · exact (FactStatus.and_eq_established_iff _ _).mpr ⟨hadverse, hdirect⟩
        · exact (not_established_iff _).mpr hnonDisclosure
      · apply (not_established_iff _).mpr
        rcases hrest with hconsidered | ⟨hsubmittedEst, hattached⟩
        · exact (and_negated_iff _ _).mpr (Or.inl hconsidered)
        · apply (and_negated_iff _ _).mpr
          right
          exact (FactStatus.or_eq_negated_iff _ _).mpr
            ⟨(not_negated_iff _).mpr hsubmittedEst, hattached⟩

/-- 读法 false 与 true 在不予公开例外不成立时对同一事实一致。 -/
theorem plan_opinion_readings_agree_without_exception
    (f : PlanPublicConsultationFacts) :
    planOpinionHandlingBreach.expected true
        { f with nonDisclosure := .negated } =
      planOpinionHandlingBreach.expected false
        { f with nonDisclosure := .negated } := by
  rcases f with ⟨adverse, direct, nonDisclosure, before, held, solicited,
    considered, submitted, attached⟩
  have hneg : (FactStatus.negated).not = .established := rfl
  simp [planOpinionHandlingBreach, hneg, FactStatus.and_established]

/-- 存在不予公开情形且触发条件、意见未认真考虑等要件成立时，两种读法对是否构成
第90条第2款义务违反给出相反结果。 -/
theorem plan_opinion_exception_readings_diverge :
    planOpinionHandlingBreach.expected true
        { adverseImpactPossible := .established,
          directlyConcernsPublicRights := .established,
          nonDisclosure := .established,
          beforeSubmission := .established,
          heldProcess := .established,
          solicitedOpinions := .established,
          consideredOpinions := .negated,
          submittedReportForReview := .established,
          attachedExplanation := .negated } = .negated ∧
    planOpinionHandlingBreach.expected false
        { adverseImpactPossible := .established,
          directlyConcernsPublicRights := .established,
          nonDisclosure := .established,
          beforeSubmission := .established,
          heldProcess := .established,
          solicitedOpinions := .established,
          consideredOpinions := .negated,
          submittedReportForReview := .established,
          attachedExplanation := .negated } = .established := by
  decide

/-- 第90条第2款与第1款不予公开例外关系的两个候选解释，均未经有权解释确认。 -/
@[legal_model] def planOpinionExceptionCandidates :
    LegalModel (Bool → Interpretation.Candidate PlanPublicConsultationFacts) :=
  ⟨{ planOpinionHandlingBreach.reading with
     conclusion := "将第90条第1款句末‘国家规定不予公开的情形’例外是否及于第2款意见处理与附具说明义务列为两个并列候选读法。"
     scopeNote := "只比较该例外对第2款义务的适用范围；不判断审批或说明内容充分性。"
     assumptions := ["候选状态均为 unverified，尚未获有权解释确认，不进入现行规则集。"] },
   fun exceptionCovers => {
     id := if exceptionCovers then "planning.eia.opinion-exception-applies"
       else "planning.eia.opinion-paragraph-only"
     provisionId := "cn_07_001:2026-08-15:90.2"
     methods := if exceptionCovers then [.literal, .systematic] else [.literal]
     basis := { kind := .statutoryText,
                sourceTitle := "中华人民共和国生态环境法典第九十条",
                scopeNote := if exceptionCovers then
                  "第1款句末‘但是，国家规定不予公开的情形除外’及于第2款意见处理与附具说明义务。" else
                  "第2款未规定例外，按本款文字独立适用。" }
     status := .unverified
     applies := fun _ => True
     holds := fun f =>
       planOpinionHandlingBreach.expected exceptionCovers f = .established
   }⟩

theorem plan_opinion_candidates_pending :
    (planOpinionExceptionCandidates.expected false).isCurrent = false ∧
    (planOpinionExceptionCandidates.expected true).isCurrent = false := by
  simp [planOpinionExceptionCandidates, Interpretation.Candidate.isCurrent,
    Interpretation.CandidateStatus.inCurrentRuleSet]

/-! ## 第91条：报告书附送义务与未附送审批禁令 -/

/-- 第91条前分句：专项规划编制机关在报批规划草案时，应当将生态环境影响报告书一并
附送审批机关审查。成立表示未一并附送的义务违反。 -/
@[legal_model] def reportBookSubmissionBreach :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 91 "1"
        "专项规划的编制机关在报批规划草案时，应当将生态环境影响报告书一并附送审批机关审查；未附送生态环境影响报告书的，审批机关不予审批。"
     methods := [.literal]
     conclusion := "专项规划编制机关在报批规划草案时，未将生态环境影响报告书一并附送审批机关审查的，构成第91条前分句义务违反。"
     scopeNote := "只判断报批规划草案时一并附送报告书的义务；不判断报告书内容质量、审查程序或审批结果，也不判断规划草案本身是否应当报批。"
     externalFacts := ["是否在报批规划草案；是否将生态环境影响报告书一并附送审批机关审查。"] },
   fun reportingPlan attachedReportBook =>
     reportingPlan.and attachedReportBook.not⟩

theorem report_book_submission_breach_iff
    (reportingPlan attachedReportBook : FactStatus) :
    reportBookSubmissionBreach.expected reportingPlan attachedReportBook = .established ↔
      reportingPlan = .established ∧ attachedReportBook = .negated := by
  simp only [reportBookSubmissionBreach, FactStatus.and_eq_established_iff,
    not_established_iff]

/-- 第91条后分句审批禁令：未附送生态环境影响报告书的，审批机关不予审批。
成立表示该审批禁令的条件被触发，即审批机关不得审批。 -/
@[legal_model] def missingReportBookApprovalProhibition :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 91 "1"
        "专项规划的编制机关在报批规划草案时，应当将生态环境影响报告书一并附送审批机关审查；未附送生态环境影响报告书的，审批机关不予审批。"
     methods := [.literal]
     conclusion := "未附送生态环境影响报告书，且审批机关正在审批该专项规划草案的，触发第91条后分句不予审批禁令。"
     scopeNote := "只判断第91条后分句审批机关不予审批的禁令条件；不判断编制机关是否已构成前分句义务违反，也不判断审批机关内部程序。"
     externalFacts := ["生态环境影响报告书是否附送审批机关审查；审批机关是否正在审批该专项规划草案。"] },
   fun attachedReportBook underApproval =>
     attachedReportBook.not.and underApproval⟩

theorem missing_report_book_approval_prohibition_iff
    (attachedReportBook underApproval : FactStatus) :
    missingReportBookApprovalProhibition.expected attachedReportBook
        underApproval = .established ↔
      attachedReportBook = .negated ∧ underApproval = .established := by
  simp only [missingReportBookApprovalProhibition, FactStatus.and_eq_established_iff,
    not_established_iff]

/-- 已附送报告书时，第91条后分句不予审批禁令不成立。 -/
theorem attached_report_excludes_approval_prohibition (underApproval : FactStatus) :
    missingReportBookApprovalProhibition.expected .established underApproval = .negated := by
  cases underApproval <;> rfl

/-! ## 第92条：审查小组、专家随机抽取与审查办法制定 -/

@[legal_model] structure ReviewGroupFacts where
  governmentInScope : FactStatus
  beforeApprovalOrDecision : FactStatus
  ecologyDepartmentConvened : FactStatus
  representativesAndExperts : FactStatus
  reviewedReportBook : FactStatus
  writtenOpinionIssued : FactStatus
  deriving DecidableEq

/-- 第92条第1款：设区的市级以上人民政府审批专项规划草案、作出决策前，应当先由其
生态环境主管部门召集有关部门代表和专家组成审查小组，对生态环境影响报告书进行
审查，并提出书面审查意见。成立表示负有该组织程序义务的机关违反义务。 -/
@[legal_model] def planReviewGroupOrganizationBreach :
    LegalModel (ReviewGroupFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 92 "1"
        "设区的市级以上人民政府在审批专项规划草案、作出决策前，应当先由其生态环境主管部门召集有关部门代表和专家组成审查小组，对生态环境影响报告书进行审查，并提出书面审查意见。"
     methods := [.literal]
     conclusion := "设区的市级以上人民政府在审批专项规划草案、作出决策前，未由其生态环境主管部门召集有关部门代表和专家组成审查小组、未对生态环境影响报告书进行审查或者未提出书面审查意见的，任一成立即构成第92条第1款组织程序义务违反。"
     scopeNote := "只判断第92条第1款公权力组织审查程序义务的违反；审批主体是否属于设区的市级以上人民政府及其是否处于审批或决策前由外部核定。不创设私人义务，也不判断审批决定实体效力。"
     externalFacts := ["审批主体是否属于设区的市级以上人民政府；是否在审批专项规划草案或者作出决策前；是否由其生态环境主管部门召集；是否由有关部门代表和专家组成审查小组；是否对生态环境影响报告书进行审查；是否提出书面审查意见。"] },
   fun f =>
     f.governmentInScope.and
       (f.beforeApprovalOrDecision.and
         ((f.ecologyDepartmentConvened.and
           (f.representativesAndExperts.and
             (f.reviewedReportBook.and f.writtenOpinionIssued))).not))⟩

theorem plan_review_group_organization_breach_iff (f : ReviewGroupFacts) :
    planReviewGroupOrganizationBreach.expected f = .established ↔
      f.governmentInScope = .established ∧
      f.beforeApprovalOrDecision = .established ∧
      (f.ecologyDepartmentConvened = .negated ∨
        f.representativesAndExperts = .negated ∨
        f.reviewedReportBook = .negated ∨
        f.writtenOpinionIssued = .negated) := by
  simp only [planReviewGroupOrganizationBreach]
  rw [FactStatus.and_eq_established_iff]
  constructor
  · rintro ⟨hscope, hrest⟩
    rw [FactStatus.and_eq_established_iff, not_established_iff] at hrest
    obtain ⟨hbefore, hcompliance⟩ := hrest
    rw [conjunction4_negated_iff] at hcompliance
    exact ⟨hscope, hbefore, hcompliance⟩
  · rintro ⟨hscope, hbefore, hcompliance⟩
    constructor
    · exact hscope
    · apply (FactStatus.and_eq_established_iff _ _).mpr
      constructor
      · exact hbefore
      · exact (not_established_iff _).mpr
          ((conjunction4_negated_iff _ _ _ _).mpr hcompliance)

@[legal_model] structure ReviewExpertFacts where
  servesOnReviewGroup : FactStatus
  fromStatutoryExpertPool : FactStatus
  relevantSpecialtyList : FactStatus
  randomlySelected : FactStatus
  deriving DecidableEq

/-- 第92条第2款：参加审查小组的专家，应当从按照国务院生态环境主管部门规定设立的
专家库内相关专业的专家名单中，以随机抽取的方式确定。成立表示违反该专家确定
条件。 -/
@[legal_model] def reviewExpertSelectionBreach :
    LegalModel (ReviewExpertFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 92 "2"
        "参加前款规定的审查小组的专家，应当从按照国务院生态环境主管部门规定设立的专家库内相关专业的专家名单中，以随机抽取的方式确定。"
     methods := [.literal]
     conclusion := "参加审查小组的专家未从按照国务院生态环境主管部门规定设立的专家库内相关专业的专家名单中确定，或者未以随机抽取方式确定的，构成第92条第2款义务违反。"
     scopeNote := "只判断第92条第2款专家来源与随机抽取条件；专家库实际设立情况、相关专业范围及随机抽取程序是否合规由外部核定。"
     externalFacts := ["专家是否参加前款规定的审查小组；是否属于按照国务院生态环境主管部门规定设立的专家库内相关专业的专家名单；是否以随机抽取方式确定。"] },
   fun f =>
     f.servesOnReviewGroup.and
       ((f.fromStatutoryExpertPool.not).or
         ((f.relevantSpecialtyList.not).or f.randomlySelected.not))⟩

theorem review_expert_selection_breach_iff (f : ReviewExpertFacts) :
    reviewExpertSelectionBreach.expected f = .established ↔
      f.servesOnReviewGroup = .established ∧
      (f.fromStatutoryExpertPool = .negated ∨
        f.relevantSpecialtyList = .negated ∨
        f.randomlySelected = .negated) := by
  simp only [reviewExpertSelectionBreach, FactStatus.and_eq_established_iff,
    or_established_iff, not_established_iff]

/-- 第92条第3款：由省级以上人民政府有关部门负责审批的专项规划，其生态环境影响
报告书的审查办法，由国务院生态环境主管部门会同有关部门制定。成立表示该权限
配置条件具备，不表示办法已实际制定或构成对私人主体的义务。 -/
@[legal_model] def provincialReviewMethodAuthority :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 92 "3"
        "由省级以上人民政府有关部门负责审批的专项规划，其生态环境影响报告书的审查办法，由国务院生态环境主管部门会同有关部门制定。"
     methods := [.literal]
     conclusion := "省级以上人民政府有关部门负责审批的专项规划，其报告书审查办法的制定权限属于国务院生态环境主管部门会同有关部门；两项条件均具备方符合本款权限配置。"
     scopeNote := "只判断第92条第3款审查办法制定权限配置；不判断具体办法是否已经制定、内容是否合法，也不判断某个专项规划是否由省级以上人民政府有关部门负责审批。"
     externalFacts := ["是否由国务院生态环境主管部门制定；是否会同有关部门制定；具体规划是否由省级以上人民政府有关部门负责审批。"] },
   fun ecologyDepartment jointRelevantDepartments =>
     ecologyDepartment.and jointRelevantDepartments⟩

theorem provincial_review_method_authority_iff
    (ecologyDepartment jointRelevantDepartments : FactStatus) :
    provincialReviewMethodAuthority.expected ecologyDepartment
        jointRelevantDepartments = .established ↔
      ecologyDepartment = .established ∧
        jointRelevantDepartments = .established := by
  simp only [provincialReviewMethodAuthority, FactStatus.and_eq_established_iff]

/-! ## 第93条：修改完善、决策依据与未采纳说明存档 -/

@[legal_model] structure PlanRevisionFacts where
  modificationOpinionIssued : FactStatus
  revisedDraft : FactStatus
  explainedAdoption : FactStatus
  nonAdoption : FactStatus
  statedNonAdoptionReasons : FactStatus
  deriving DecidableEq

/-- 第93条第1款：审查小组提出修改意见的，专项规划编制机关应当根据报告书结论和
审查意见对规划草案进行修改完善，并对采纳情况作出说明；不采纳的，应当说明理由。
成立表示义务违反。 -/
@[legal_model] def planRevisionBreach :
    LegalModel (PlanRevisionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 93 "1"
        "审查小组提出修改意见的，专项规划的编制机关应当根据生态环境影响报告书结论和审查意见对规划草案进行修改完善，并对生态环境影响报告书结论和审查意见的采纳情况作出说明；不采纳的，应当说明理由。"
     methods := [.literal]
     conclusion := "审查小组提出修改意见后，专项规划编制机关未根据报告书结论和审查意见修改完善规划草案、未对采纳情况作出说明，或者存在不采纳情形而未说明理由的，任一成立即构成第93条第1款义务违反。"
     scopeNote := "只判断第93条第1款修改完善、采纳说明与不采纳理由说明义务；不判断报告书结论和审查意见的实体正确性、修改幅度是否充分，也不判断‘不采纳’的具体认定。"
     externalFacts := ["审查小组是否提出修改意见；是否根据报告书结论和审查意见对规划草案进行修改完善；是否对采纳情况作出说明；是否存在不采纳报告书结论或者审查意见的情形；是否说明不采纳理由。"] },
   fun f =>
     f.modificationOpinionIssued.and
       ((f.revisedDraft.not).or
         ((f.explainedAdoption.not).or
           (f.nonAdoption.and f.statedNonAdoptionReasons.not)))⟩

theorem plan_revision_breach_iff (f : PlanRevisionFacts) :
    planRevisionBreach.expected f = .established ↔
      f.modificationOpinionIssued = .established ∧
      (f.revisedDraft = .negated ∨ f.explainedAdoption = .negated ∨
        (f.nonAdoption = .established ∧
          f.statedNonAdoptionReasons = .negated)) := by
  simp only [planRevisionBreach]
  rw [FactStatus.and_eq_established_iff]
  constructor
  · rintro ⟨hm, hrest⟩
    rw [or_established_iff, or_established_iff, not_established_iff,
      not_established_iff, FactStatus.and_eq_established_iff,
      not_established_iff] at hrest
    exact ⟨hm, hrest⟩
  · rintro ⟨hm, hrest⟩
    constructor
    · exact hm
    · apply (or_established_iff _ _).mpr
      rcases hrest with hrevised | hexplained | ⟨hnon, hreasons⟩
      · exact Or.inl ((not_established_iff _).mpr hrevised)
      · exact Or.inr ((or_established_iff _ _).mpr
          (Or.inl ((not_established_iff _).mpr hexplained)))
      · exact Or.inr ((or_established_iff _ _).mpr
          (Or.inr ((FactStatus.and_eq_established_iff _ _).mpr
            ⟨hnon, (not_established_iff _).mpr hreasons⟩)))

@[legal_model] structure DecisionBasisFacts where
  approvalAuthorityInScope : FactStatus
  approvingSpecialPlan : FactStatus
  treatedAsImportantBasis : FactStatus
  deriving DecidableEq

/-- 第93条第2款：设区的市级以上人民政府或者省级以上人民政府有关部门在审批专项
规划草案时，应当将报告书结论以及审查意见作为决策的重要依据。成立表示义务违反；
“重要依据”为评价性要件，由外部核定。 -/
@[legal_model] def planDecisionBasisBreach :
    LegalModel (DecisionBasisFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 93 "2"
        "设区的市级以上人民政府或者省级以上人民政府有关部门在审批专项规划草案时，应当将生态环境影响报告书结论以及审查意见作为决策的重要依据。"
     methods := [.literal]
     conclusion := "设区的市级以上人民政府或者省级以上人民政府有关部门在审批专项规划草案时，未将生态环境影响报告书结论以及审查意见作为决策的重要依据的，构成第93条第2款义务违反。"
     scopeNote := "只判断第93条第2款公权力审批决策依据义务；审批主体是否属于法定范围以及是否将报告书结论和审查意见作为‘重要依据’由外部核定，不自行设定权重或数值阈值。"
     externalFacts := ["审批主体是否属于设区的市级以上人民政府或者省级以上人民政府有关部门；是否在审批专项规划草案；是否将报告书结论以及审查意见作为决策的重要依据。"] },
   fun f =>
     f.approvalAuthorityInScope.and
       (f.approvingSpecialPlan.and f.treatedAsImportantBasis.not)⟩

theorem plan_decision_basis_breach_iff (f : DecisionBasisFacts) :
    planDecisionBasisBreach.expected f = .established ↔
      f.approvalAuthorityInScope = .established ∧
      f.approvingSpecialPlan = .established ∧
      f.treatedAsImportantBasis = .negated := by
  simp only [planDecisionBasisBreach, FactStatus.and_eq_established_iff,
    not_established_iff]

@[legal_model] structure NonAdoptionFacts where
  approvalAuthorityInScope : FactStatus
  nonAdoptionInApproval : FactStatus
  explanationMade : FactStatus
  archivedForInspection : FactStatus
  deriving DecidableEq

/-- 第93条第3款：在审批中未采纳生态环境影响报告书结论以及审查意见的，应当作出
说明，并存档备查。成立表示义务违反。 -/
@[legal_model] def planNonAdoptionExplanationArchivingBreach :
    LegalModel (NonAdoptionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 93 "3"
        "在审批中未采纳生态环境影响报告书结论以及审查意见的，应当作出说明，并存档备查。"
     methods := [.literal]
     conclusion := "在审批中未采纳生态环境影响报告书结论以及审查意见，未作出说明或者未存档备查的，任一成立即构成第93条第3款义务违反。"
     scopeNote := "只判断第93条第3款未采纳时的说明与存档备查义务；审批主体范围按第2款法定审批主体限定并由外部核定；不判断说明内容充分性或存档期限形式。"
     externalFacts := ["审批主体是否属于第93条第2款规定的审批主体；在审批中是否未采纳报告书结论以及审查意见；是否作出说明；是否存档备查。"] },
   fun f =>
     f.approvalAuthorityInScope.and
       (f.nonAdoptionInApproval.and
         ((f.explanationMade.not).or f.archivedForInspection.not))⟩

theorem plan_non_adoption_explanation_archiving_breach_iff (f : NonAdoptionFacts) :
    planNonAdoptionExplanationArchivingBreach.expected f = .established ↔
      f.approvalAuthorityInScope = .established ∧
      f.nonAdoptionInApproval = .established ∧
      (f.explanationMade = .negated ∨ f.archivedForInspection = .negated) := by
  simp only [planNonAdoptionExplanationArchivingBreach,
    FactStatus.and_eq_established_iff, or_established_iff, not_established_iff]

/-! ## 第94条：重大影响规划实施后的跟踪评价与改进措施 -/

@[legal_model] structure FollowUpFacts where
  planImplemented : FactStatus
  majorEcologicalImpact : FactStatus
  followUpOrganized : FactStatus
  resultsReported : FactStatus
  resultsNotified : FactStatus
  obviousAdverseImpactFound : FactStatus
  improvementMeasuresProposed : FactStatus
  deriving DecidableEq

/-- 第94条：对生态环境有重大影响的规划实施后，编制机关应当及时组织跟踪评价，
将评价结果报告审批机关，并通报生态环境等有关部门；发现有明显不良生态环境影响的，
应当及时提出改进措施。成立表示义务违反。 -/
@[legal_model] def followUpEvaluationBreach :
    LegalModel (FollowUpFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 94 "1"
        "对生态环境有重大影响的规划实施后，编制机关应当及时组织生态环境影响的跟踪评价，将评价结果报告审批机关，并通报生态环境等有关部门；发现有明显不良生态环境影响的，应当及时提出改进措施。"
     methods := [.literal]
     conclusion := "对生态环境有重大影响的规划实施后，编制机关未组织生态环境影响跟踪评价、未将评价结果报告审批机关、未通报生态环境等有关部门，或者发现明显不良生态环境影响而未提出改进措施的，任一成立即构成第94条义务违反。"
     scopeNote := "只判断第94条规划实施后跟踪评价、报告、通报和改进措施义务；‘重大影响’‘明显不良生态环境影响’‘及时’等评价性要件由外部核定。报告机关及通报对象范围按原文理解，不扩张为其他义务。"
     externalFacts := ["规划是否对生态环境有重大影响；规划是否已实施；是否及时组织生态环境影响的跟踪评价；是否将评价结果报告审批机关；是否通报生态环境等有关部门；是否发现明显不良生态环境影响；是否及时提出改进措施。"] },
   fun f =>
     let trigger := f.planImplemented.and f.majorEcologicalImpact
     let conditional :=
       (f.obviousAdverseImpactFound.not).or f.improvementMeasuresProposed
     let compliance := f.followUpOrganized.and
       (f.resultsReported.and (f.resultsNotified.and conditional))
     trigger.and compliance.not⟩

theorem follow_up_evaluation_breach_iff (f : FollowUpFacts) :
    followUpEvaluationBreach.expected f = .established ↔
      f.planImplemented = .established ∧
      f.majorEcologicalImpact = .established ∧
      (f.followUpOrganized = .negated ∨
        f.resultsReported = .negated ∨
        f.resultsNotified = .negated ∨
        (f.obviousAdverseImpactFound = .established ∧
          f.improvementMeasuresProposed = .negated)) := by
  simp only [followUpEvaluationBreach]
  rw [FactStatus.and_eq_established_iff]
  constructor
  · rintro ⟨htrigger, hcompliance⟩
    rw [FactStatus.and_eq_established_iff] at htrigger
    rw [not_established_iff, conjunction4_negated_iff,
      FactStatus.or_eq_negated_iff, not_negated_iff] at hcompliance
    exact ⟨htrigger.1, htrigger.2, hcompliance⟩
  · rintro ⟨himplemented, hmajor, hcompliance⟩
    constructor
    · exact (FactStatus.and_eq_established_iff _ _).mpr ⟨himplemented, hmajor⟩
    · apply (not_established_iff _).mpr
      apply (conjunction4_negated_iff _ _ _ _).mpr
      rcases hcompliance with h1 | h2 | h3 | ⟨hfound, himprove⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr
          ((FactStatus.or_eq_negated_iff _ _).mpr
            ⟨(not_negated_iff _).mpr hfound, himprove⟩)))

/-- 模型绑定回归：各模型主法源条号与候选读法的方法标记不得漂移。
本示例不是实体法命题，只校验编译后模型绑定元数据。 -/
example :
    planningAuthorities.provision.article = ArticleId.ordinary 86 ∧
    generalPlans.provision.article = ArticleId.ordinary 86 ∧
    generalPlanEiaBreach.provision.article = ArticleId.ordinary 86 ∧
    chapterContents.provision.article = ArticleId.ordinary 86 ∧
    chapterContentCoverage.provision.article = ArticleId.ordinary 86 ∧
    chapterSubmissionBreach.provision.article = ArticleId.ordinary 86 ∧
    approvalWithoutChapterProhibition.provision.article = ArticleId.ordinary 86 ∧
    specialPlanFields.provision.article = ArticleId.ordinary 87 ∧
    specialPlanKinds.provision.article = ArticleId.ordinary 87 ∧
    planEiaOutputs.provision.article = ArticleId.ordinary 87 ∧
    specialPlanRequiredOutput.provision.article = ArticleId.ordinary 87 ∧
    specialPlanEiaBreach.provision.article = ArticleId.ordinary 87 ∧
    scopeDesignationValidity.provision.article = ArticleId.ordinary 88 ∧
    provincialExtensionPermission.provision.article = ArticleId.ordinary 88 ∧
    provincialMeasureAuthority.provision.article = ArticleId.ordinary 88 ∧
    planReportContents.provision.article = ArticleId.ordinary 89 ∧
    planReportContentCoverage.provision.article = ArticleId.ordinary 89 ∧
    planPublicConsultationBreach.provision.article = ArticleId.ordinary 90 ∧
    planOpinionHandlingBreach.provision.article = ArticleId.ordinary 90 ∧
    planOpinionExceptionCandidates.provision.article = ArticleId.ordinary 90 ∧
    reportBookSubmissionBreach.provision.article = ArticleId.ordinary 91 ∧
    missingReportBookApprovalProhibition.provision.article = ArticleId.ordinary 91 ∧
    planReviewGroupOrganizationBreach.provision.article = ArticleId.ordinary 92 ∧
    reviewExpertSelectionBreach.provision.article = ArticleId.ordinary 92 ∧
    provincialReviewMethodAuthority.provision.article = ArticleId.ordinary 92 ∧
    planRevisionBreach.provision.article = ArticleId.ordinary 93 ∧
    planDecisionBasisBreach.provision.article = ArticleId.ordinary 93 ∧
    planNonAdoptionExplanationArchivingBreach.provision.article = ArticleId.ordinary 93 ∧
    followUpEvaluationBreach.provision.article = ArticleId.ordinary 94 ∧
    (planOpinionExceptionCandidates.expected true).methods = [.literal, .systematic] ∧
    (planOpinionExceptionCandidates.expected false).methods = [.literal] := by
  decide

end CnLaw.Semantics.Ecology.EcologicalCode.PlanningEIA
