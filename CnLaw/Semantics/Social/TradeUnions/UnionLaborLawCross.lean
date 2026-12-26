import CnLaw.Generated.Social.LaborLaw
import CnLaw.Generated.Social.TradeUnionLaw
import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes

/-!
# 《工会法》与《劳动法》的联动核验（限条文介入类型）

《劳动法》（1994-07-05 通过，2018-12-29 修正）全文 107 条，其中提及工会的共 8 条：
第七条、第二十七条、第三十条、第三十三条、第四十一条、第八十条、第八十一条、第八十八条。
本模块把这 8 条中与《工会法》（2021 修正）可直接对照的部分逐条核对，**只陈述
可由原文直接核实的事项，并把结论限定在条文介入类型、条件、权限与义务的层面**。

本模块**不**主张以下任一结论：

- 不主张工会法全法主体是劳动法主体的真子集。第一节只在两法共同适用的劳动者域内
  比较工会法第三条附加的"以工资收入为主要生活来源"条件。
- 不主张劳动法第三十条的"意见权"被工会法第二十二条覆盖。第二十二条第一款给的是
  对"处分"的意见权（单方解除是否属于"处分"是解释选择），第二款给的是用人单位
  事先通知义务、工会附条件的重新研究要求与用人单位的书面答复义务；这些是
  **不同的介入类型**。在"单方解除不属于处分"的解释下，劳动法第三十条的意见权
  在工会法第二十二条找不到同种意见权，只能找到事先通知等异种介入。
- 不主张裁员、延长工作时间等程序义务"只在劳动法一侧"。延长工作时间除了劳动法
  第四十一条的事前协商，还受工会法第三十九条第一款"开会讨论工作时间必须有工会
  代表参加"的参与要求约束；工会法第二十三条则是以侵权已发生为前提的事后交涉。

各判断分别登记为 `@[legal_model]` 并各自绑定其真实法源（劳动法、工会法不同条、款，
以及最高人民法院司法解释条文）；不再用单一法源加元组把多项判断挂在同一条款下。
-/

namespace CnLaw.Semantics.UnionLaborLawCross

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-! ## 一、共同适用域内的工资来源条件

本节的比较域限定为**两法共同适用的劳动者域**。工会法第三条与劳动法第七条的
主体表述与单位范围并不相同（如工会法第一款列举企业、事业单位、机关、社会组织，
劳动法第二条、第七条另有自己的射程），本模块不对两法全法主体范围作包含关系判断，
只就共同域内工会法第三条附加的工资来源条件作核对。 -/

/-- 两法共同适用域内的事实组合：是否属于共同适用的劳动者域，是否以工资收入为
    主要生活来源。`inCommonDomain` 是外部给定的共同适用前提，不由工会法要件推出。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure CommonWorker where
  /-- 是否处于两法共同适用的劳动者域（外部前提）。 -/
  inCommonDomain : Bool
  /-- 是否以工资收入为主要生活来源（工会法第三条的限定）。 -/
  mainIncomeIsWage : Bool
  deriving DecidableEq, Repr

/-- 劳动法第七条第一款在共同适用域内的主体资格：共同域内的劳动者。 -/
@[legal_model]
def laborArt7Eligible (s : CommonWorker) : Prop := s.inCommonDomain = true

/-- 工会法第三条第一款附加在共同劳动者域上的工资来源条件。 -/
@[legal_model]
def unionWageSourceCondition (s : CommonWorker) : Prop := s.mainIncomeIsWage = true

/-- 工会法第三条第一款在共同适用域内的资格：须属于共同劳动者域，且以工资收入为
    主要生活来源。 -/
@[legal_model]
def unionArt3Eligible (s : CommonWorker) : Prop :=
  s.inCommonDomain = true ∧ unionWageSourceCondition s

/-- 共同域内，工会法第三条的资格恰好多出工资来源条件：它等价于"劳动者前提成立且
    工资来源条件成立"。 -/
theorem wage_source_is_the_only_difference_on_common_domain (s : CommonWorker)
    (h : s.inCommonDomain = true) :
    unionArt3Eligible s ↔ laborArt7Eligible s ∧ unionWageSourceCondition s := by
  simp [unionArt3Eligible, laborArt7Eligible, h]

/-- 在共同适用域内，满足工会法第三条工资来源限定的，必是劳动法第七条意义上的适格劳动者。 -/
theorem union_eligible_implies_labor_on_common_domain (s : CommonWorker) :
    unionArt3Eligible s → laborArt7Eligible s :=
  fun hu => hu.1

/-- 反向不成立（限共同域）：存在处于共同劳动者域、劳动法资格成立，但不满足工会法
    第三条工资来源条件的人。 -/
theorem labor_eligibility_alone_insufficient_on_common_domain :
    ∃ s : CommonWorker, s.inCommonDomain = true ∧ laborArt7Eligible s ∧
      ¬ unionArt3Eligible s :=
  ⟨⟨true, false⟩, rfl, rfl, by simp [unionArt3Eligible, unionWageSourceCondition]⟩

/-- 共同域内，工会法第三条的资格恰以工资来源条件为限。 -/
theorem union_eligible_iff_wage_source_on_common_domain (s : CommonWorker)
    (h : s.inCommonDomain = true) :
    unionArt3Eligible s ↔ unionWageSourceCondition s := by
  simp [unionArt3Eligible, unionWageSourceCondition, h]

/-! ## 二、第二十二条两款：限为条文介入类型，不作同种意见权覆盖

劳动法第三十条与工会法第二十二条都涉及工会对用人单位处置职工的介入，但介入类型
不同，须分别建模：

| 介入类型 | 劳动法第三十条 | 工会法第二十二条第一款 | 工会法第二十二条第二款 |
|---|---|---|---|
| 认为不适当而提出意见 | 解除劳动合同时有 | 处分职工时有（解除是否属"处分"为解释选择） | 无 |
| 事先将理由通知工会 | 无 | 无 | 用人单位单方解除时应当 |
| 工会认为违法违约、要求重新研究处理 | 用人单位违反法律、法规或劳动合同时有"要求重新处理"权 | 无 | 工会认为违法违约时有重新研究要求 |
| 研究工会意见并书面通知处理结果 | 无 | 无 | 工会要求重新研究处理时用人单位应当 |

本模块只证明上表各项介入的归属、条件与反例；**不**证明工会法第二十二条覆盖了
劳动法第三十条的同种意见权。 -/

/-- 用人单位对职工采取的处置类型（仅区分是否单方解除劳动合同）。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Measure where
  /-- 不解除劳动合同的处分（如记过、警告）。 -/
  | reprimand
  /-- 单方解除劳动合同。 -/
  | unilateralTermination
  deriving DecidableEq, Repr

/-- 劳动法第三十条的工会意见权：工会认为用人单位解除劳动合同不适当的有权提出意见。 -/
@[legal_model]
def laborArt30AdviceRight : Measure → Bool
  | .reprimand => false
  | .unilateralTermination => true

/-- 工会法第二十二条第一款的工会意见权：处分职工时工会认为不适当的有权提出意见。
    单方解除是否属于该款"处分"原文未明确，作为解释参数而非硬编码结论。 -/
@[legal_model]
def unionArt22Para1AdviceRight (sanctionIncludesTermination : Bool) : Measure → Bool
  | .reprimand => true
  | .unilateralTermination => sanctionIncludesTermination

/-- 工会法第二十二条第二款前段：用人单位单方面解除劳动合同时，应当事先将理由通知工会。
    这是用人单位的**事先通知义务**，不以工会是否要求重新研究为条件。 -/
@[legal_model]
def employerArt22PriorNoticeDuty : Measure → Bool
  | .reprimand => false
  | .unilateralTermination => true

/-- 劳动法第三十条未规定用人单位事先将理由通知工会的义务。 -/
@[legal_model]
def employerArt30PriorNoticeDuty : Measure → Bool
  | _ => false

/-- 在"单方解除不属于处分"的解释下，劳动法第三十条的意见权为真，而工会法第二十二条
    第一款的同种意见权为假：同种意见权覆盖不成立。 -/
theorem termination_advice_gap_when_not_sanction :
    laborArt30AdviceRight .unilateralTermination = true ∧
      unionArt22Para1AdviceRight false .unilateralTermination = false := by
  simp [laborArt30AdviceRight, unionArt22Para1AdviceRight]

/-- 只有把单方解除解释为第二十二条第一款的"处分"时，两法对解除的意见权才同种重合。 -/
theorem termination_advice_overlap_under_sanction_reading :
    unionArt22Para1AdviceRight true .unilateralTermination = true ∧
      laborArt30AdviceRight .unilateralTermination = true := by
  simp [laborArt30AdviceRight, unionArt22Para1AdviceRight]

/-- 工会法在"不解除合同的处分"上有意见权，而劳动法第三十条没有——两种解释下都成立。 -/
theorem reprimand_advice_union_only (b : Bool) :
    laborArt30AdviceRight .reprimand = false ∧ unionArt22Para1AdviceRight b .reprimand = true := by
  cases b <;> simp [laborArt30AdviceRight, unionArt22Para1AdviceRight]

/-- 工会法第二十二条两款的介入类型：对任一处置，要么有第一款的意见权，要么有第二款
    的事先通知义务。此定理**只**刻画法条介入类型的分配，不表示劳动法第三十条的意见权
    被同种意见权覆盖；异种介入不能替代同种意见权。 -/
theorem union_art22_intervention_types (b : Bool) (m : Measure) :
    unionArt22Para1AdviceRight b m = true ∨ employerArt22PriorNoticeDuty m = true := by
  cases m <;> simp [unionArt22Para1AdviceRight, employerArt22PriorNoticeDuty]

/-- 上述析取不构成同种意见权覆盖的见证：解除不属于处分时，劳动法意见权为真、工会法
    意见权为假，工会法一侧只有第二款的事先通知义务（以及下文附条件的重新研究与书面
    答复义务）。 -/
theorem disjunction_is_not_same_kind_advice :
    laborArt30AdviceRight .unilateralTermination = true ∧
      unionArt22Para1AdviceRight false .unilateralTermination = false ∧
      employerArt22PriorNoticeDuty .unilateralTermination = true := by
  simp [laborArt30AdviceRight, unionArt22Para1AdviceRight, employerArt22PriorNoticeDuty]

/-- 工会法第二十二条第一款只保留意见权、且把解除排除在"处分"之外时，单方解除没有
    同种意见权依据。 -/
theorem advice_clause_alone_leaves_termination_open :
    unionArt22Para1AdviceRight false .unilateralTermination = false := rfl

/-- 只保留第二款的事先通知义务时，不解除合同的处分没有该款依据。 -/
theorem notice_clause_alone_leaves_reprimand_open :
    employerArt22PriorNoticeDuty .reprimand = false := rfl

/-- 事先通知义务只见于工会法第二十二条第二款；劳动法第三十条未设该义务。 -/
theorem prior_notice_is_union_only :
    employerArt22PriorNoticeDuty .unilateralTermination = true ∧
      employerArt30PriorNoticeDuty .unilateralTermination = false :=
  ⟨rfl, rfl⟩

/-- 第二十二条第二款中"研究工会意见并书面通知处理结果"所依据的事实组合。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure ReResearchFacts where
  /-- 用人单位是否单方面解除劳动合同。 -/
  unilateralTermination : Bool
  /-- 用人单位是否实际违反法律、法规或者劳动合同（劳动法第三十条的客观条件）。 -/
  employerViolatesLawOrContract : Bool
  /-- 工会是否认为用人单位违反法律、法规和有关合同（工会法第二十二条第二款的主观判断）。 -/
  unionAssertsViolation : Bool
  /-- 工会是否要求重新研究处理。 -/
  unionDemandsReResearch : Bool
  deriving DecidableEq, Repr

/-- 劳动法第三十条：用人单位违反法律、法规或者劳动合同的，工会有权要求重新处理。
    该条未设用人单位"研究并书面答复"的义务。 -/
@[legal_model]
def laborArt30ReHandleRight (f : ReResearchFacts) : Prop :=
  f.unilateralTermination = true ∧ f.employerViolatesLawOrContract = true

/-- 工会法第二十二条第二款中段：工会认为用人单位违反法律、法规和有关合同的，有要求
    重新研究处理的依据（以单方解除且工会作出违法判断为条件）。 -/
@[legal_model]
def unionArt22ReResearchBasis (f : ReResearchFacts) : Prop :=
  f.unilateralTermination = true ∧ f.unionAssertsViolation = true

/-- 工会法第二十二条第二款后段：工会认为违法违约**并且要求重新研究处理**时，用人单位
    才负有研究工会意见并书面通知处理结果的义务。 -/
@[legal_model]
def unionArt22WrittenReplyDuty (f : ReResearchFacts) : Prop :=
  f.unilateralTermination = true ∧ f.unionAssertsViolation = true ∧
    f.unionDemandsReResearch = true

/-- 劳动法第三十条未设"研究工会意见并书面通知处理结果"的义务。 -/
@[legal_model]
def employerArt30WrittenReplyDuty (_ : ReResearchFacts) : Prop := False

/-- 事先通知与书面答复是两项不同义务：单方解除且工会尚未认为违法、也未要求重新研究
    时，事先通知义务已经成立，书面答复义务尚未发生。 -/
theorem prior_notice_independent_of_re_research_demand :
    employerArt22PriorNoticeDuty .unilateralTermination = true ∧
      ¬ unionArt22WrittenReplyDuty
        { unilateralTermination := true, employerViolatesLawOrContract := false,
          unionAssertsViolation := false, unionDemandsReResearch := false } := by
  simp [employerArt22PriorNoticeDuty, unionArt22WrittenReplyDuty]

/-- 工会认为违法违约本身只产生"要求重新研究处理"的依据；未要求重新研究时，用人单位
    的书面答复义务尚未发生。 -/
theorem violation_view_alone_does_not_trigger_written_reply :
    unionArt22ReResearchBasis
        { unilateralTermination := true, employerViolatesLawOrContract := false,
          unionAssertsViolation := true, unionDemandsReResearch := false } ∧
      ¬ unionArt22WrittenReplyDuty
        { unilateralTermination := true, employerViolatesLawOrContract := false,
          unionAssertsViolation := true, unionDemandsReResearch := false } := by
  simp [unionArt22ReResearchBasis, unionArt22WrittenReplyDuty]

/-- 未认为违法违约而仅提出重新研究要求的，不满足第二十二条第二款书面答复义务的
    文本条件。 -/
theorem demand_without_violation_view_leaves_no_written_reply :
    ¬ unionArt22WrittenReplyDuty
      { unilateralTermination := true, employerViolatesLawOrContract := false,
        unionAssertsViolation := false, unionDemandsReResearch := true } := by
  simp [unionArt22WrittenReplyDuty]

/-- 书面答复义务以工会要求重新研究处理为必要条件。 -/
theorem written_reply_duty_requires_demand (f : ReResearchFacts)
    (h : unionArt22WrittenReplyDuty f) : f.unionDemandsReResearch = true :=
  h.2.2

/-- 单方解除、用人单位实际违法、工会要求重新研究时：书面答复义务只在工会法第二十二条
    第二款，劳动法第三十条没有该项义务。 -/
theorem reply_duty_only_in_union_law :
    unionArt22WrittenReplyDuty
        { unilateralTermination := true, employerViolatesLawOrContract := true,
          unionAssertsViolation := true, unionDemandsReResearch := true } ∧
      ¬ employerArt30WrittenReplyDuty
        { unilateralTermination := true, employerViolatesLawOrContract := true,
          unionAssertsViolation := true, unionDemandsReResearch := true } := by
  simp [unionArt22WrittenReplyDuty, employerArt30WrittenReplyDuty]

/-- 劳动法第三十条的"要求重新处理"权与工会法第二十二条第二款的书面答复义务不同：
    前者不以工会提出重新研究要求为成立要件（以用人单位实际违法为条件），后者以工会
    提出重新研究要求为必要条件，且产生书面答复义务。 -/
theorem labor_rehandle_without_written_reply_duty :
    laborArt30ReHandleRight
        { unilateralTermination := true, employerViolatesLawOrContract := true,
          unionAssertsViolation := false, unionDemandsReResearch := false } ∧
      ¬ employerArt30WrittenReplyDuty
        { unilateralTermination := true, employerViolatesLawOrContract := true,
          unionAssertsViolation := false, unionDemandsReResearch := false } := by
  simp [laborArt30ReHandleRight, employerArt30WrittenReplyDuty]

/-! ## 三、程序时点：事前协商、会中参与与事后交涉分属不同条文

延长工作时间上，劳动法第四十一条要求事前与工会和劳动者协商；工会法第三十九条第一款
要求用人单位召开会议讨论工作时间等涉及职工切身利益的问题时必须有工会代表参加。
两者都是行为前的程序，不能把工会法一侧说成只有第二十三条的事后交涉。工会法第二十三条
则以"违反劳动法律法规规定……侵犯职工劳动权益情形"为前提，属事后交涉。 -/

/-- 义务发生时点相对于侵权行为或用人单位行为的先后。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Timing where
  /-- 行为实施之前（事前程序）。 -/
  | beforeAct
  /-- 行为实施之后（事后救济）。 -/
  | afterAct
  deriving DecidableEq, Repr

/-- 需工会参与的劳动法典型事项。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Matter where
  /-- 裁减人员（劳动法第二十七条）。 -/
  | layoff
  /-- 延长工作时间（劳动法第四十一条）。 -/
  | overtime
  deriving DecidableEq, Repr

/-- 劳动法为裁员（第二十七条）与延长工作时间（第四十一条）规定的事前程序。 -/
@[legal_model]
def laborProcedureTiming : Matter → Timing
  | .layoff => .beforeAct
  | .overtime => .beforeAct

/-- 工会法第二十三条的介入时点：条文前提是"违反劳动法律法规规定，有下列侵犯职工劳动
    权益情形"，即以侵权已发生为条件，属事后交涉。 -/
@[legal_model]
def unionArt23RemedyTiming : Timing := .afterAct

/-- 讨论工作时间或其他涉及职工切身利益问题的会议与侵权事实的组合。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure WorkingHoursMeeting where
  /-- 用人单位是否召开会议讨论工作时间等涉及职工切身利益的问题。 -/
  meetingOnWorkingHours : Bool
  /-- 是否已发生违反劳动法律法规的侵权情形。 -/
  violationOccurred : Bool
  deriving DecidableEq, Repr

/-- 工会法第三十九条第一款：召开会议讨论工作时间等涉及职工切身利益问题的，必须有
    工会代表参加。该参与要求以会议召开为条件，不以侵权发生为前提。 -/
@[legal_model]
def unionArt39MeetingParticipation (f : WorkingHoursMeeting) : Bool :=
  f.meetingOnWorkingHours

/-- 工会法第二十三条的交涉以违反劳动法律法规的侵权情形发生为前提。 -/
@[legal_model]
def unionArt23RemedyApplies (f : WorkingHoursMeeting) : Bool :=
  f.violationOccurred

/-- 延长工作时间存在两项事前程序：劳动法第四十一条的协商与工会法第三十九条第一款的
    会议参与。 -/
theorem working_hours_has_prior_procedures_in_both_laws :
    laborProcedureTiming .overtime = .beforeAct ∧
      unionArt39MeetingParticipation ⟨true, false⟩ = true := by
  simp [laborProcedureTiming, unionArt39MeetingParticipation]

/-- 第三十九条第一款的会议参与要求不以侵权发生为前提；同一组"开会讨论、尚无侵权"
    的事实下，第二十三条的事后交涉不成立，而第三十九条的参与要求成立。 -/
theorem art39_participation_without_violation :
    unionArt39MeetingParticipation ⟨true, false⟩ = true ∧
      unionArt23RemedyApplies ⟨true, false⟩ = false := by
  simp [unionArt39MeetingParticipation, unionArt23RemedyApplies]

/-- 第二十三条的交涉仅在有侵权情形时成立，且其时点为事后。 -/
theorem art23_requires_violation_and_is_after_the_fact :
    unionArt23RemedyApplies ⟨true, true⟩ = true ∧
      unionArt23RemedyApplies ⟨true, false⟩ = false ∧ unionArt23RemedyTiming = .afterAct := by
  simp [unionArt23RemedyApplies, unionArt23RemedyTiming]

/-- 第二十三条的事后交涉时点。它不排除第三十九条就同一事项规定的事前或会中参与。 -/
theorem union_remedy_is_after_the_fact : unionArt23RemedyTiming = .afterAct := rfl

/-! ## 四、需回落到劳动法的两处工会法空白 -/

/-- 集体合同签订主体所依据的事实。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure BargainFacts where
  /-- 用人单位是否已建立工会。 -/
  unionEstablished : Bool
  deriving DecidableEq, Repr

/-- 劳动法第三十三条第二款：集体合同由工会代表职工签订；未建会时由职工推举的代表签订。
    两种情形都有签订主体。 -/
@[legal_model]
def laborHasBargainParty (_ : BargainFacts) : Bool := true

/-- 工会法第二十一条第二款只规定"工会代表职工"签订，未设未建会时的兜底主体。 -/
@[legal_model]
def unionHasBargainParty (f : BargainFacts) : Bool := f.unionEstablished

/-- 未建立工会时，工会法没有签订主体条款，须回落适用劳动法第三十三条第二款。 -/
theorem no_union_falls_back_to_labor (f : BargainFacts) (h : f.unionEstablished = false) :
    unionHasBargainParty f = false ∧ laborHasBargainParty f = true := by
  simp [unionHasBargainParty, laborHasBargainParty, h]

/-- 劳动争议调解委员会的组成事实。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure MediationCommittee where
  /-- 是否含职工代表。 -/
  workerRep : Bool
  /-- 是否含用人单位代表。 -/
  employerRep : Bool
  /-- 是否含工会代表。 -/
  unionRep : Bool
  /-- 主任是否由工会代表担任。 -/
  chairIsUnionRep : Bool
  deriving DecidableEq, Repr

/-- 劳动法第八十条第一款：劳动争议调解委员会由职工代表、用人单位代表和工会代表组成，
    主任由工会代表担任。 -/
@[legal_model]
def laborCommitteeLawful (c : MediationCommittee) : Prop :=
  c.workerRep = true ∧ c.employerRep = true ∧ c.unionRep = true ∧ c.chairIsUnionRep = true

/-- 工会法第二十九条第一款只规定工会参加企业的劳动争议调解工作，不规定调解委员会的
    三方组成与主任。 -/
@[legal_model]
def unionArt29MediationParticipation (c : MediationCommittee) : Prop := c.unionRep = true

/-- 只满足工会法第二十九条第一款的"参加"而缺少劳动法第八十条三方组成与主任要求的
    调解委员会，不合劳动法；该组成规则的回溯依据是劳动法第八十条，不是工会法。 -/
theorem union_clause_alone_insufficient :
    ∃ c : MediationCommittee,
      unionArt29MediationParticipation c ∧ ¬ laborCommitteeLawful c :=
  ⟨⟨false, false, true, false⟩, rfl, by simp [laborCommitteeLawful]⟩

/-! ## 法源与逐规则法律模型登记

每条实质规则各自登记为一个 `LegalModel`，主法源与辅助法源分别写明法律、版别、
条、款与原文；不以一个法源加一个元组承载多项判断。 -/

section LawModelRegistration

/-! ### 第一节：共同适用域内的工资来源比较 -/

/-- 劳动法第七条第一款：劳动者有权依法参加和组织工会。 -/
@[legal_model] def laborArt7EligibleModel : LegalModel (CommonWorker → Prop) :=
  ⟨{ source := ⟨⟨.registered "labor_law", "2018-12-29", 7, "1"⟩,
          "劳动者有权依法参加和组织工会。"⟩
     methods := [.literal]
     conclusion := "在共同适用域内，劳动法第七条的适格劳动者就是处于共同劳动者域的人。"
     scopeNote := "仅用于共同适用域内的工资来源条件比较，不界定劳动法全法主体范围。"
     assumptions := ["inCommonDomain 由外部给定为两法共同适用的劳动者前提"]
     externalFacts := ["是否属于两法共同适用的劳动者域"] }, laborArt7Eligible⟩

/-- 工会法第三条第一款：劳动者以工资收入为主要生活来源。 -/
@[legal_model] def unionWageSourceModel : LegalModel (CommonWorker → Prop) :=
  ⟨{ source := ⟨⟨.registered "cn_06_006", "2021-12-24", 3, "1"⟩,
          "在中国境内的企业、事业单位、机关、社会组织（以下统称用人单位）中以工资收入为主要生活来源的劳动者，不分民族、种族、性别、职业、宗教信仰、教育程度，都有依法参加和组织工会的权利。任何组织和个人不得阻挠和限制。"⟩
     methods := [.literal]
     conclusion := "工会法第三条第一款把'以工资收入为主要生活来源'写在参加和组织工会的劳动者资格之中。"
     scopeNote := "只提取工资来源这一项限定；不主张民族、种族、性别、职业、宗教信仰、教育程度等列举在本模块被建模。"
     externalFacts := ["是否以工资收入为主要生活来源"] }, unionWageSourceCondition⟩

/-- 工会法第三条第一款在共同适用域内的资格，并以劳动法第七条为比较对象。 -/
@[legal_model] def unionArt3EligibleModel : LegalModel (CommonWorker → Prop) :=
  ⟨{ source := ⟨⟨.registered "cn_06_006", "2021-12-24", 3, "1"⟩,
          "在中国境内的企业、事业单位、机关、社会组织（以下统称用人单位）中以工资收入为主要生活来源的劳动者，不分民族、种族、性别、职业、宗教信仰、教育程度，都有依法参加和组织工会的权利。任何组织和个人不得阻挠和限制。"⟩
     methods := [.literal, .systematic]
     conclusion := "在共同劳动者域内，工会法第三条第一款的资格等于劳动者前提加工资来源条件。"
     scopeNote := "只在共同适用域内比较工资来源；不据此证明工会法全法主体是劳动法主体的真子集，也不比较两法单位范围。"
     supporting := [⟨⟨⟨.registered "labor_law", "2018-12-29", 7, "1"⟩,
          "劳动者有权依法参加和组织工会。"⟩, .relatedProvision,
          "劳动法第七条为比较对象，不并入工会法要件。"⟩]
     assumptions := ["共同劳动者域为外部前提"]
     externalFacts := ["是否处于共同劳动者域", "是否以工资收入为主要生活来源"] },
    unionArt3Eligible⟩

/-! ### 第二节：第二十二条的介入类型、条件与义务 -/

/-- 劳动法第三十条的工会意见权。 -/
@[legal_model] def laborArt30AdviceRightModel : LegalModel (Measure → Bool) :=
  ⟨{ source := ⟨⟨.registered "labor_law", "2018-12-29", 30, "1"⟩,
          "用人单位解除劳动合同，工会认为不适当的，有权提出意见。如果用人单位违反法律、法规或者劳动合同，工会有权要求重新处理；劳动者申请仲裁或者提起诉讼的，工会应当依法给予支持和帮助。"⟩
     methods := [.literal]
     conclusion := "劳动法第三十条对解除劳动合同给工会'认为不适当即提出意见'的权利；该条不覆盖不解除合同的处分。"
     scopeNote := "只建模意见权；同条的重新处理权另见 laborArt30ReHandleRight，仲裁诉讼支持权未建模。"
     externalFacts := ["是否解除劳动合同、工会是否认为不适当"] }, laborArt30AdviceRight⟩

/-- 工会法第二十二条第一款的工会意见权。 -/
@[legal_model] def unionArt22Para1AdviceRightModel :
    LegalModel (Bool → Measure → Bool) :=
  ⟨{ source := ⟨⟨.registered "cn_06_006", "2021-12-24", 22, "1"⟩,
          "企业、事业单位、社会组织处分职工，工会认为不适当的，有权提出意见。"⟩
     methods := [.literal]
     conclusion := "第二十二条第一款对'处分职工'给工会意见权；单方解除是否属于'处分'原文未明确，作为解释参数。"
     scopeNote := "解释参数取 true 或 false 都保留；不得把任一侧当作唯一法定解释。"
     externalFacts := ["是否属于处分职工、工会是否认为不适当"] }, unionArt22Para1AdviceRight⟩

/-- 工会法第二十二条第二款前段的事先通知义务。 -/
@[legal_model] def employerArt22PriorNoticeDutyModel : LegalModel (Measure → Bool) :=
  ⟨{ source := ⟨⟨.registered "cn_06_006", "2021-12-24", 22, "2"⟩,
          "用人单位单方面解除职工劳动合同时，应当事先将理由通知工会，工会认为用人单位违反法律、法规和有关合同，要求重新研究处理时，用人单位应当研究工会的意见，并将处理结果书面通知工会。"⟩
     methods := [.literal]
     conclusion := "单方解除时用人单位应当事先将理由通知工会；此义务发生于解除之前，不以工会要求重新研究为条件。"
     scopeNote := "只建模事先通知义务；后段的书面答复义务另见 employerArt22WrittenReplyDutyModel。"
     externalFacts := ["是否单方面解除劳动合同"] }, employerArt22PriorNoticeDuty⟩

/-- 劳动法第三十条未设事先通知义务。 -/
@[legal_model] def employerArt30PriorNoticeDutyModel : LegalModel (Measure → Bool) :=
  ⟨{ source := ⟨⟨.registered "labor_law", "2018-12-29", 30, "1"⟩,
          "用人单位解除劳动合同，工会认为不适当的，有权提出意见。如果用人单位违反法律、法规或者劳动合同，工会有权要求重新处理；劳动者申请仲裁或者提起诉讼的，工会应当依法给予支持和帮助。"⟩
     methods := [.literal]
     conclusion := "劳动法第三十条只规定工会的意见权、要求重新处理权与仲裁诉讼支持，未规定用人单位事先通知理由的义务。"
     scopeNote := "消极结论限于第三十条文本；其他法律或集体合同另有约定的不在本条射程。" }, employerArt30PriorNoticeDuty⟩

/-- 劳动法第三十条的重新处理权。 -/
@[legal_model] def laborArt30ReHandleRightModel : LegalModel (ReResearchFacts → Prop) :=
  ⟨{ source := ⟨⟨.registered "labor_law", "2018-12-29", 30, "1"⟩,
          "用人单位解除劳动合同，工会认为不适当的，有权提出意见。如果用人单位违反法律、法规或者劳动合同，工会有权要求重新处理；劳动者申请仲裁或者提起诉讼的，工会应当依法给予支持和帮助。"⟩
     methods := [.literal]
     conclusion := "用人单位违反法律、法规或者劳动合同的，工会有权要求重新处理；该条未设用人单位的书面答复义务。"
     scopeNote := "条件按条文为用人单位实际违法违约；不以工会另行提出重新研究要求为要件。"
     externalFacts := ["是否单方解除", "用人单位是否实际违反法律、法规或劳动合同"] }, laborArt30ReHandleRight⟩

/-- 工会法第二十二条第二款中段的重新研究依据。 -/
@[legal_model] def unionArt22ReResearchBasisModel : LegalModel (ReResearchFacts → Prop) :=
  ⟨{ source := ⟨⟨.registered "cn_06_006", "2021-12-24", 22, "2"⟩,
          "用人单位单方面解除职工劳动合同时，应当事先将理由通知工会，工会认为用人单位违反法律、法规和有关合同，要求重新研究处理时，用人单位应当研究工会的意见，并将处理结果书面通知工会。"⟩
     methods := [.literal]
     conclusion := "工会认为用人单位违反法律、法规和有关合同时，具备要求重新研究处理的文本条件；该条使用的是工会的判断。"
     scopeNote := "本模型只刻画要求重新研究的依据；产生书面答复义务还须工会实际提出重新研究要求，见 employerArt22WrittenReplyDutyModel。"
     externalFacts := ["是否单方解除", "工会是否认为用人单位违反法律、法规和有关合同", "工会是否要求重新研究处理"] },
    unionArt22ReResearchBasis⟩

/-- 工会法第二十二条第二款后段的书面答复义务。 -/
@[legal_model] def employerArt22WrittenReplyDutyModel : LegalModel (ReResearchFacts → Prop) :=
  ⟨{ source := ⟨⟨.registered "cn_06_006", "2021-12-24", 22, "2"⟩,
          "用人单位单方面解除职工劳动合同时，应当事先将理由通知工会，工会认为用人单位违反法律、法规和有关合同，要求重新研究处理时，用人单位应当研究工会的意见，并将处理结果书面通知工会。"⟩
     methods := [.literal]
     conclusion := "工会认为用人单位违法违约并要求重新研究处理时，用人单位应当研究工会的意见，并将处理结果书面通知工会。"
     scopeNote := "书面答复义务以工会提出重新研究要求为必要条件，与事先通知义务区分。"
     externalFacts := ["是否单方解除", "工会是否认为违法违约", "工会是否要求重新研究处理"] },
    unionArt22WrittenReplyDuty⟩

/-- 劳动法第三十条未设研究并书面通知处理结果的义务。 -/
@[legal_model] def employerArt30WrittenReplyDutyModel : LegalModel (ReResearchFacts → Prop) :=
  ⟨{ source := ⟨⟨.registered "labor_law", "2018-12-29", 30, "1"⟩,
          "用人单位解除劳动合同，工会认为不适当的，有权提出意见。如果用人单位违反法律、法规或者劳动合同，工会有权要求重新处理；劳动者申请仲裁或者提起诉讼的，工会应当依法给予支持和帮助。"⟩
     methods := [.literal]
     conclusion := "劳动法第三十条只规定工会有权要求重新处理，未规定用人单位研究工会意见并书面通知处理结果的义务。"
     scopeNote := "消极结论限于第三十条文本；不排除其他规范另设义务。" }, employerArt30WrittenReplyDuty⟩

/-! ### 第三节：程序时点与第三十九条的会议参与 -/

/-- 劳动法第二十七条、第四十一条的事前程序时点。 -/
@[legal_model] def laborProcedureTimingModel : LegalModel (Matter → Timing) :=
  ⟨{ source := ⟨⟨.registered "labor_law", "2018-12-29", 27, "1"⟩,
          "用人单位濒临破产进行法定整顿期间或者生产经营状况发生严重困难，确需裁减人员的，应当提前三十日向工会或者全体职工说明情况，听取工会或者职工的意见，经向劳动行政部门报告后，可以裁减人员。"⟩
     methods := [.literal]
     conclusion := "裁减人员须提前三十日说明情况并听取意见，属行为前程序；延长工作时间的事前协商见辅助法源第四十一条。"
     scopeNote := "只刻画本模块两项劳动法程序的时点，不涉及工会法其他条款。"
     supporting := [⟨⟨⟨.registered "labor_law", "2018-12-29", 41, "1"⟩,
          "用人单位由于生产经营需要，经与工会和劳动者协商后可以延长工作时间，一般每日不得超过一小时；因特殊原因需要延长工作时间的，在保障劳动者身体健康的条件下延长工作时间每日不得超过三小时，但是每月不得超过三十六小时。"⟩, .relatedProvision,
          "第四十一条：延长工作时间须经与工会和劳动者协商，属事前程序。"⟩]
     externalFacts := ["是否属于裁减人员或延长工作时间"] }, laborProcedureTiming⟩

/-- 工会法第二十三条的事后交涉时点。 -/
@[legal_model] def unionArt23RemedyTimingModel : LegalModel Timing :=
  ⟨{ source := ⟨⟨.registered "cn_06_006", "2021-12-24", 23, "1"⟩,
          "企业、事业单位、社会组织违反劳动法律法规规定，有下列侵犯职工劳动权益情形，工会应当代表职工与企业、事业单位、社会组织交涉，要求企业、事业单位、社会组织采取措施予以改正；企业、事业单位、社会组织应当予以研究处理，并向工会作出答复；企业、事业单位、社会组织拒不改正的，工会可以提请当地人民政府依法作出处理:"⟩
     methods := [.literal]
     conclusion := "第二十三条以违反劳动法律法规规定并存在侵犯职工劳动权益情形为前提，属侵权发生后的交涉。"
     scopeNote := "只刻画第二十三条，不排除工会法第三十九条等事前或会中参与条款。" }, unionArt23RemedyTiming⟩

/-- 工会法第三十九条第一款的会议参与要求。 -/
@[legal_model] def unionArt39MeetingParticipationModel : LegalModel (WorkingHoursMeeting → Bool) :=
  ⟨{ source := ⟨⟨.registered "cn_06_006", "2021-12-24", 39, "1"⟩,
          "企业、事业单位、社会组织研究经营管理和发展的重大问题应当听取工会的意见；召开会议讨论有关工资、福利、劳动安全卫生、工作时间、休息休假、女职工保护和社会保险等涉及职工切身利益的问题，必须有工会代表参加。"⟩
     methods := [.literal]
     conclusion := "召开会议讨论工作时间等涉及职工切身利益的问题时，必须有工会代表参加；该要求以会议召开为条件，不以侵权发生为前提。"
     scopeNote := "只建模'讨论工作时间'这一列举事项；其他列举事项未逐一建模。"
     externalFacts := ["是否召开会议讨论工作时间"] }, unionArt39MeetingParticipation⟩

/-- 工会法第二十三条的交涉前提。 -/
@[legal_model] def unionArt23RemedyAppliesModel : LegalModel (WorkingHoursMeeting → Bool) :=
  ⟨{ source := ⟨⟨.registered "cn_06_006", "2021-12-24", 23, "1"⟩,
          "企业、事业单位、社会组织违反劳动法律法规规定，有下列侵犯职工劳动权益情形，工会应当代表职工与企业、事业单位、社会组织交涉，要求企业、事业单位、社会组织采取措施予以改正；企业、事业单位、社会组织应当予以研究处理，并向工会作出答复；企业、事业单位、社会组织拒不改正的，工会可以提请当地人民政府依法作出处理:"⟩
     methods := [.literal]
     conclusion := "第二十三条的交涉以违反劳动法律法规规定的侵权情形存在为前提。"
     scopeNote := "不核定侵权是否实际成立，由外部事实给定。" }, unionArt23RemedyApplies⟩

/-! ### 第四节：集体合同主体与劳动争议调解委员会 -/

/-- 劳动法第三十三条第二款的集体合同签订主体。 -/
@[legal_model] def laborHasBargainPartyModel : LegalModel (BargainFacts → Bool) :=
  ⟨{ source := ⟨⟨.registered "labor_law", "2018-12-29", 33, "2"⟩,
          "集体合同由工会代表职工与企业签订；没有建立工会的企业，由职工推举的代表与企业签订。"⟩
     methods := [.literal]
     conclusion := "已建会由工会代表职工签订，未建会由职工推举的代表签订；两种情形都有签订主体。"
     scopeNote := "只建模签订主体，不涉及集体合同内容与草案讨论程序。"
     externalFacts := ["用人单位是否已建立工会"] }, laborHasBargainParty⟩

/-- 工会法第二十一条第二款的集体合同签订主体。 -/
@[legal_model] def unionHasBargainPartyModel : LegalModel (BargainFacts → Bool) :=
  ⟨{ source := ⟨⟨.registered "cn_06_006", "2021-12-24", 21, "2"⟩,
          "工会代表职工与企业、实行企业化管理的事业单位、社会组织进行平等协商，依法签订集体合同。集体合同草案应当提交职工代表大会或者全体职工讨论通过。"⟩
     methods := [.literal]
     conclusion := "第二十一条第二款只规定工会代表职工签订集体合同；未规定未建立工会时的签订主体。"
     scopeNote := "空白判断限于本条文本；未建会时的兜底主体由劳动法第三十三条第二款规定。" }, unionHasBargainParty⟩

/-- 劳动法第八十条第一款的劳动争议调解委员会组成与主任。 -/
@[legal_model] def laborCommitteeLawfulModel : LegalModel (MediationCommittee → Prop) :=
  ⟨{ source := ⟨⟨.registered "labor_law", "2018-12-29", 80, "1"⟩,
          "在用人单位内，可以设立劳动争议调解委员会。劳动争议调解委员会由职工代表、用人单位代表和工会代表组成。劳动争议调解委员会主任由工会代表担任。"⟩
     methods := [.literal]
     conclusion := "调解委员会由职工代表、用人单位代表和工会代表三方组成，主任由工会代表担任。"
     scopeNote := "只建模组成与主任；调解协议履行等第二款内容未建模。"
     externalFacts := ["调解委员会是否含三方代表、主任是否由工会代表担任"] }, laborCommitteeLawful⟩

/-- 工会法第二十九条第一款的调解参与。 -/
@[legal_model] def unionArt29MediationParticipationModel : LegalModel (MediationCommittee → Prop) :=
  ⟨{ source := ⟨⟨.registered "cn_06_006", "2021-12-24", 29, "1"⟩,
          "工会参加企业的劳动争议调解工作。"⟩
     methods := [.literal]
     conclusion := "第二十九条第一款只规定工会参加企业的劳动争议调解工作，未规定调解委员会的组成与主任。"
     scopeNote := "只建模'参加'；第二款仲裁组织的工会代表参加未建模。" }, unionArt29MediationParticipation⟩

end LawModelRegistration

end CnLaw.Semantics.UnionLaborLawCross
