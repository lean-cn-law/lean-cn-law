import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国港口法》第45、46、48、50、51、52、53、55、56、58条 · 法律责任触发、罚款幅度与处置分流

2003年6月28日通过、2004年1月1日起施行，2018年12月29日
第三次修正并施行本（版本键2018-12-29，与既有港口法专题
一致），全法共62条。原文逐字核对仓库固定镜像的逐条规范层
（CnLawNational.N.Economic.S034）。

本专题只核十条：第45条违法行为纳入信用记录并公示；第46条
违反港口规划建设、未经批准使用岸线的限期改正、强制拆除、
五万元以下罚款与审批部门责任人员行政处分；第48条设施未经
验收合格擅自投入使用的停止使用、限期改正与五万元以下罚款；
第50条不优先安排抢险、救灾、国防急需物资作业的改正与严重
后果吊销许可证；第51条垄断与不正当竞争的转致责任；第52条
违反安全生产规定的处罚、情节严重吊销与主要负责人处分、刑事
责任；第53条船舶进出港口未报告的转致处罚；第55条港口水域
养殖、种植的限期改正、强制拆除与一万元以下罚款；第56条
未经批准危及港口安全活动与倾倒泥土砂石的停止、消除隐患、
五千元以上五万元以下罚款、海事处罚分流与刑事责任；第58条
行政机关干预经营自主权、摊派与违法收费的改正、退回与处分。
既有登记第49条、在审专题第47、54条不重证；第57条镜像未收
列举各项、第59至61条适用衔接、第62条施行不在本专题内，
施行条款不另写本地日期比较。

并列行为、并列主体、并列处置逐项独立入参；情节严重、构成
犯罪、逾期等附加事实未定时只影响依赖该事实的结论，未定不
塌陷为否定、也不污染无关结论，强三值析取中任一分支确立时
结论即确立。罚款拟定额以整数分入参：裁量性罚款零分表示不
处罚款，负数拟定额为非法输入保留未定。多项结论依次对应各
模型结论与范围说明列明的顺序。
-/

namespace CnLaw.Semantics.Economic.Ports.PenaltyTriggers
open CnLaw CnLaw.Organization

/-- 1项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerSingle where
  firstTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 2项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerPair where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 3项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerTriple where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  thirdTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 4项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerQuad where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  thirdTrigger : FactStatus
  fourthTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 5项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerFive where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  thirdTrigger : FactStatus
  fourthTrigger : FactStatus
  fifthTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 7项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerSeven where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  thirdTrigger : FactStatus
  fourthTrigger : FactStatus
  fifthTrigger : FactStatus
  sixthTrigger : FactStatus
  seventhTrigger : FactStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "三值析取确证条件，供并列行为独立入参的刻画证明"]
theorem factStatus_or_established_iff (a b : FactStatus) :
    (a.or b) = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_auxiliary "三值合取确证条件，供附加事实门控的刻画证明"]
theorem factStatus_and_established_iff (a b : FactStatus) :
    (a.and b) = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.and]

@[legal_auxiliary "三值否定确证条件，供处罚分流的刻画证明"]
theorem factStatus_not_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> simp [FactStatus.not]

@[legal_auxiliary "三值析取否定条件，供罚款分流的刻画证明"]
theorem factStatus_or_negated_iff (a b : FactStatus) :
    (a.or b) = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_auxiliary "三值合取否定条件，供罚款分流的刻画证明"]
theorem factStatus_and_negated_iff (a b : FactStatus) :
    (a.and b) = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> simp [FactStatus.and]

@[legal_auxiliary "三值否定之否定条件，供罚款分流的刻画证明"]
theorem factStatus_not_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> simp [FactStatus.not]

/-- 裁量性罚款拟定额（整数分）合规核对：零分表示不处罚款，
负数拟定额为非法输入保留未定，触发未定时正拟定额保留未定。 -/
@[legal_auxiliary "裁量性罚款拟定额合规核对，供各条罚款幅度模型共用"]
def optionalFineFits (trigger : FactStatus) (capFen proposalFen : Int) : FactStatus :=
  if proposalFen < 0 then .undetermined
  else if proposalFen = 0 then .established
  else match trigger with
    | .established => if proposalFen ≤ capFen then .established else .negated
    | .negated => .negated
    | .undetermined => .undetermined

@[legal_auxiliary "裁量性罚款拟定额合规确证条件，供各条刻画证明"]
theorem optionalFineFits_established_iff (trigger : FactStatus)
    (capFen proposalFen : Int) :
    optionalFineFits trigger capFen proposalFen = .established ↔
      0 ≤ proposalFen ∧
        (proposalFen = 0 ∨ (trigger = .established ∧ proposalFen ≤ capFen)) := by
  cases trigger <;> simp only [optionalFineFits] <;> (try split) <;> (try split) <;> (try split) <;> simp_all <;> omega

/-- 强制性罚款拟定额（整数分）合规核对：触发确立时拟定额须在
闭区间内，触发否定时只以零分合规，负数拟定额保留未定。 -/
@[legal_auxiliary "强制性罚款拟定额合规核对，供第56条罚款幅度模型共用"]
def mandatoryFineFits (trigger : FactStatus) (floorFen capFen proposalFen : Int) :
    FactStatus :=
  if proposalFen < 0 then .undetermined
  else match trigger with
    | .established =>
        if floorFen ≤ proposalFen ∧ proposalFen ≤ capFen then .established
        else .negated
    | .negated => if proposalFen = 0 then .established else .negated
    | .undetermined => .undetermined

@[legal_auxiliary "强制性罚款拟定额合规确证条件，供第56条刻画证明"]
theorem mandatoryFineFits_established_iff (trigger : FactStatus)
    (floorFen capFen proposalFen : Int) :
    mandatoryFineFits trigger floorFen capFen proposalFen = .established ↔
      0 ≤ proposalFen ∧
        ((trigger = .established ∧ (floorFen ≤ proposalFen ∧ proposalFen ≤ capFen)) ∨
          (trigger = .negated ∧ proposalFen = 0)) := by
  cases trigger <;> simp only [mandatoryFineFits] <;> (try split) <;> (try split) <;> simp_all <;> omega

@[legal_model] def article45 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := .inEdition ⟨"cn_05_034", "2018-12-29"⟩ 45 "1"
        "港口经营人、港口理货业务经营人有本法规定的违法行为的，依照有关法律、行政法规的规定纳入信用记录，并予以公示。"
     methods := [.literal]
     conclusion := "港口经营人或者港口理货业务经营人有本法规定的违法行为时，触发依照有关法律、行政法规的规定纳入信用记录并予以公示。"
     scopeNote := "只核第45条纳入信用记录、予以公示两项触发，依次为第一、第二项结论；同一主体是否为港口经营人、是否为港口理货业务经营人逐项独立入参并析取，有本法规定的违法行为为带本法限定的外部事实，信用记录的具体内容与公示方式依照有关法律、行政法规不在本结论内。"
     externalFacts := ["同一主体是否为港口经营人", "同一主体是否为港口理货业务经营人", "该主体是否有本法规定的违法行为"] },
   fun portOperator tallyOperator violationOfThisLaw =>
     ⟨(portOperator.or tallyOperator).and violationOfThisLaw, (portOperator.or tallyOperator).and violationOfThisLaw⟩⟩

theorem article45_established :
    (article45.expected .established .established .established).firstTrigger = .established ∧
      (article45.expected .established .established .established).secondTrigger = .established := by
  decide

theorem article45_gates :
    (article45.expected .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article45.expected .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article45.expected .negated .negated .negated).firstTrigger = .negated ∧
      (article45.expected .negated .negated .negated).secondTrigger = .negated := by
  decide

theorem article45_characterization (portOperator : FactStatus) (tallyOperator : FactStatus) (violationOfThisLaw : FactStatus) :
    ((article45.expected portOperator tallyOperator violationOfThisLaw).firstTrigger = .established ↔
        (portOperator = .established ∨ tallyOperator = .established) ∧ violationOfThisLaw = .established) ∧
      ((article45.expected portOperator tallyOperator violationOfThisLaw).secondTrigger = .established ↔
        (portOperator = .established ∨ tallyOperator = .established) ∧ violationOfThisLaw = .established) := by
  simp [article45, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article46Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → Int → TriggerQuad) :=
  ⟨{ source := .inEdition ⟨"cn_05_034", "2018-12-29"⟩ 46 "1"
        "有下列行为之一的，由县级以上地方人民政府或者港口行政管理部门责令限期改正；逾期不改正的，由作出限期改正决定的机关申请人民法院强制拆除违法建设的设施；可以处五万元以下罚款："
     methods := [.literal]
     supporting := [⟨.inEdition ⟨"cn_05_034", "2018-12-29"⟩ 46 "1"
          "(一)违反港口规划建设港口、码头或者其他港口设施的；", .relatedProvision, "第46条第1款第一项列举行为。"⟩,
       ⟨.inEdition ⟨"cn_05_034", "2018-12-29"⟩ 46 "1"
          "(二)未经依法批准，建设港口设施使用港口岸线的。", .relatedProvision, "第46条第1款第二项列举行为。"⟩]
     conclusion := "违反港口规划建设港口、码头或者其他港口设施，或者未经依法批准建设港口设施使用港口岸线任一确立时，触发责令限期改正与可以处五万元以下罚款；逾期不改正的，另触发由作出限期改正决定的机关申请人民法院强制拆除违法建设的设施；拟定罚款额以整数分核对，不处罚款或者不超过五万元为合规。"
     scopeNote := "只核第46条第1款责令限期改正、申请人民法院强制拆除、可以处五万元以下罚款、拟定罚款额合规四项，依次为第一至第四项结论；两项列举行为逐项独立入参并析取，逾期不改正只门控强制拆除，罚款为裁量性拟定额合规核对、零分表示不处罚款、负数拟定额保留未定。"
     externalFacts := ["是否违反港口规划建设港口、码头或者其他港口设施", "是否未经依法批准建设港口设施使用港口岸线", "是否逾期不改正", "拟定罚款额（整数分，零分表示不处罚款）"] },
   fun constructionViolatingPlan unapprovedShorelineUse overdueWithoutCorrection proposalFen =>
     ⟨constructionViolatingPlan.or unapprovedShorelineUse, (constructionViolatingPlan.or unapprovedShorelineUse).and overdueWithoutCorrection, constructionViolatingPlan.or unapprovedShorelineUse, optionalFineFits (constructionViolatingPlan.or unapprovedShorelineUse) 5000000 proposalFen⟩⟩

theorem article46Paragraph1_established :
    (article46Paragraph1.expected .established .established .established 0).firstTrigger = .established ∧
      (article46Paragraph1.expected .established .established .established 0).secondTrigger = .established ∧
      (article46Paragraph1.expected .established .established .established 0).thirdTrigger = .established ∧
      (article46Paragraph1.expected .established .established .established 0).fourthTrigger = .established := by
  decide

theorem article46Paragraph1_gates :
    (article46Paragraph1.expected .undetermined .undetermined .undetermined 0).firstTrigger = .undetermined ∧
      (article46Paragraph1.expected .undetermined .undetermined .undetermined 0).secondTrigger = .undetermined ∧
      (article46Paragraph1.expected .undetermined .undetermined .undetermined 0).thirdTrigger = .undetermined ∧
      (article46Paragraph1.expected .undetermined .undetermined .undetermined 0).fourthTrigger = .established ∧
      (article46Paragraph1.expected .negated .negated .negated 0).firstTrigger = .negated ∧
      (article46Paragraph1.expected .negated .negated .negated 0).secondTrigger = .negated ∧
      (article46Paragraph1.expected .negated .negated .negated 0).thirdTrigger = .negated ∧
      (article46Paragraph1.expected .negated .negated .negated 0).fourthTrigger = .established := by
  decide

theorem article46Paragraph1_characterization (constructionViolatingPlan : FactStatus) (unapprovedShorelineUse : FactStatus) (overdueWithoutCorrection : FactStatus) (proposalFen : Int) :
    ((article46Paragraph1.expected constructionViolatingPlan unapprovedShorelineUse overdueWithoutCorrection proposalFen).firstTrigger = .established ↔
        constructionViolatingPlan = .established ∨ unapprovedShorelineUse = .established) ∧
      ((article46Paragraph1.expected constructionViolatingPlan unapprovedShorelineUse overdueWithoutCorrection proposalFen).secondTrigger = .established ↔
        (constructionViolatingPlan = .established ∨ unapprovedShorelineUse = .established) ∧ overdueWithoutCorrection = .established) ∧
      ((article46Paragraph1.expected constructionViolatingPlan unapprovedShorelineUse overdueWithoutCorrection proposalFen).thirdTrigger = .established ↔
        constructionViolatingPlan = .established ∨ unapprovedShorelineUse = .established) ∧
      ((article46Paragraph1.expected constructionViolatingPlan unapprovedShorelineUse overdueWithoutCorrection proposalFen).fourthTrigger = .established ↔
        0 ≤ proposalFen ∧ (proposalFen = 0 ∨ ((constructionViolatingPlan = .established ∨ unapprovedShorelineUse = .established) ∧ proposalFen ≤ 5000000))) := by
  simp [article46Paragraph1, optionalFineFits_established_iff, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article46Paragraph2 :
    LegalModel (FactStatus → TriggerSingle) :=
  ⟨{ source := .inEdition ⟨"cn_05_034", "2018-12-29"⟩ 46 "2"
        "建设项目的审批部门对违反港口规划的建设项目予以批准的，对其直接负责的主管人员和其他直接责任人员，依法给予行政处分。"
     methods := [.literal]
     conclusion := "建设项目的审批部门对违反港口规划的建设项目予以批准时，触发对其直接负责的主管人员和其他直接责任人员依法给予行政处分。"
     scopeNote := "只核第46条第2款依法给予行政处分一项触发；审批部门批准违反港口规划的建设项目为带主体与对象限定的外部事实，处分种类条文未定不在本结论内。"
     externalFacts := ["建设项目的审批部门是否对违反港口规划的建设项目予以批准"] },
   fun approvalOfPlanViolatingProject =>
     ⟨approvalOfPlanViolatingProject⟩⟩

theorem article46Paragraph2_established :
    (article46Paragraph2.expected .established).firstTrigger = .established := by
  decide

theorem article46Paragraph2_gates :
    (article46Paragraph2.expected .undetermined).firstTrigger = .undetermined ∧
      (article46Paragraph2.expected .negated).firstTrigger = .negated := by
  decide

theorem article46Paragraph2_characterization (approvalOfPlanViolatingProject : FactStatus) :
    ((article46Paragraph2.expected approvalOfPlanViolatingProject).firstTrigger = .established ↔
        approvalOfPlanViolatingProject = .established) := by
  simp [article46Paragraph2]

@[legal_model] def article48 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Int → TriggerQuad) :=
  ⟨{ source := .inEdition ⟨"cn_05_034", "2018-12-29"⟩ 48 "1"
        "码头或者港口装卸设施、客运设施未经验收合格，擅自投入使用的，由港口行政管理部门责令停止使用，限期改正，可以处五万元以下罚款。"
     methods := [.literal]
     conclusion := "码头、港口装卸设施或者客运设施未经验收合格而擅自投入使用时，触发责令停止使用、限期改正与可以处五万元以下罚款；拟定罚款额以整数分核对，不处罚款或者不超过五万元为合规。"
     scopeNote := "只核第48条责令停止使用、限期改正、可以处五万元以下罚款、拟定罚款额合规四项，依次为第一至第四项结论；码头、港口装卸设施、客运设施逐项独立入参并析取，未经验收合格与擅自投入使用合取，罚款为裁量性拟定额合规核对、零分表示不处罚款、负数拟定额保留未定。"
     externalFacts := ["所查设施是否为码头", "所查设施是否为港口装卸设施", "所查设施是否为客运设施", "所查设施是否未经验收合格", "是否擅自将所查设施投入使用", "拟定罚款额（整数分，零分表示不处罚款）"] },
   fun wharf handlingFacility passengerFacility notAcceptedAsQualified unauthorizedUse proposalFen =>
     ⟨((wharf.or handlingFacility).or passengerFacility).and (notAcceptedAsQualified.and unauthorizedUse), ((wharf.or handlingFacility).or passengerFacility).and (notAcceptedAsQualified.and unauthorizedUse), ((wharf.or handlingFacility).or passengerFacility).and (notAcceptedAsQualified.and unauthorizedUse), optionalFineFits (((wharf.or handlingFacility).or passengerFacility).and (notAcceptedAsQualified.and unauthorizedUse)) 5000000 proposalFen⟩⟩

theorem article48_established :
    (article48.expected .established .established .established .established .established 0).firstTrigger = .established ∧
      (article48.expected .established .established .established .established .established 0).secondTrigger = .established ∧
      (article48.expected .established .established .established .established .established 0).thirdTrigger = .established ∧
      (article48.expected .established .established .established .established .established 0).fourthTrigger = .established := by
  decide

theorem article48_gates :
    (article48.expected .undetermined .undetermined .undetermined .undetermined .undetermined 0).firstTrigger = .undetermined ∧
      (article48.expected .undetermined .undetermined .undetermined .undetermined .undetermined 0).secondTrigger = .undetermined ∧
      (article48.expected .undetermined .undetermined .undetermined .undetermined .undetermined 0).thirdTrigger = .undetermined ∧
      (article48.expected .undetermined .undetermined .undetermined .undetermined .undetermined 0).fourthTrigger = .established ∧
      (article48.expected .negated .negated .negated .negated .negated 0).firstTrigger = .negated ∧
      (article48.expected .negated .negated .negated .negated .negated 0).secondTrigger = .negated ∧
      (article48.expected .negated .negated .negated .negated .negated 0).thirdTrigger = .negated ∧
      (article48.expected .negated .negated .negated .negated .negated 0).fourthTrigger = .established := by
  decide

theorem article48_characterization (wharf : FactStatus) (handlingFacility : FactStatus) (passengerFacility : FactStatus) (notAcceptedAsQualified : FactStatus) (unauthorizedUse : FactStatus) (proposalFen : Int) :
    ((article48.expected wharf handlingFacility passengerFacility notAcceptedAsQualified unauthorizedUse proposalFen).firstTrigger = .established ↔
        ((wharf = .established ∨ handlingFacility = .established) ∨ passengerFacility = .established) ∧ (notAcceptedAsQualified = .established ∧ unauthorizedUse = .established)) ∧
      ((article48.expected wharf handlingFacility passengerFacility notAcceptedAsQualified unauthorizedUse proposalFen).secondTrigger = .established ↔
        ((wharf = .established ∨ handlingFacility = .established) ∨ passengerFacility = .established) ∧ (notAcceptedAsQualified = .established ∧ unauthorizedUse = .established)) ∧
      ((article48.expected wharf handlingFacility passengerFacility notAcceptedAsQualified unauthorizedUse proposalFen).thirdTrigger = .established ↔
        ((wharf = .established ∨ handlingFacility = .established) ∨ passengerFacility = .established) ∧ (notAcceptedAsQualified = .established ∧ unauthorizedUse = .established)) ∧
      ((article48.expected wharf handlingFacility passengerFacility notAcceptedAsQualified unauthorizedUse proposalFen).fourthTrigger = .established ↔
        0 ≤ proposalFen ∧ (proposalFen = 0 ∨ ((((wharf = .established ∨ handlingFacility = .established) ∨ passengerFacility = .established) ∧ (notAcceptedAsQualified = .established ∧ unauthorizedUse = .established)) ∧ proposalFen ≤ 5000000))) := by
  simp [article48, optionalFineFits_established_iff, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article50 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := .inEdition ⟨"cn_05_034", "2018-12-29"⟩ 50 "1"
        "港口经营人不优先安排抢险物资、救灾物资、国防建设急需物资的作业的，由港口行政管理部门责令改正；造成严重后果的，吊销港口经营许可证。"
     methods := [.literal]
     conclusion := "港口经营人不优先安排抢险物资、救灾物资或者国防建设急需物资的作业时，触发责令改正；造成严重后果的，另触发吊销港口经营许可证。"
     scopeNote := "只核第50条责令改正、吊销港口经营许可证两项触发，依次为第一、第二项结论；主体为港口经营人明示入参，抢险物资、救灾物资、国防建设急需物资三类作业逐项独立入参并析取，造成严重后果只门控吊销。"
     externalFacts := ["主体是否为港口经营人", "是否不优先安排抢险物资的作业", "是否不优先安排救灾物资的作业", "是否不优先安排国防建设急需物资的作业", "是否造成严重后果"] },
   fun portOperator emergencySuppliesNotPrioritized reliefSuppliesNotPrioritized defenseSuppliesNotPrioritized seriousConsequences =>
     ⟨portOperator.and ((emergencySuppliesNotPrioritized.or reliefSuppliesNotPrioritized).or defenseSuppliesNotPrioritized), (portOperator.and ((emergencySuppliesNotPrioritized.or reliefSuppliesNotPrioritized).or defenseSuppliesNotPrioritized)).and seriousConsequences⟩⟩

theorem article50_established :
    (article50.expected .established .established .established .established .established).firstTrigger = .established ∧
      (article50.expected .established .established .established .established .established).secondTrigger = .established := by
  decide

theorem article50_gates :
    (article50.expected .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article50.expected .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article50.expected .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article50.expected .negated .negated .negated .negated .negated).secondTrigger = .negated := by
  decide

theorem article50_characterization (portOperator : FactStatus) (emergencySuppliesNotPrioritized : FactStatus) (reliefSuppliesNotPrioritized : FactStatus) (defenseSuppliesNotPrioritized : FactStatus) (seriousConsequences : FactStatus) :
    ((article50.expected portOperator emergencySuppliesNotPrioritized reliefSuppliesNotPrioritized defenseSuppliesNotPrioritized seriousConsequences).firstTrigger = .established ↔
        portOperator = .established ∧ ((emergencySuppliesNotPrioritized = .established ∨ reliefSuppliesNotPrioritized = .established) ∨ defenseSuppliesNotPrioritized = .established)) ∧
      ((article50.expected portOperator emergencySuppliesNotPrioritized reliefSuppliesNotPrioritized defenseSuppliesNotPrioritized seriousConsequences).secondTrigger = .established ↔
        (portOperator = .established ∧ ((emergencySuppliesNotPrioritized = .established ∨ reliefSuppliesNotPrioritized = .established) ∨ defenseSuppliesNotPrioritized = .established)) ∧ seriousConsequences = .established) := by
  simp [article50, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article51 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → TriggerSingle) :=
  ⟨{ source := .inEdition ⟨"cn_05_034", "2018-12-29"⟩ 51 "1"
        "港口经营人违反有关法律、行政法规的规定，在经营活动中实施垄断行为或者不正当竞争行为的，依照有关法律、行政法规的规定承担法律责任。"
     methods := [.literal]
     conclusion := "港口经营人违反有关法律、行政法规的规定，在经营活动中实施垄断行为或者不正当竞争行为时，触发依照有关法律、行政法规的规定承担法律责任。"
     scopeNote := "只核第51条依照有关法律、行政法规的规定承担法律责任一项触发；主体为港口经营人明示入参，违反有关法律、行政法规的规定与垄断行为、不正当竞争行为合取且后两项逐项独立入参，具体责任内容依照有关法律、行政法规不在本结论内。"
     externalFacts := ["主体是否为港口经营人", "是否违反有关法律、行政法规的规定", "是否在经营活动中实施垄断行为", "是否在经营活动中实施不正当竞争行为"] },
   fun portOperator violatesOtherLaws monopolyConduct unfairCompetitionConduct =>
     ⟨portOperator.and (violatesOtherLaws.and (monopolyConduct.or unfairCompetitionConduct))⟩⟩

theorem article51_established :
    (article51.expected .established .established .established .established).firstTrigger = .established := by
  decide

theorem article51_gates :
    (article51.expected .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article51.expected .negated .negated .negated .negated).firstTrigger = .negated := by
  decide

theorem article51_characterization (portOperator : FactStatus) (violatesOtherLaws : FactStatus) (monopolyConduct : FactStatus) (unfairCompetitionConduct : FactStatus) :
    ((article51.expected portOperator violatesOtherLaws monopolyConduct unfairCompetitionConduct).firstTrigger = .established ↔
        portOperator = .established ∧ (violatesOtherLaws = .established ∧ (monopolyConduct = .established ∨ unfairCompetitionConduct = .established))) := by
  simp [article51, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article52 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → TriggerQuad) :=
  ⟨{ source := .inEdition ⟨"cn_05_034", "2018-12-29"⟩ 52 "1"
        "港口经营人违反本法第三十二条关于安全生产的规定的，由港口行政管理部门或者其他依法负有安全生产监督管理职责的部门依法给予处罚；情节严重的，由港口行政管理部门吊销港口经营许可证，并对其主要负责人依法给予处分；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "港口经营人违反本法第三十二条关于安全生产的规定时，触发依法给予处罚；情节严重的，另触发吊销港口经营许可证与对其主要负责人依法给予处分；构成犯罪的，另触发依法追究刑事责任。"
     scopeNote := "只核第52条依法给予处罚、吊销港口经营许可证、对其主要负责人依法给予处分、依法追究刑事责任四项触发，依次为第一至第四项结论；主体为港口经营人明示入参，违反本法第三十二条关于安全生产的规定为带条文限定的外部事实，情节严重只门控吊销与主要负责人处分，构成犯罪只门控刑事责任，处罚与处分的具体内容条文未定不在本结论内。"
     externalFacts := ["主体是否为港口经营人", "是否违反本法第三十二条关于安全生产的规定", "是否情节严重", "该行为是否构成犯罪"] },
   fun portOperator violatesArticle32Safety seriousCircumstances crimeConstituted =>
     ⟨portOperator.and violatesArticle32Safety, (portOperator.and violatesArticle32Safety).and seriousCircumstances, (portOperator.and violatesArticle32Safety).and seriousCircumstances, (portOperator.and violatesArticle32Safety).and crimeConstituted⟩⟩

theorem article52_established :
    (article52.expected .established .established .established .established).firstTrigger = .established ∧
      (article52.expected .established .established .established .established).secondTrigger = .established ∧
      (article52.expected .established .established .established .established).thirdTrigger = .established ∧
      (article52.expected .established .established .established .established).fourthTrigger = .established := by
  decide

theorem article52_gates :
    (article52.expected .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article52.expected .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article52.expected .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article52.expected .undetermined .undetermined .undetermined .undetermined).fourthTrigger = .undetermined ∧
      (article52.expected .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article52.expected .negated .negated .negated .negated).secondTrigger = .negated ∧
      (article52.expected .negated .negated .negated .negated).thirdTrigger = .negated ∧
      (article52.expected .negated .negated .negated .negated).fourthTrigger = .negated := by
  decide

theorem article52_characterization (portOperator : FactStatus) (violatesArticle32Safety : FactStatus) (seriousCircumstances : FactStatus) (crimeConstituted : FactStatus) :
    ((article52.expected portOperator violatesArticle32Safety seriousCircumstances crimeConstituted).firstTrigger = .established ↔
        portOperator = .established ∧ violatesArticle32Safety = .established) ∧
      ((article52.expected portOperator violatesArticle32Safety seriousCircumstances crimeConstituted).secondTrigger = .established ↔
        (portOperator = .established ∧ violatesArticle32Safety = .established) ∧ seriousCircumstances = .established) ∧
      ((article52.expected portOperator violatesArticle32Safety seriousCircumstances crimeConstituted).thirdTrigger = .established ↔
        (portOperator = .established ∧ violatesArticle32Safety = .established) ∧ seriousCircumstances = .established) ∧
      ((article52.expected portOperator violatesArticle32Safety seriousCircumstances crimeConstituted).fourthTrigger = .established ↔
        (portOperator = .established ∧ violatesArticle32Safety = .established) ∧ crimeConstituted = .established) := by
  simp [article52, factStatus_and_established_iff]

@[legal_model] def article53 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerSingle) :=
  ⟨{ source := .inEdition ⟨"cn_05_034", "2018-12-29"⟩ 53 "1"
        "船舶进出港口，未依照本法第三十四条的规定向海事管理机构报告的，由海事管理机构依照有关水上交通安全的法律、行政法规的规定处罚。"
     methods := [.literal]
     conclusion := "船舶进港或者出港未依照本法第三十四条的规定向海事管理机构报告时，触发由海事管理机构依照有关水上交通安全的法律、行政法规的规定处罚。"
     scopeNote := "只核第53条由海事管理机构依照有关水上交通安全的法律、行政法规的规定处罚一项触发；船舶进港与出港逐项独立入参并析取，未依照本法第三十四条的规定报告为带条文限定的外部事实，具体处罚内容依照有关水上交通安全的法律、行政法规不在本结论内。"
     externalFacts := ["船舶是否进港", "船舶是否出港", "是否未依照本法第三十四条的规定向海事管理机构报告"] },
   fun shipEnteringPort shipLeavingPort notReportedPerArticle34 =>
     ⟨(shipEnteringPort.or shipLeavingPort).and notReportedPerArticle34⟩⟩

theorem article53_established :
    (article53.expected .established .established .established).firstTrigger = .established := by
  decide

theorem article53_gates :
    (article53.expected .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article53.expected .negated .negated .negated).firstTrigger = .negated := by
  decide

theorem article53_characterization (shipEnteringPort : FactStatus) (shipLeavingPort : FactStatus) (notReportedPerArticle34 : FactStatus) :
    ((article53.expected shipEnteringPort shipLeavingPort notReportedPerArticle34).firstTrigger = .established ↔
        (shipEnteringPort = .established ∨ shipLeavingPort = .established) ∧ notReportedPerArticle34 = .established) := by
  simp [article53, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article55 :
    LegalModel (FactStatus → FactStatus → FactStatus → Int → TriggerFive) :=
  ⟨{ source := .inEdition ⟨"cn_05_034", "2018-12-29"⟩ 55 "1"
        "在港口水域内从事养殖、种植活动的，由海事管理机构责令限期改正；逾期不改正的，强制拆除养殖、种植设施，拆除费用由违法行为人承担；可以处一万元以下罚款。"
     methods := [.literal]
     conclusion := "在港口水域内从事养殖或者种植活动时，触发责令限期改正与可以处一万元以下罚款；逾期不改正的，另触发强制拆除养殖、种植设施且拆除费用由违法行为人承担；拟定罚款额以整数分核对，不处罚款或者不超过一万元为合规。"
     scopeNote := "只核第55条责令限期改正、强制拆除养殖与种植设施、拆除费用由违法行为人承担、可以处一万元以下罚款、拟定罚款额合规五项，依次为第一至第五项结论；养殖与种植逐项独立入参并析取，逾期不改正只门控强制拆除与费用承担，罚款触发不以逾期不改正为前提、为裁量性拟定额合规核对、零分表示不处罚款、负数拟定额保留未定。"
     externalFacts := ["是否在港口水域内从事养殖活动", "是否在港口水域内从事种植活动", "是否逾期不改正", "拟定罚款额（整数分，零分表示不处罚款）"] },
   fun aquacultureInPortWaters plantingInPortWaters overdueWithoutCorrection proposalFen =>
     ⟨aquacultureInPortWaters.or plantingInPortWaters, (aquacultureInPortWaters.or plantingInPortWaters).and overdueWithoutCorrection, (aquacultureInPortWaters.or plantingInPortWaters).and overdueWithoutCorrection, aquacultureInPortWaters.or plantingInPortWaters, optionalFineFits (aquacultureInPortWaters.or plantingInPortWaters) 1000000 proposalFen⟩⟩

theorem article55_established :
    (article55.expected .established .established .established 0).firstTrigger = .established ∧
      (article55.expected .established .established .established 0).secondTrigger = .established ∧
      (article55.expected .established .established .established 0).thirdTrigger = .established ∧
      (article55.expected .established .established .established 0).fourthTrigger = .established ∧
      (article55.expected .established .established .established 0).fifthTrigger = .established := by
  decide

theorem article55_gates :
    (article55.expected .undetermined .undetermined .undetermined 0).firstTrigger = .undetermined ∧
      (article55.expected .undetermined .undetermined .undetermined 0).secondTrigger = .undetermined ∧
      (article55.expected .undetermined .undetermined .undetermined 0).thirdTrigger = .undetermined ∧
      (article55.expected .undetermined .undetermined .undetermined 0).fourthTrigger = .undetermined ∧
      (article55.expected .undetermined .undetermined .undetermined 0).fifthTrigger = .established ∧
      (article55.expected .negated .negated .negated 0).firstTrigger = .negated ∧
      (article55.expected .negated .negated .negated 0).secondTrigger = .negated ∧
      (article55.expected .negated .negated .negated 0).thirdTrigger = .negated ∧
      (article55.expected .negated .negated .negated 0).fourthTrigger = .negated ∧
      (article55.expected .negated .negated .negated 0).fifthTrigger = .established := by
  decide

theorem article55_characterization (aquacultureInPortWaters : FactStatus) (plantingInPortWaters : FactStatus) (overdueWithoutCorrection : FactStatus) (proposalFen : Int) :
    ((article55.expected aquacultureInPortWaters plantingInPortWaters overdueWithoutCorrection proposalFen).firstTrigger = .established ↔
        aquacultureInPortWaters = .established ∨ plantingInPortWaters = .established) ∧
      ((article55.expected aquacultureInPortWaters plantingInPortWaters overdueWithoutCorrection proposalFen).secondTrigger = .established ↔
        (aquacultureInPortWaters = .established ∨ plantingInPortWaters = .established) ∧ overdueWithoutCorrection = .established) ∧
      ((article55.expected aquacultureInPortWaters plantingInPortWaters overdueWithoutCorrection proposalFen).thirdTrigger = .established ↔
        (aquacultureInPortWaters = .established ∨ plantingInPortWaters = .established) ∧ overdueWithoutCorrection = .established) ∧
      ((article55.expected aquacultureInPortWaters plantingInPortWaters overdueWithoutCorrection proposalFen).fourthTrigger = .established ↔
        aquacultureInPortWaters = .established ∨ plantingInPortWaters = .established) ∧
      ((article55.expected aquacultureInPortWaters plantingInPortWaters overdueWithoutCorrection proposalFen).fifthTrigger = .established ↔
        0 ≤ proposalFen ∧ (proposalFen = 0 ∨ ((aquacultureInPortWaters = .established ∨ plantingInPortWaters = .established) ∧ proposalFen ≤ 1000000))) := by
  simp [article55, optionalFineFits_established_iff, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article56 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Int → TriggerSeven) :=
  ⟨{ source := .inEdition ⟨"cn_05_034", "2018-12-29"⟩ 56 "1"
        "未经依法批准在港口进行可能危及港口安全的采掘、爆破等活动的，向港口水域倾倒泥土、砂石的，由港口行政管理部门责令停止违法行为，限期消除因此造成的安全隐患；逾期不消除的，强制消除，因此发生的费用由违法行为人承担；处五千元以上五万元以下罚款；依照有关水上交通安全的法律、行政法规的规定由海事管理机构处罚的，依照其规定；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "未经依法批准在港口进行可能危及港口安全的采掘或者爆破等活动，或者向港口水域倾倒泥土、砂石任一确立时，触发责令停止违法行为与限期消除因此造成的安全隐患；逾期不消除的，另触发强制消除且因此发生的费用由违法行为人承担；不属于依照有关水上交通安全的法律、行政法规的规定由海事管理机构处罚的情形时，处五千元以上五万元以下罚款、拟定罚款额以整数分核对在该区间内为合规，属于该情形时另触发依照其规定处罚；构成犯罪的，另触发依法追究刑事责任。"
     scopeNote := "只核第56条责令停止违法行为、限期消除安全隐患、强制消除、强制消除费用由违法行为人承担、五千元以上五万元以下罚款拟定额合规、依照水上交通安全规定由海事管理机构处罚、依法追究刑事责任七项，依次为第一至第七项结论；未经批准、可能危及港口安全与采掘、爆破合取，向港口水域倾倒泥土、砂石为并列独立触发情形，逾期不消除只门控强制消除与费用承担，海事管理机构处罚情形确立时本条罚款拟定额只以零分合规、未定时保留未定，负数拟定额保留未定，构成犯罪只门控刑事责任。"
     externalFacts := ["是否未经依法批准", "活动是否可能危及港口安全", "是否在港口进行采掘活动", "是否在港口进行爆破活动", "是否向港口水域倾倒泥土、砂石", "是否逾期不消除安全隐患", "是否属于依照有关水上交通安全的法律、行政法规的规定由海事管理机构处罚的情形", "该行为是否构成犯罪", "拟定罚款额（整数分，零分表示不处罚款）"] },
   fun withoutApproval mayEndangerPortSafety excavation blasting dumpingSoilSand overdueWithoutElimination maritimePenaltyApplies crimeConstituted proposalFen =>
     ⟨((withoutApproval.and (mayEndangerPortSafety.and (excavation.or blasting))).or dumpingSoilSand), ((withoutApproval.and (mayEndangerPortSafety.and (excavation.or blasting))).or dumpingSoilSand), ((withoutApproval.and (mayEndangerPortSafety.and (excavation.or blasting))).or dumpingSoilSand).and overdueWithoutElimination, ((withoutApproval.and (mayEndangerPortSafety.and (excavation.or blasting))).or dumpingSoilSand).and overdueWithoutElimination, mandatoryFineFits (((withoutApproval.and (mayEndangerPortSafety.and (excavation.or blasting))).or dumpingSoilSand).and maritimePenaltyApplies.not) 500000 5000000 proposalFen, ((withoutApproval.and (mayEndangerPortSafety.and (excavation.or blasting))).or dumpingSoilSand).and maritimePenaltyApplies, ((withoutApproval.and (mayEndangerPortSafety.and (excavation.or blasting))).or dumpingSoilSand).and crimeConstituted⟩⟩

theorem article56_established :
    (article56.expected .established .established .established .established .established .established .established .established 0).firstTrigger = .established ∧
      (article56.expected .established .established .established .established .established .established .established .established 0).secondTrigger = .established ∧
      (article56.expected .established .established .established .established .established .established .established .established 0).thirdTrigger = .established ∧
      (article56.expected .established .established .established .established .established .established .established .established 0).fourthTrigger = .established ∧
      (article56.expected .established .established .established .established .established .established .established .established 0).fifthTrigger = .established ∧
      (article56.expected .established .established .established .established .established .established .established .established 0).sixthTrigger = .established ∧
      (article56.expected .established .established .established .established .established .established .established .established 0).seventhTrigger = .established := by
  decide

theorem article56_gates :
    (article56.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined 0).firstTrigger = .undetermined ∧
      (article56.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined 0).secondTrigger = .undetermined ∧
      (article56.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined 0).thirdTrigger = .undetermined ∧
      (article56.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined 0).fourthTrigger = .undetermined ∧
      (article56.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined 0).fifthTrigger = .undetermined ∧
      (article56.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined 0).sixthTrigger = .undetermined ∧
      (article56.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined 0).seventhTrigger = .undetermined ∧
      (article56.expected .negated .negated .negated .negated .negated .negated .negated .negated 0).firstTrigger = .negated ∧
      (article56.expected .negated .negated .negated .negated .negated .negated .negated .negated 0).secondTrigger = .negated ∧
      (article56.expected .negated .negated .negated .negated .negated .negated .negated .negated 0).thirdTrigger = .negated ∧
      (article56.expected .negated .negated .negated .negated .negated .negated .negated .negated 0).fourthTrigger = .negated ∧
      (article56.expected .negated .negated .negated .negated .negated .negated .negated .negated 0).fifthTrigger = .established ∧
      (article56.expected .negated .negated .negated .negated .negated .negated .negated .negated 0).sixthTrigger = .negated ∧
      (article56.expected .negated .negated .negated .negated .negated .negated .negated .negated 0).seventhTrigger = .negated := by
  decide

theorem article56_characterization (withoutApproval : FactStatus) (mayEndangerPortSafety : FactStatus) (excavation : FactStatus) (blasting : FactStatus) (dumpingSoilSand : FactStatus) (overdueWithoutElimination : FactStatus) (maritimePenaltyApplies : FactStatus) (crimeConstituted : FactStatus) (proposalFen : Int) :
    ((article56.expected withoutApproval mayEndangerPortSafety excavation blasting dumpingSoilSand overdueWithoutElimination maritimePenaltyApplies crimeConstituted proposalFen).firstTrigger = .established ↔
        ((withoutApproval = .established ∧ (mayEndangerPortSafety = .established ∧ (excavation = .established ∨ blasting = .established))) ∨ dumpingSoilSand = .established)) ∧
      ((article56.expected withoutApproval mayEndangerPortSafety excavation blasting dumpingSoilSand overdueWithoutElimination maritimePenaltyApplies crimeConstituted proposalFen).secondTrigger = .established ↔
        ((withoutApproval = .established ∧ (mayEndangerPortSafety = .established ∧ (excavation = .established ∨ blasting = .established))) ∨ dumpingSoilSand = .established)) ∧
      ((article56.expected withoutApproval mayEndangerPortSafety excavation blasting dumpingSoilSand overdueWithoutElimination maritimePenaltyApplies crimeConstituted proposalFen).thirdTrigger = .established ↔
        ((withoutApproval = .established ∧ (mayEndangerPortSafety = .established ∧ (excavation = .established ∨ blasting = .established))) ∨ dumpingSoilSand = .established) ∧ overdueWithoutElimination = .established) ∧
      ((article56.expected withoutApproval mayEndangerPortSafety excavation blasting dumpingSoilSand overdueWithoutElimination maritimePenaltyApplies crimeConstituted proposalFen).fourthTrigger = .established ↔
        ((withoutApproval = .established ∧ (mayEndangerPortSafety = .established ∧ (excavation = .established ∨ blasting = .established))) ∨ dumpingSoilSand = .established) ∧ overdueWithoutElimination = .established) ∧
      ((article56.expected withoutApproval mayEndangerPortSafety excavation blasting dumpingSoilSand overdueWithoutElimination maritimePenaltyApplies crimeConstituted proposalFen).fifthTrigger = .established ↔
        0 ≤ proposalFen ∧ ((((withoutApproval = .established ∧ (mayEndangerPortSafety = .established ∧ (excavation = .established ∨ blasting = .established))) ∨ dumpingSoilSand = .established) ∧ maritimePenaltyApplies = .negated) ∧ (500000 ≤ proposalFen ∧ proposalFen ≤ 5000000) ∨ ((((withoutApproval = .negated ∨ (mayEndangerPortSafety = .negated ∨ (excavation = .negated ∧ blasting = .negated))) ∧ dumpingSoilSand = .negated) ∨ maritimePenaltyApplies = .established) ∧ proposalFen = 0))) ∧
      ((article56.expected withoutApproval mayEndangerPortSafety excavation blasting dumpingSoilSand overdueWithoutElimination maritimePenaltyApplies crimeConstituted proposalFen).sixthTrigger = .established ↔
        ((withoutApproval = .established ∧ (mayEndangerPortSafety = .established ∧ (excavation = .established ∨ blasting = .established))) ∨ dumpingSoilSand = .established) ∧ maritimePenaltyApplies = .established) ∧
      ((article56.expected withoutApproval mayEndangerPortSafety excavation blasting dumpingSoilSand overdueWithoutElimination maritimePenaltyApplies crimeConstituted proposalFen).seventhTrigger = .established ↔
        ((withoutApproval = .established ∧ (mayEndangerPortSafety = .established ∧ (excavation = .established ∨ blasting = .established))) ∨ dumpingSoilSand = .established) ∧ crimeConstituted = .established) := by
  simp [article56, mandatoryFineFits_established_iff, factStatus_not_established_iff, factStatus_or_negated_iff, factStatus_and_negated_iff, factStatus_not_negated_iff, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article58 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := .inEdition ⟨"cn_05_034", "2018-12-29"⟩ 58 "1"
        "行政机关违法干预港口经营人的经营自主权的，由其上级行政机关或者监察机关责令改正；向港口经营人摊派财物或者违法收取费用的，责令退回；情节严重的，对直接负责的主管人员和其他直接责任人员依法给予行政处分。"
     methods := [.literal]
     conclusion := "行政机关违法干预港口经营人的经营自主权时，触发责令改正；向港口经营人摊派财物或者违法收取费用时，触发责令退回；前述任一行为情节严重的，另触发对直接负责的主管人员和其他直接责任人员依法给予行政处分。"
     scopeNote := "只核第58条责令改正、责令退回、依法给予行政处分三项触发，依次为第一至第三项结论；违法干预经营自主权、摊派财物、违法收取费用逐项独立入参，摊派与违法收费析取门控责令退回，情节严重与三类行为析取合取门控行政处分，处分种类条文未定不在本结论内。"
     externalFacts := ["行政机关是否违法干预港口经营人的经营自主权", "是否向港口经营人摊派财物", "是否向港口经营人违法收取费用", "是否情节严重"] },
   fun illegalInterferenceWithAutonomy apportionmentToOperator illegalFeeCollection seriousCircumstances =>
     ⟨illegalInterferenceWithAutonomy, apportionmentToOperator.or illegalFeeCollection, ((illegalInterferenceWithAutonomy.or apportionmentToOperator).or illegalFeeCollection).and seriousCircumstances⟩⟩

theorem article58_established :
    (article58.expected .established .established .established .established).firstTrigger = .established ∧
      (article58.expected .established .established .established .established).secondTrigger = .established ∧
      (article58.expected .established .established .established .established).thirdTrigger = .established := by
  decide

theorem article58_gates :
    (article58.expected .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article58.expected .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article58.expected .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article58.expected .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article58.expected .negated .negated .negated .negated).secondTrigger = .negated ∧
      (article58.expected .negated .negated .negated .negated).thirdTrigger = .negated := by
  decide

theorem article58_characterization (illegalInterferenceWithAutonomy : FactStatus) (apportionmentToOperator : FactStatus) (illegalFeeCollection : FactStatus) (seriousCircumstances : FactStatus) :
    ((article58.expected illegalInterferenceWithAutonomy apportionmentToOperator illegalFeeCollection seriousCircumstances).firstTrigger = .established ↔
        illegalInterferenceWithAutonomy = .established) ∧
      ((article58.expected illegalInterferenceWithAutonomy apportionmentToOperator illegalFeeCollection seriousCircumstances).secondTrigger = .established ↔
        apportionmentToOperator = .established ∨ illegalFeeCollection = .established) ∧
      ((article58.expected illegalInterferenceWithAutonomy apportionmentToOperator illegalFeeCollection seriousCircumstances).thirdTrigger = .established ↔
        ((illegalInterferenceWithAutonomy = .established ∨ apportionmentToOperator = .established) ∨ illegalFeeCollection = .established) ∧ seriousCircumstances = .established) := by
  simp [article58, factStatus_or_established_iff, factStatus_and_established_iff]

end CnLaw.Semantics.Economic.Ports.PenaltyTriggers
