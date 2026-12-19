import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国矿山安全法》第40至48条 · 罚则、救济与刑事责任触发

2009年8月27日修正本（版本键2009-08-27，与既有
MineSafety 模块一致），全法共50条。原文逐字核对
仓库固定镜像的逐条规范层（CnLawNational.N.Social.S008）；
镜像将列举项与分句分字段存放的条文，引文按各字段
拼合的完整原文核对，待语料修复后复核。

本专题只核九条：第40条五类列举行为的责令改正、
可以并处罚款、情节严重提请停产整顿与主管人员和
直接责任人员行政处分；第41条矿长不具备安全专业
知识、特种作业人员未取得操作资格证书上岗的责令
限期改正、逾期提请责令停产与配备合格人员后恢复
生产；第42条安全设施设计未经批准擅自施工的责令
停止施工与拒不执行提请吊销采矿许可证和营业执照；
第43条安全设施未经验收或者验收不合格擅自投入
生产的责令停止生产、处以罚款与拒不停止提请吊销
两证；第44条不具备安全生产条件强行开采的责令
限期改进与逾期提请停产整顿或者吊销两证；第45条
行政处罚复议、起诉与强制执行；第46条违章指挥、
强令冒险作业因而发生重大伤亡事故的刑事责任；
第47条对事故隐患不采取措施因而发生重大伤亡事故
的刑事责任；第48条矿山安全监督人员和安全管理
人员滥用职权、玩忽职守、徇私舞弊的刑事责任与
行政处分。

既有登记第7、8、12、24、26、27、29、36、37、39条
不重证。第49条实施条例与实施办法授权、第50条
施行不在本专题内，施行条款不另写本地日期比较。

第40条可以并处罚款与第43条处以罚款均未规定
罚款数额，只核处罚触发不编造金额区间。并列行为、
并列主体、并列处置逐项独立入参；情节严重、逾期、
拒不执行、构成犯罪等附加事实未定时只影响依赖该
事实的结论，强三值析取中任一分支确立时结论即
确立，不把未定当作否定。第48条构成犯罪未定时
刑事责任与行政处分两项均保留未定，不塌陷为任一
确定结论。十五日、六十日期间以明示限定起算点的
外部事实入参，期间计算细则不在结论内。多项结论
依次对应各模型结论与范围说明列明的顺序。
-/

namespace CnLaw.Semantics.Social.MineSafety.PenaltyTriggers
open CnLaw CnLaw.Organization

/-- 两项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerPair where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 三项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerTriple where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  thirdTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 四项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerQuad where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  thirdTrigger : FactStatus
  fourthTrigger : FactStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "三值析取确证条件，供并列行为独立入参的刻画证明"]
theorem factStatus_or_established_iff (a b : FactStatus) :
    (a.or b) = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_auxiliary "三值合取确证条件，供附加事实门控的刻画证明"]
theorem factStatus_and_established_iff (a b : FactStatus) :
    (a.and b) = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.and]

@[legal_auxiliary "三值否定确证条件，供构成犯罪与不构成犯罪分流的刻画证明"]
theorem factStatus_not_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> simp [FactStatus.not]


@[legal_model] def article40 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerQuad) :=
  ⟨{ source := .inEdition ⟨"cn_06_008", "2009-08-27"⟩ 40 "1"
        "违反本法规定，有下列行为之一的，由劳动行政主管部门责令改正，可以并处罚款；情节严重的，提请县级以上人民政府决定责令停产整顿；对主管人员和直接责任人员由其所在单位或者上级主管机关给予行政处分：（一）未对职工进行安全教育、培训，分配职工上岗作业的；（二）使用不符合国家安全标准或者行业安全标准的设备、器材、防护用品、安全检测仪器的；（三）未按照规定提取或者使用安全技术措施专项费用的；（四）拒绝矿山安全监督人员现场检查或者在被检查时隐瞒事故隐患、不如实反映情况的；（五）未按照规定及时、如实报告矿山事故的。"
     methods := [.literal]
     conclusion := "矿山企业有第40条列举五类行为之一时，劳动行政主管部门触发责令改正、可以并处罚款，并触发对主管人员和直接责任人员由其所在单位或者上级主管机关给予行政处分；情节严重另触发提请县级以上人民政府决定责令停产整顿。"
     scopeNote := "只核第40条责令改正、可以并处罚款、提请责令停产整顿、主管人员和直接责任人员行政处分四项触发，依次为第一至第四项结论；五类列举行为逐项独立入参，其中第一项未培训与分配上岗为合取、第三项未提取与未使用为析取、第四项拒绝检查与隐瞒隐患与不如实反映为析取，罚款数额本条未规定不在本结论内，情节严重未定不污染其余三项触发。"
     externalFacts := ["矿山企业是否未对职工进行安全教育、培训",
       "矿山企业是否分配职工上岗作业",
       "矿山企业是否使用不符合国家安全标准或者行业安全标准的设备、器材、防护用品、安全检测仪器",
       "矿山企业是否未按照规定提取安全技术措施专项费用",
       "矿山企业是否未按照规定使用安全技术措施专项费用",
       "矿山企业是否拒绝矿山安全监督人员现场检查",
       "矿山企业是否在被检查时隐瞒事故隐患",
       "矿山企业是否在被检查时不如实反映情况",
       "矿山企业是否未按照规定及时、如实报告矿山事故",
       "是否情节严重"] },
   fun noTraining assignedOnDuty nonstandardEquipment noFundExtraction noFundUse refuseInspection concealHazard untruthfulReport lateOrUntruthfulAccidentReport seriousCircumstances =>
     ⟨(((((noTraining.and assignedOnDuty).or nonstandardEquipment).or (noFundExtraction.or noFundUse)).or ((refuseInspection.or concealHazard).or untruthfulReport)).or lateOrUntruthfulAccidentReport), (((((noTraining.and assignedOnDuty).or nonstandardEquipment).or (noFundExtraction.or noFundUse)).or ((refuseInspection.or concealHazard).or untruthfulReport)).or lateOrUntruthfulAccidentReport), ((((((noTraining.and assignedOnDuty).or nonstandardEquipment).or (noFundExtraction.or noFundUse)).or ((refuseInspection.or concealHazard).or untruthfulReport)).or lateOrUntruthfulAccidentReport).and seriousCircumstances), (((((noTraining.and assignedOnDuty).or nonstandardEquipment).or (noFundExtraction.or noFundUse)).or ((refuseInspection.or concealHazard).or untruthfulReport)).or lateOrUntruthfulAccidentReport)⟩⟩

theorem article40_established :
    (article40.expected .established .established .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article40.expected .established .established .established .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article40.expected .established .established .established .established .established .established .established .established .established .established).thirdTrigger = .established ∧
      (article40.expected .established .established .established .established .established .established .established .established .established .established).fourthTrigger = .established := by
  decide

theorem article40_gates :
    (article40.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article40.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article40.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article40.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).fourthTrigger = .undetermined ∧
      (article40.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article40.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated).secondTrigger = .negated ∧
      (article40.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated).thirdTrigger = .negated ∧
      (article40.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated).fourthTrigger = .negated := by
  decide

theorem article40_characterization (noTraining : FactStatus) (assignedOnDuty : FactStatus) (nonstandardEquipment : FactStatus) (noFundExtraction : FactStatus) (noFundUse : FactStatus) (refuseInspection : FactStatus) (concealHazard : FactStatus) (untruthfulReport : FactStatus) (lateOrUntruthfulAccidentReport : FactStatus) (seriousCircumstances : FactStatus) :
    ((article40.expected noTraining assignedOnDuty nonstandardEquipment noFundExtraction noFundUse refuseInspection concealHazard untruthfulReport lateOrUntruthfulAccidentReport seriousCircumstances).firstTrigger = .established ↔
        (((((noTraining = .established ∧ assignedOnDuty = .established) ∨ nonstandardEquipment = .established) ∨ (noFundExtraction = .established ∨ noFundUse = .established)) ∨ ((refuseInspection = .established ∨ concealHazard = .established) ∨ untruthfulReport = .established)) ∨ lateOrUntruthfulAccidentReport = .established)) ∧
      ((article40.expected noTraining assignedOnDuty nonstandardEquipment noFundExtraction noFundUse refuseInspection concealHazard untruthfulReport lateOrUntruthfulAccidentReport seriousCircumstances).secondTrigger = .established ↔
        (((((noTraining = .established ∧ assignedOnDuty = .established) ∨ nonstandardEquipment = .established) ∨ (noFundExtraction = .established ∨ noFundUse = .established)) ∨ ((refuseInspection = .established ∨ concealHazard = .established) ∨ untruthfulReport = .established)) ∨ lateOrUntruthfulAccidentReport = .established)) ∧
      ((article40.expected noTraining assignedOnDuty nonstandardEquipment noFundExtraction noFundUse refuseInspection concealHazard untruthfulReport lateOrUntruthfulAccidentReport seriousCircumstances).thirdTrigger = .established ↔
        ((((((noTraining = .established ∧ assignedOnDuty = .established) ∨ nonstandardEquipment = .established) ∨ (noFundExtraction = .established ∨ noFundUse = .established)) ∨ ((refuseInspection = .established ∨ concealHazard = .established) ∨ untruthfulReport = .established)) ∨ lateOrUntruthfulAccidentReport = .established) ∧ seriousCircumstances = .established)) ∧
      ((article40.expected noTraining assignedOnDuty nonstandardEquipment noFundExtraction noFundUse refuseInspection concealHazard untruthfulReport lateOrUntruthfulAccidentReport seriousCircumstances).fourthTrigger = .established ↔
        (((((noTraining = .established ∧ assignedOnDuty = .established) ∨ nonstandardEquipment = .established) ∨ (noFundExtraction = .established ∨ noFundUse = .established)) ∨ ((refuseInspection = .established ∨ concealHazard = .established) ∨ untruthfulReport = .established)) ∨ lateOrUntruthfulAccidentReport = .established)) := by
  simp [article40, factStatus_or_established_iff, factStatus_and_established_iff]


@[legal_model] def article41 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := .inEdition ⟨"cn_06_008", "2009-08-27"⟩ 41 "1"
        "矿长不具备安全专业知识的，安全生产的特种作业人员未取得操作资格证书上岗作业的，由劳动行政主管部门责令限期改正；逾期不改正的，提请县级以上人民政府决定责令停产，调整配备合格人员后，方可恢复生产。"
     methods := [.literal]
     conclusion := "矿长不具备安全专业知识，或者安全生产的特种作业人员未取得操作资格证书上岗作业任一确立时，劳动行政主管部门触发责令限期改正；逾期不改正另触发提请县级以上人民政府决定责令停产，责令停产后调整配备合格人员触发方可恢复生产。"
     scopeNote := "只核第41条责令限期改正、提请决定责令停产、恢复生产三项触发，依次为第一至第三项结论；矿长与特种作业人员两类情形逐项独立入参，恢复生产入参明示限定为责令停产后调整配备合格人员，期限长短不在本结论内。"
     externalFacts := ["矿长是否不具备安全专业知识",
       "安全生产的特种作业人员是否未取得操作资格证书上岗作业",
       "是否逾期不改正",
       "责令停产后是否调整配备合格人员"] },
   fun directorUnqualified uncertifiedSpecialWorker overdueNotCorrected qualifiedStaffAfterShutdown =>
     ⟨(directorUnqualified.or uncertifiedSpecialWorker), ((directorUnqualified.or uncertifiedSpecialWorker).and overdueNotCorrected), qualifiedStaffAfterShutdown⟩⟩

theorem article41_established :
    (article41.expected .established .established .established .established).firstTrigger = .established ∧
      (article41.expected .established .established .established .established).secondTrigger = .established ∧
      (article41.expected .established .established .established .established).thirdTrigger = .established := by
  decide

theorem article41_gates :
    (article41.expected .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article41.expected .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article41.expected .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article41.expected .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article41.expected .negated .negated .negated .negated).secondTrigger = .negated ∧
      (article41.expected .negated .negated .negated .negated).thirdTrigger = .negated := by
  decide

theorem article41_characterization (directorUnqualified : FactStatus) (uncertifiedSpecialWorker : FactStatus) (overdueNotCorrected : FactStatus) (qualifiedStaffAfterShutdown : FactStatus) :
    ((article41.expected directorUnqualified uncertifiedSpecialWorker overdueNotCorrected qualifiedStaffAfterShutdown).firstTrigger = .established ↔
        (directorUnqualified = .established ∨ uncertifiedSpecialWorker = .established)) ∧
      ((article41.expected directorUnqualified uncertifiedSpecialWorker overdueNotCorrected qualifiedStaffAfterShutdown).secondTrigger = .established ↔
        ((directorUnqualified = .established ∨ uncertifiedSpecialWorker = .established) ∧ overdueNotCorrected = .established)) ∧
      ((article41.expected directorUnqualified uncertifiedSpecialWorker overdueNotCorrected qualifiedStaffAfterShutdown).thirdTrigger = .established ↔
        qualifiedStaffAfterShutdown = .established) := by
  simp [article41, factStatus_or_established_iff, factStatus_and_established_iff]


@[legal_model] def article42 :
    LegalModel (FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := .inEdition ⟨"cn_06_008", "2009-08-27"⟩ 42 "1"
        "矿山建设工程安全设施的设计未经批准擅自施工的，由管理矿山企业的主管部门责令停止施工；拒不执行的，由管理矿山企业的主管部门提请县级以上人民政府决定由有关主管部门吊销其采矿许可证和营业执照。"
     methods := [.literal]
     conclusion := "矿山建设工程安全设施的设计未经批准擅自施工时，管理矿山企业的主管部门触发责令停止施工；拒不执行另触发提请县级以上人民政府决定由有关主管部门吊销其采矿许可证和营业执照。"
     scopeNote := "只核第42条责令停止施工与提请决定吊销采矿许可证和营业执照两项触发，依次为第一、第二项结论；擅自施工入参明示限定为安全设施设计未经批准。"
     externalFacts := ["矿山建设工程安全设施的设计是否未经批准擅自施工",
       "是否拒不执行责令停止施工"] },
   fun unapprovedDesignConstruction refuseToExecute =>
     ⟨unapprovedDesignConstruction, (unapprovedDesignConstruction.and refuseToExecute)⟩⟩

theorem article42_established :
    (article42.expected .established .established).firstTrigger = .established ∧
      (article42.expected .established .established).secondTrigger = .established := by
  decide

theorem article42_gates :
    (article42.expected .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article42.expected .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article42.expected .negated .negated).firstTrigger = .negated ∧
      (article42.expected .negated .negated).secondTrigger = .negated := by
  decide

theorem article42_characterization (unapprovedDesignConstruction : FactStatus) (refuseToExecute : FactStatus) :
    ((article42.expected unapprovedDesignConstruction refuseToExecute).firstTrigger = .established ↔
        unapprovedDesignConstruction = .established) ∧
      ((article42.expected unapprovedDesignConstruction refuseToExecute).secondTrigger = .established ↔
        (unapprovedDesignConstruction = .established ∧ refuseToExecute = .established)) := by
  simp [article42, factStatus_and_established_iff]


@[legal_model] def article43 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := .inEdition ⟨"cn_06_008", "2009-08-27"⟩ 43 "1"
        "矿山建设工程的安全设施未经验收或者验收不合格擅自投入生产的，由劳动行政主管部门会同管理矿山企业的主管部门责令停止生产，并由劳动行政主管部门处以罚款；拒不停止生产的，由劳动行政主管部门提请县级以上人民政府决定由有关主管部门吊销其采矿许可证和营业执照。"
     methods := [.literal]
     conclusion := "矿山建设工程的安全设施未经验收或者验收不合格而擅自投入生产时，触发责令停止生产与劳动行政主管部门处以罚款；拒不停止生产另触发提请县级以上人民政府决定由有关主管部门吊销其采矿许可证和营业执照。"
     scopeNote := "只核第43条责令停止生产、处以罚款、提请决定吊销采矿许可证和营业执照三项触发，依次为第一至第三项结论；未经验收与验收不合格逐项独立入参并与擅自投入生产合取，罚款数额本条未规定不在本结论内。"
     externalFacts := ["矿山建设工程的安全设施是否未经验收",
       "矿山建设工程的安全设施是否验收不合格",
       "是否擅自投入生产",
       "是否拒不停止生产"] },
   fun facilitiesNotAccepted acceptanceFailed unauthorizedProduction refuseToStopProduction =>
     ⟨((facilitiesNotAccepted.or acceptanceFailed).and unauthorizedProduction), ((facilitiesNotAccepted.or acceptanceFailed).and unauthorizedProduction), (((facilitiesNotAccepted.or acceptanceFailed).and unauthorizedProduction).and refuseToStopProduction)⟩⟩

theorem article43_established :
    (article43.expected .established .established .established .established).firstTrigger = .established ∧
      (article43.expected .established .established .established .established).secondTrigger = .established ∧
      (article43.expected .established .established .established .established).thirdTrigger = .established := by
  decide

theorem article43_gates :
    (article43.expected .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article43.expected .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article43.expected .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article43.expected .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article43.expected .negated .negated .negated .negated).secondTrigger = .negated ∧
      (article43.expected .negated .negated .negated .negated).thirdTrigger = .negated := by
  decide

theorem article43_characterization (facilitiesNotAccepted : FactStatus) (acceptanceFailed : FactStatus) (unauthorizedProduction : FactStatus) (refuseToStopProduction : FactStatus) :
    ((article43.expected facilitiesNotAccepted acceptanceFailed unauthorizedProduction refuseToStopProduction).firstTrigger = .established ↔
        ((facilitiesNotAccepted = .established ∨ acceptanceFailed = .established) ∧ unauthorizedProduction = .established)) ∧
      ((article43.expected facilitiesNotAccepted acceptanceFailed unauthorizedProduction refuseToStopProduction).secondTrigger = .established ↔
        ((facilitiesNotAccepted = .established ∨ acceptanceFailed = .established) ∧ unauthorizedProduction = .established)) ∧
      ((article43.expected facilitiesNotAccepted acceptanceFailed unauthorizedProduction refuseToStopProduction).thirdTrigger = .established ↔
        (((facilitiesNotAccepted = .established ∨ acceptanceFailed = .established) ∧ unauthorizedProduction = .established) ∧ refuseToStopProduction = .established)) := by
  simp [article43, factStatus_or_established_iff, factStatus_and_established_iff]


@[legal_model] def article44 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := .inEdition ⟨"cn_06_008", "2009-08-27"⟩ 44 "1"
        "已经投入生产的矿山企业，不具备安全生产条件而强行开采的，由劳动行政主管部门会同管理矿山企业的主管部门责令限期改进；逾期仍不具备安全生产条件的，由劳动行政主管部门提请县级以上人民政府决定责令停产整顿或者由有关主管部门吊销其采矿许可证和营业执照。"
     methods := [.literal]
     conclusion := "已经投入生产的矿山企业不具备安全生产条件而强行开采时，触发责令限期改进；逾期仍不具备安全生产条件另触发提请县级以上人民政府决定责令停产整顿，或者提请由有关主管部门吊销其采矿许可证和营业执照。"
     scopeNote := "只核第44条责令限期改进、提请决定责令停产整顿、提请吊销采矿许可证和营业执照三项触发，依次为第一至第三项结论；已经投入生产、不具备安全生产条件、强行开采逐项独立入参并合取，第二、第三项为条文以或者并列的两种提请处置，实际选择不在本结论内。"
     externalFacts := ["矿山企业是否已经投入生产",
       "矿山企业是否不具备安全生产条件",
       "矿山企业是否强行开采",
       "是否逾期仍不具备安全生产条件"] },
   fun alreadyInProduction lacksSafetyConditions forcedMining overdueStillLacksConditions =>
     ⟨((alreadyInProduction.and lacksSafetyConditions).and forcedMining), (((alreadyInProduction.and lacksSafetyConditions).and forcedMining).and overdueStillLacksConditions), (((alreadyInProduction.and lacksSafetyConditions).and forcedMining).and overdueStillLacksConditions)⟩⟩

theorem article44_established :
    (article44.expected .established .established .established .established).firstTrigger = .established ∧
      (article44.expected .established .established .established .established).secondTrigger = .established ∧
      (article44.expected .established .established .established .established).thirdTrigger = .established := by
  decide

theorem article44_gates :
    (article44.expected .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article44.expected .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article44.expected .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article44.expected .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article44.expected .negated .negated .negated .negated).secondTrigger = .negated ∧
      (article44.expected .negated .negated .negated .negated).thirdTrigger = .negated := by
  decide

theorem article44_characterization (alreadyInProduction : FactStatus) (lacksSafetyConditions : FactStatus) (forcedMining : FactStatus) (overdueStillLacksConditions : FactStatus) :
    ((article44.expected alreadyInProduction lacksSafetyConditions forcedMining overdueStillLacksConditions).firstTrigger = .established ↔
        ((alreadyInProduction = .established ∧ lacksSafetyConditions = .established) ∧ forcedMining = .established)) ∧
      ((article44.expected alreadyInProduction lacksSafetyConditions forcedMining overdueStillLacksConditions).secondTrigger = .established ↔
        (((alreadyInProduction = .established ∧ lacksSafetyConditions = .established) ∧ forcedMining = .established) ∧ overdueStillLacksConditions = .established)) ∧
      ((article44.expected alreadyInProduction lacksSafetyConditions forcedMining overdueStillLacksConditions).thirdTrigger = .established ↔
        (((alreadyInProduction = .established ∧ lacksSafetyConditions = .established) ∧ forcedMining = .established) ∧ overdueStillLacksConditions = .established)) := by
  simp [article44, factStatus_and_established_iff]


@[legal_model] def article45Paragraph1 :
    LegalModel (FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := .inEdition ⟨"cn_06_008", "2009-08-27"⟩ 45 "1"
        "当事人对行政处罚决定不服的，可以在接到处罚决定通知之日起十五日内向作出处罚决定的机关的上一级机关申请复议；当事人也可以在接到处罚决定通知之日起十五日内直接向人民法院起诉。"
     methods := [.literal]
     conclusion := "当事人对行政处罚决定不服，且在接到处罚决定通知之日起十五日内时，既触发向作出处罚决定的机关的上一级机关申请复议，也触发直接向人民法院起诉。"
     scopeNote := "只核第45条第1款申请复议与直接起诉两项救济触发，依次为第一、第二项结论；十五日期间以明示限定起算点的外部事实入参，期间计算细则不在本结论内。"
     externalFacts := ["当事人是否对行政处罚决定不服",
       "是否在接到处罚决定通知之日起十五日内"] },
   fun dissatisfiedWithPenalty within15DaysOfNotice =>
     ⟨(dissatisfiedWithPenalty.and within15DaysOfNotice), (dissatisfiedWithPenalty.and within15DaysOfNotice)⟩⟩

theorem article45Paragraph1_established :
    (article45Paragraph1.expected .established .established).firstTrigger = .established ∧
      (article45Paragraph1.expected .established .established).secondTrigger = .established := by
  decide

theorem article45Paragraph1_gates :
    (article45Paragraph1.expected .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article45Paragraph1.expected .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article45Paragraph1.expected .negated .negated).firstTrigger = .negated ∧
      (article45Paragraph1.expected .negated .negated).secondTrigger = .negated := by
  decide

theorem article45Paragraph1_characterization (dissatisfiedWithPenalty : FactStatus) (within15DaysOfNotice : FactStatus) :
    ((article45Paragraph1.expected dissatisfiedWithPenalty within15DaysOfNotice).firstTrigger = .established ↔
        (dissatisfiedWithPenalty = .established ∧ within15DaysOfNotice = .established)) ∧
      ((article45Paragraph1.expected dissatisfiedWithPenalty within15DaysOfNotice).secondTrigger = .established ↔
        (dissatisfiedWithPenalty = .established ∧ within15DaysOfNotice = .established)) := by
  simp [article45Paragraph1, factStatus_and_established_iff]


@[legal_model] def article45Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := .inEdition ⟨"cn_06_008", "2009-08-27"⟩ 45 "2"
        "复议机关应当在接到复议申请之日起六十日内作出复议决定。当事人对复议决定不服的，可以在接到复议决定之日起十五日内向人民法院起诉。复议机关逾期不作出复议决定的，当事人可以在复议期满之日起十五日内向人民法院起诉。"
     methods := [.literal]
     conclusion := "复议机关接到复议申请触发应当在接到复议申请之日起六十日内作出复议决定；当事人对复议决定不服且在接到复议决定之日起十五日内触发向人民法院起诉；复议机关逾期不作出复议决定且当事人在复议期满之日起十五日内另触发向人民法院起诉。"
     scopeNote := "只核第45条第2款六十日内作出复议决定、对复议决定不服起诉、复议逾期起诉三项触发，依次为第一至第三项结论；六十日与两个十五日期间均以明示限定起算点的外部事实入参，期间计算细则不在本结论内。"
     externalFacts := ["复议机关是否接到复议申请",
       "当事人是否对复议决定不服",
       "是否在接到复议决定之日起十五日内",
       "复议机关是否逾期不作出复议决定",
       "是否在复议期满之日起十五日内"] },
   fun reviewApplicationReceived dissatisfiedWithReviewDecision within15DaysOfReviewDecision reviewOverdueNoDecision within15DaysAfterReviewExpiry =>
     ⟨reviewApplicationReceived, (dissatisfiedWithReviewDecision.and within15DaysOfReviewDecision), (reviewOverdueNoDecision.and within15DaysAfterReviewExpiry)⟩⟩

theorem article45Paragraph2_established :
    (article45Paragraph2.expected .established .established .established .established .established).firstTrigger = .established ∧
      (article45Paragraph2.expected .established .established .established .established .established).secondTrigger = .established ∧
      (article45Paragraph2.expected .established .established .established .established .established).thirdTrigger = .established := by
  decide

theorem article45Paragraph2_gates :
    (article45Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article45Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article45Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article45Paragraph2.expected .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article45Paragraph2.expected .negated .negated .negated .negated .negated).secondTrigger = .negated ∧
      (article45Paragraph2.expected .negated .negated .negated .negated .negated).thirdTrigger = .negated := by
  decide

theorem article45Paragraph2_characterization (reviewApplicationReceived : FactStatus) (dissatisfiedWithReviewDecision : FactStatus) (within15DaysOfReviewDecision : FactStatus) (reviewOverdueNoDecision : FactStatus) (within15DaysAfterReviewExpiry : FactStatus) :
    ((article45Paragraph2.expected reviewApplicationReceived dissatisfiedWithReviewDecision within15DaysOfReviewDecision reviewOverdueNoDecision within15DaysAfterReviewExpiry).firstTrigger = .established ↔
        reviewApplicationReceived = .established) ∧
      ((article45Paragraph2.expected reviewApplicationReceived dissatisfiedWithReviewDecision within15DaysOfReviewDecision reviewOverdueNoDecision within15DaysAfterReviewExpiry).secondTrigger = .established ↔
        (dissatisfiedWithReviewDecision = .established ∧ within15DaysOfReviewDecision = .established)) ∧
      ((article45Paragraph2.expected reviewApplicationReceived dissatisfiedWithReviewDecision within15DaysOfReviewDecision reviewOverdueNoDecision within15DaysAfterReviewExpiry).thirdTrigger = .established ↔
        (reviewOverdueNoDecision = .established ∧ within15DaysAfterReviewExpiry = .established)) := by
  simp [article45Paragraph2, factStatus_and_established_iff]


@[legal_model] def article45Paragraph3 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_008", "2009-08-27"⟩ 45 "3"
        "当事人逾期不申请复议也不向人民法院起诉、又不履行处罚决定的，作出处罚决定的机关可以申请人民法院强制执行。"
     methods := [.literal]
     conclusion := "当事人逾期不申请复议、逾期不向人民法院起诉且不履行处罚决定三者均确立时，作出处罚决定的机关触发可以申请人民法院强制执行。"
     scopeNote := "只核第45条第3款申请人民法院强制执行触发；逾期不申请复议、逾期不向人民法院起诉、不履行处罚决定逐项独立入参并合取，任一未确立时不编码为不得申请，只保留未满足本款合取条件。"
     externalFacts := ["当事人是否逾期不申请复议",
       "当事人是否逾期不向人民法院起诉",
       "当事人是否不履行处罚决定"] },
   fun overdueNoReviewApplication overdueNoCourtAction penaltyDecisionNotPerformed =>
     ((overdueNoReviewApplication.and overdueNoCourtAction).and penaltyDecisionNotPerformed)⟩

theorem article45Paragraph3_established :
    (article45Paragraph3.expected .established .established .established) = .established := by
  decide

theorem article45Paragraph3_gates :
    (article45Paragraph3.expected .undetermined .undetermined .undetermined) = .undetermined ∧
      (article45Paragraph3.expected .negated .negated .negated) = .negated := by
  decide

theorem article45Paragraph3_characterization (overdueNoReviewApplication : FactStatus) (overdueNoCourtAction : FactStatus) (penaltyDecisionNotPerformed : FactStatus) :
    ((article45Paragraph3.expected overdueNoReviewApplication overdueNoCourtAction penaltyDecisionNotPerformed) = .established ↔
        ((overdueNoReviewApplication = .established ∧ overdueNoCourtAction = .established) ∧ penaltyDecisionNotPerformed = .established)) := by
  simp [article45Paragraph3, factStatus_and_established_iff]


@[legal_model] def article46 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_008", "2009-08-27"⟩ 46 "1"
        "矿山企业主管人员违章指挥、强令工人冒险作业，因而发生重大伤亡事故的，依照刑法有关规定追究刑事责任。"
     methods := [.literal]
     conclusion := "矿山企业主管人员违章指挥或者强令工人冒险作业，因而发生重大伤亡事故时，触发依照刑法有关规定追究刑事责任。"
     scopeNote := "只核第46条刑事责任触发；违章指挥与强令工人冒险作业逐项独立入参，事故入参明示限定为因而发生的重大伤亡事故，刑法具体罪名与刑罚不在本结论内。"
     externalFacts := ["矿山企业主管人员是否违章指挥",
       "矿山企业主管人员是否强令工人冒险作业",
       "是否因而发生重大伤亡事故"] },
   fun illegalCommand forcedRiskyWork majorCasualtyAccidentCaused =>
     ((illegalCommand.or forcedRiskyWork).and majorCasualtyAccidentCaused)⟩

theorem article46_established :
    (article46.expected .established .established .established) = .established := by
  decide

theorem article46_gates :
    (article46.expected .undetermined .undetermined .undetermined) = .undetermined ∧
      (article46.expected .negated .negated .negated) = .negated := by
  decide

theorem article46_characterization (illegalCommand : FactStatus) (forcedRiskyWork : FactStatus) (majorCasualtyAccidentCaused : FactStatus) :
    ((article46.expected illegalCommand forcedRiskyWork majorCasualtyAccidentCaused) = .established ↔
        ((illegalCommand = .established ∨ forcedRiskyWork = .established) ∧ majorCasualtyAccidentCaused = .established)) := by
  simp [article46, factStatus_or_established_iff, factStatus_and_established_iff]


@[legal_model] def article47 :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_008", "2009-08-27"⟩ 47 "1"
        "矿山企业主管人员对矿山事故隐患不采取措施，因而发生重大伤亡事故的，依照刑法有关规定追究刑事责任。"
     methods := [.literal]
     conclusion := "矿山企业主管人员对矿山事故隐患不采取措施，因而发生重大伤亡事故时，触发依照刑法有关规定追究刑事责任。"
     scopeNote := "只核第47条刑事责任触发；事故入参明示限定为因而发生的重大伤亡事故，刑法具体罪名与刑罚不在本结论内。"
     externalFacts := ["矿山企业主管人员是否对矿山事故隐患不采取措施",
       "是否因而发生重大伤亡事故"] },
   fun noMeasuresForHazard majorCasualtyAccidentCaused =>
     (noMeasuresForHazard.and majorCasualtyAccidentCaused)⟩

theorem article47_established :
    (article47.expected .established .established) = .established := by
  decide

theorem article47_gates :
    (article47.expected .undetermined .undetermined) = .undetermined ∧
      (article47.expected .negated .negated) = .negated := by
  decide

theorem article47_characterization (noMeasuresForHazard : FactStatus) (majorCasualtyAccidentCaused : FactStatus) :
    ((article47.expected noMeasuresForHazard majorCasualtyAccidentCaused) = .established ↔
        (noMeasuresForHazard = .established ∧ majorCasualtyAccidentCaused = .established)) := by
  simp [article47, factStatus_and_established_iff]


@[legal_model] def article48 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := .inEdition ⟨"cn_06_008", "2009-08-27"⟩ 48 "1"
        "矿山安全监督人员和安全管理人员滥用职权、玩忽职守、徇私舞弊，构成犯罪的，依法追究刑事责任；不构成犯罪的，给予行政处分。"
     methods := [.literal]
     conclusion := "矿山安全监督人员或者安全管理人员滥用职权、玩忽职守或者徇私舞弊任一确立时，构成犯罪触发依法追究刑事责任，不构成犯罪触发给予行政处分；构成犯罪未定时两项均保留未定。"
     scopeNote := "只核第48条刑事责任与行政处分两项触发，依次为第一、第二项结论；矿山安全监督人员与安全管理人员两类主体、滥用职权与玩忽职守与徇私舞弊三类行为逐项独立入参，构成犯罪以三态入参，确立时刑事、否定即不构成犯罪时行政处分、未定时两项均未定。"
     externalFacts := ["矿山安全监督人员是否滥用职权",
       "矿山安全监督人员是否玩忽职守",
       "矿山安全监督人员是否徇私舞弊",
       "安全管理人员是否滥用职权",
       "安全管理人员是否玩忽职守",
       "安全管理人员是否徇私舞弊",
       "是否构成犯罪"] },
   fun supervisorAbuseOfPower supervisorNeglectOfDuty supervisorFavouritism safetyManagerAbuseOfPower safetyManagerNeglectOfDuty safetyManagerFavouritism crimeConstituted =>
     ⟨((((((supervisorAbuseOfPower.or supervisorNeglectOfDuty).or supervisorFavouritism).or safetyManagerAbuseOfPower).or safetyManagerNeglectOfDuty).or safetyManagerFavouritism).and crimeConstituted), ((((((supervisorAbuseOfPower.or supervisorNeglectOfDuty).or supervisorFavouritism).or safetyManagerAbuseOfPower).or safetyManagerNeglectOfDuty).or safetyManagerFavouritism).and crimeConstituted.not)⟩⟩

theorem article48_established :
    (article48.expected .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article48.expected .established .established .established .established .established .established .negated).secondTrigger = .established ∧
      (article48.expected .established .established .established .established .established .established .undetermined).firstTrigger = .undetermined ∧
      (article48.expected .established .established .established .established .established .established .undetermined).secondTrigger = .undetermined := by
  decide

theorem article48_gates :
    (article48.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article48.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article48.expected .negated .negated .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article48.expected .negated .negated .negated .negated .negated .negated .negated).secondTrigger = .negated := by
  decide

theorem article48_characterization (supervisorAbuseOfPower : FactStatus) (supervisorNeglectOfDuty : FactStatus) (supervisorFavouritism : FactStatus) (safetyManagerAbuseOfPower : FactStatus) (safetyManagerNeglectOfDuty : FactStatus) (safetyManagerFavouritism : FactStatus) (crimeConstituted : FactStatus) :
    ((article48.expected supervisorAbuseOfPower supervisorNeglectOfDuty supervisorFavouritism safetyManagerAbuseOfPower safetyManagerNeglectOfDuty safetyManagerFavouritism crimeConstituted).firstTrigger = .established ↔
        ((((((supervisorAbuseOfPower = .established ∨ supervisorNeglectOfDuty = .established) ∨ supervisorFavouritism = .established) ∨ safetyManagerAbuseOfPower = .established) ∨ safetyManagerNeglectOfDuty = .established) ∨ safetyManagerFavouritism = .established) ∧ crimeConstituted = .established)) ∧
      ((article48.expected supervisorAbuseOfPower supervisorNeglectOfDuty supervisorFavouritism safetyManagerAbuseOfPower safetyManagerNeglectOfDuty safetyManagerFavouritism crimeConstituted).secondTrigger = .established ↔
        ((((((supervisorAbuseOfPower = .established ∨ supervisorNeglectOfDuty = .established) ∨ supervisorFavouritism = .established) ∨ safetyManagerAbuseOfPower = .established) ∨ safetyManagerNeglectOfDuty = .established) ∨ safetyManagerFavouritism = .established) ∧ crimeConstituted = .negated)) := by
  simp [article48, factStatus_or_established_iff, factStatus_and_established_iff, factStatus_not_established_iff]


end CnLaw.Semantics.Social.MineSafety.PenaltyTriggers
