import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国基本医疗卫生与健康促进法》第98、101、102、103、104、105、106条 · 法律责任触发、罚款幅度与处置分流

2019年12月28日通过、2020年6月1日起施行本（版本键
2020-06-01），全法共110条。原文逐字核对仓库固定镜像的
逐条规范层（CnLawNational.N.Administrative.S071）。

本专题只核七条：第98条滥用职权、玩忽职守、徇私舞弊的
处分；第101条医疗信息安全与医疗质量管理等制度不健全的
责令改正、警告、一万元以上五万元以下罚款与情节严重处置；
第102条医疗卫生人员列举行为的转致行政处罚与政府举办
医疗卫生机构人员的处分；第103条药品采购投标竞标违法的
责令改正、没收违法所得、中标无效、千分之五以上千分之十
以下单位罚款、百分之五以上百分之十以下责任人员罚款与
情节严重取消二年至五年投标资格并公告；第104条骗取基本
医疗保险待遇或者基金支出的转致行政处罚；第105条扰乱
医疗卫生机构秩序等构成违反治安管理行为的治安管理处罚；
第106条刑事责任与民事责任分流。既有登记第39、40、99、
100条不重证；第102条第1款镜像引文止于冒号、列举各项
镜像未收，以明示限定外部事实入参未逐项建模；第107条
用语含义、第108、109条办法制定与第110条施行不在本
专题内，施行条款不另写本地日期比较。

并列行为、并列主体、并列处置逐项独立入参；情节严重、
中标、构成犯罪等附加事实未定时只影响依赖该事实的结论，
未定不塌陷为否定、也不污染无关结论，强三值析取中任一
分支确立时结论即确立。金额以整数分入参：区间拟定值触发
确立时须落入区间、触发否定时只以零合规，负数金额为非法
输入保留未定且不污染其他结论。多项结论依次对应各模型
结论与范围说明列明的顺序。
-/

namespace CnLaw.Semantics.Administrative.BasicHealthcare.PenaltyTriggers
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

/-- 5项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerPenta where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  thirdTrigger : FactStatus
  fourthTrigger : FactStatus
  fifthTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 6项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerHexa where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  thirdTrigger : FactStatus
  fourthTrigger : FactStatus
  fifthTrigger : FactStatus
  sixthTrigger : FactStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "三值析取确证条件，供并列行为独立入参的刻画证明"]
theorem factStatus_or_established_iff (a b : FactStatus) :
    (a.or b) = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_auxiliary "三值合取确证条件，供附加事实门控的刻画证明"]
theorem factStatus_and_established_iff (a b : FactStatus) :
    (a.and b) = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.and]

/-- 区间拟定值合规核对：触发确立时拟定值须落入区间，触发
否定时只以零合规，负数拟定值保留未定，触发未定时零或者
区间内拟定值保留未定、区间外正拟定值无论触发与否均不合规。 -/
@[legal_auxiliary "区间拟定值合规核对，供罚款幅度与取消资格年限模型共用"]
def rangeProposalFits (trigger : FactStatus) (low high proposal : Int) :
    FactStatus :=
  if proposal < 0 then .undetermined
  else match trigger with
    | .established =>
        if low ≤ proposal ∧ proposal ≤ high then .established
        else .negated
    | .negated => if proposal = 0 then .established else .negated
    | .undetermined =>
        if proposal = 0 ∨ (low ≤ proposal ∧ proposal ≤ high)
        then .undetermined else .negated

@[legal_auxiliary "区间拟定值合规确证条件，供各条刻画证明"]
theorem rangeProposalFits_established_iff (trigger : FactStatus)
    (low high proposal : Int) (hlow : 0 < low) :
    rangeProposalFits trigger low high proposal = .established ↔
      (trigger = .established ∧ low ≤ proposal ∧ proposal ≤ high) ∨
        (trigger = .negated ∧ proposal = 0) := by
  cases trigger <;> simp only [rangeProposalFits] <;> (try split) <;> (try split) <;> simp_all <;> omega

/-- 千分之五以上千分之十以下罚款拟定额（整数分）合规核对：
以整数乘法比较避免除法舍入，负数基数或者负数拟定额保留
未定，触发否定时只以零分合规。 -/
@[legal_auxiliary "千分之五至千分之十罚款拟定额合规核对，供第103条单位罚款模型使用"]
def permilleFineFits (trigger : FactStatus) (baseFen proposalFen : Int) :
    FactStatus :=
  if baseFen < 0 ∨ proposalFen < 0 then .undetermined
  else match trigger with
    | .established =>
        if 5 * baseFen ≤ 1000 * proposalFen ∧
            1000 * proposalFen ≤ 10 * baseFen then .established
        else .negated
    | .negated => if proposalFen = 0 then .established else .negated
    | .undetermined =>
        if proposalFen = 0 ∨ (5 * baseFen ≤ 1000 * proposalFen ∧
            1000 * proposalFen ≤ 10 * baseFen)
        then .undetermined else .negated

@[legal_auxiliary "千分之五至千分之十罚款拟定额合规确证条件，供第103条刻画证明"]
theorem permilleFineFits_established_iff (trigger : FactStatus)
    (baseFen proposalFen : Int) :
    permilleFineFits trigger baseFen proposalFen = .established ↔
      0 ≤ baseFen ∧
        ((trigger = .established ∧ 5 * baseFen ≤ 1000 * proposalFen ∧
            1000 * proposalFen ≤ 10 * baseFen) ∨
          (trigger = .negated ∧ proposalFen = 0)) := by
  cases trigger <;> simp only [permilleFineFits] <;> (try split) <;> (try split) <;> simp_all <;> omega

/-- 百分之五以上百分之十以下罚款拟定额（整数分）合规核对：
以整数乘法比较避免除法舍入，负数基数或者负数拟定额保留
未定，触发否定时只以零分合规。 -/
@[legal_auxiliary "百分之五至百分之十罚款拟定额合规核对，供第103条责任人员罚款模型使用"]
def percentFineFits (trigger : FactStatus) (baseFen proposalFen : Int) :
    FactStatus :=
  if baseFen < 0 ∨ proposalFen < 0 then .undetermined
  else match trigger with
    | .established =>
        if 5 * baseFen ≤ 100 * proposalFen ∧
            100 * proposalFen ≤ 10 * baseFen then .established
        else .negated
    | .negated => if proposalFen = 0 then .established else .negated
    | .undetermined =>
        if proposalFen = 0 ∨ (5 * baseFen ≤ 100 * proposalFen ∧
            100 * proposalFen ≤ 10 * baseFen)
        then .undetermined else .negated

@[legal_auxiliary "百分之五至百分之十罚款拟定额合规确证条件，供第103条刻画证明"]
theorem percentFineFits_established_iff (trigger : FactStatus)
    (baseFen proposalFen : Int) :
    percentFineFits trigger baseFen proposalFen = .established ↔
      0 ≤ baseFen ∧
        ((trigger = .established ∧ 5 * baseFen ≤ 100 * proposalFen ∧
            100 * proposalFen ≤ 10 * baseFen) ∨
          (trigger = .negated ∧ proposalFen = 0)) := by
  cases trigger <;> simp only [percentFineFits] <;> (try split) <;> (try split) <;> simp_all <;> omega


@[legal_auxiliary "区间拟定值触发未定时零或者区间内拟定值保留未定，供边界核对"]
theorem rangeProposalFits_undetermined_zero_or_in_band (low high proposal : Int) (hlow : 0 < low)
    (h : proposal = 0 ∨ (low ≤ proposal ∧ proposal ≤ high)) :
    rangeProposalFits .undetermined low high proposal = .undetermined := by
  unfold rangeProposalFits
  rw [ite_eq_right (by omega : ¬ proposal < 0), ite_eq_left h]

@[legal_auxiliary "千分比罚款负数基数或者负数拟定额保留未定，供非法输入核对"]
theorem permilleFineFits_negative_undetermined (trigger : FactStatus)
    (baseFen proposalFen : Int) (h : baseFen < 0 ∨ proposalFen < 0) :
    permilleFineFits trigger baseFen proposalFen = .undetermined := by
  unfold permilleFineFits
  rw [ite_eq_left h]

@[legal_auxiliary "百分比罚款负数基数或者负数拟定额保留未定，供非法输入核对"]
theorem percentFineFits_negative_undetermined (trigger : FactStatus)
    (baseFen proposalFen : Int) (h : baseFen < 0 ∨ proposalFen < 0) :
    percentFineFits trigger baseFen proposalFen = .undetermined := by
  unfold percentFineFits
  rw [ite_eq_left h]


@[legal_auxiliary "千分比罚款触发未定时零或者区间内拟定额保留未定，供边界核对"]
theorem permilleFineFits_undetermined_zero_or_in_band (baseFen proposalFen : Int)
    (hbase : 0 ≤ baseFen)
    (h : proposalFen = 0 ∨ (5 * baseFen ≤ 1000 * proposalFen ∧
        1000 * proposalFen ≤ 10 * baseFen)) :
    permilleFineFits .undetermined baseFen proposalFen = .undetermined := by
  unfold permilleFineFits
  rw [ite_eq_right (by omega : ¬ (baseFen < 0 ∨ proposalFen < 0)),
    ite_eq_left h]

@[legal_auxiliary "百分比罚款触发未定时零或者区间内拟定额保留未定，供边界核对"]
theorem percentFineFits_undetermined_zero_or_in_band (baseFen proposalFen : Int)
    (hbase : 0 ≤ baseFen)
    (h : proposalFen = 0 ∨ (5 * baseFen ≤ 100 * proposalFen ∧
        100 * proposalFen ≤ 10 * baseFen)) :
    percentFineFits .undetermined baseFen proposalFen = .undetermined := by
  unfold percentFineFits
  rw [ite_eq_right (by omega : ¬ (baseFen < 0 ∨ proposalFen < 0)),
    ite_eq_left h]

@[legal_model] def article98 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerSingle) :=
  ⟨{ source := .inEdition ⟨"cn_04_071", "2020-06-01"⟩ 98 "1"
        "违反本法规定，地方各级人民政府、县级以上人民政府卫生健康主管部门和其他有关部门，滥用职权、玩忽职守、徇私舞弊的，对直接负责的主管人员和其他直接责任人员依法给予处分。"
     methods := [.literal]
     conclusion := "违反本法规定，地方各级人民政府、县级以上人民政府卫生健康主管部门或者其他有关部门滥用职权、玩忽职守或者徇私舞弊时，触发对直接负责的主管人员和其他直接责任人员依法给予处分。"
     scopeNote := "只核第98条依法给予处分一项触发；地方各级人民政府、县级以上人民政府卫生健康主管部门、其他有关部门三类主体与滥用职权、玩忽职守、徇私舞弊三类行为逐项独立入参，处分种类条文未定不在本结论内。"
     externalFacts := ["是否违反本法规定", "主体是否为地方各级人民政府", "主体是否为县级以上人民政府卫生健康主管部门", "主体是否为其他有关部门", "是否滥用职权", "是否玩忽职守", "是否徇私舞弊"] },
   fun violatesThisLaw localGovernment countyHealthDepartment otherDepartment abuseOfPower neglectOfDuty favoritismFraud =>
     ⟨((violatesThisLaw.and ((localGovernment.or countyHealthDepartment).or otherDepartment)).and ((abuseOfPower.or neglectOfDuty).or favoritismFraud))⟩⟩

theorem article98_established :
    (article98.expected .established .established .established .established .established .established .established).firstTrigger = .established := by
  decide

theorem article98_gates :
    (article98.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article98.expected .negated .negated .negated .negated .negated .negated .negated).firstTrigger = .negated := by
  decide

theorem article98_characterization (violatesThisLaw : FactStatus) (localGovernment : FactStatus) (countyHealthDepartment : FactStatus) (otherDepartment : FactStatus) (abuseOfPower : FactStatus) (neglectOfDuty : FactStatus) (favoritismFraud : FactStatus) :
    ((article98.expected violatesThisLaw localGovernment countyHealthDepartment otherDepartment abuseOfPower neglectOfDuty favoritismFraud).firstTrigger = .established ↔
        ((violatesThisLaw = .established ∧ ((localGovernment = .established ∨ countyHealthDepartment = .established) ∨ otherDepartment = .established)) ∧ ((abuseOfPower = .established ∨ neglectOfDuty = .established) ∨ favoritismFraud = .established))) := by
  simp [article98, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article101 :
    LegalModel (FactStatus → FactStatus → FactStatus → Int → TriggerPenta) :=
  ⟨{ source := .inEdition ⟨"cn_04_071", "2020-06-01"⟩ 101 "1"
        "违反本法规定，医疗卫生机构等的医疗信息安全制度、保障措施不健全，导致医疗信息泄露，或者医疗质量管理和医疗技术管理制度、安全措施不健全的，由县级以上人民政府卫生健康等主管部门责令改正，给予警告，并处一万元以上五万元以下的罚款；情节严重的，可以责令停止相应执业活动，对直接负责的主管人员和其他直接责任人员依法追究法律责任。"
     methods := [.literal]
     conclusion := "医疗卫生机构等的医疗信息安全制度、保障措施不健全导致医疗信息泄露，或者医疗质量管理和医疗技术管理制度、安全措施不健全时，触发责令改正、给予警告与处一万元以上五万元以下罚款，拟定罚款额以整数分核对；情节严重时另触发可以责令停止相应执业活动与对直接负责的主管人员和其他直接责任人员依法追究法律责任。"
     scopeNote := "只核第101条责令改正、给予警告、拟定罚款额合规、可以责令停止相应执业活动、依法追究法律责任五项，依次为第一至第五项结论；两类制度不健全情形逐项独立入参，情节严重未定时只影响第四、第五项，罚款为一万元以上五万元以下区间拟定额合规核对、负数拟定额保留未定、触发未定时区间外正拟定额为不合规。"
     externalFacts := ["医疗卫生机构等的医疗信息安全制度、保障措施是否不健全并导致医疗信息泄露", "医疗卫生机构等的医疗质量管理和医疗技术管理制度、安全措施是否不健全", "是否情节严重", "拟定罚款额（整数分）"] },
   fun infoSystemUnsoundLeak qualitySystemUnsound seriousCircumstances proposalFen =>
     ⟨(infoSystemUnsoundLeak.or qualitySystemUnsound), (infoSystemUnsoundLeak.or qualitySystemUnsound), rangeProposalFits (infoSystemUnsoundLeak.or qualitySystemUnsound) 1000000 5000000 proposalFen, ((infoSystemUnsoundLeak.or qualitySystemUnsound).and seriousCircumstances), ((infoSystemUnsoundLeak.or qualitySystemUnsound).and seriousCircumstances)⟩⟩

theorem article101_established :
    (article101.expected .established .established .established 1000000).firstTrigger = .established ∧
      (article101.expected .established .established .established 1000000).secondTrigger = .established ∧
      (article101.expected .established .established .established 1000000).thirdTrigger = .established ∧
      (article101.expected .established .established .established 1000000).fourthTrigger = .established ∧
      (article101.expected .established .established .established 1000000).fifthTrigger = .established := by
  decide

theorem article101_gates :
    (article101.expected .undetermined .undetermined .undetermined 0).firstTrigger = .undetermined ∧
      (article101.expected .undetermined .undetermined .undetermined 0).secondTrigger = .undetermined ∧
      (article101.expected .undetermined .undetermined .undetermined 0).thirdTrigger = .undetermined ∧
      (article101.expected .undetermined .undetermined .undetermined 0).fourthTrigger = .undetermined ∧
      (article101.expected .undetermined .undetermined .undetermined 0).fifthTrigger = .undetermined ∧
      (article101.expected .negated .negated .negated 0).firstTrigger = .negated ∧
      (article101.expected .negated .negated .negated 0).secondTrigger = .negated ∧
      (article101.expected .negated .negated .negated 0).thirdTrigger = .established ∧
      (article101.expected .negated .negated .negated 0).fourthTrigger = .negated ∧
      (article101.expected .negated .negated .negated 0).fifthTrigger = .negated := by
  decide

theorem article101_characterization (infoSystemUnsoundLeak : FactStatus) (qualitySystemUnsound : FactStatus) (seriousCircumstances : FactStatus) (proposalFen : Int) :
    ((article101.expected infoSystemUnsoundLeak qualitySystemUnsound seriousCircumstances proposalFen).firstTrigger = .established ↔
        (infoSystemUnsoundLeak = .established ∨ qualitySystemUnsound = .established)) ∧
      ((article101.expected infoSystemUnsoundLeak qualitySystemUnsound seriousCircumstances proposalFen).secondTrigger = .established ↔
        (infoSystemUnsoundLeak = .established ∨ qualitySystemUnsound = .established)) ∧
      ((article101.expected infoSystemUnsoundLeak qualitySystemUnsound seriousCircumstances proposalFen).thirdTrigger = .established ↔
        (((infoSystemUnsoundLeak = .established ∨ qualitySystemUnsound = .established) ∧ 1000000 ≤ proposalFen ∧ proposalFen ≤ 5000000) ∨ ((infoSystemUnsoundLeak.or qualitySystemUnsound) = .negated ∧ proposalFen = 0))) ∧
      ((article101.expected infoSystemUnsoundLeak qualitySystemUnsound seriousCircumstances proposalFen).fourthTrigger = .established ↔
        ((infoSystemUnsoundLeak = .established ∨ qualitySystemUnsound = .established) ∧ seriousCircumstances = .established)) ∧
      ((article101.expected infoSystemUnsoundLeak qualitySystemUnsound seriousCircumstances proposalFen).fifthTrigger = .established ↔
        ((infoSystemUnsoundLeak = .established ∨ qualitySystemUnsound = .established) ∧ seriousCircumstances = .established)) := by
  simp [article101, factStatus_or_established_iff, factStatus_and_established_iff, rangeProposalFits_established_iff]

@[legal_model] def article102Paragraph1 :
    LegalModel (FactStatus → FactStatus → TriggerSingle) :=
  ⟨{ source := .inEdition ⟨"cn_04_071", "2020-06-01"⟩ 102 "1"
        "违反本法规定，医疗卫生人员有下列行为之一的，由县级以上人民政府卫生健康主管部门依照有关执业医师、护士管理和医疗纠纷预防处理等法律、行政法规的规定给予行政处罚："
     methods := [.literal]
     conclusion := "违反本法规定，医疗卫生人员有下列行为之一时，触发由县级以上人民政府卫生健康主管部门依照有关执业医师、护士管理和医疗纠纷预防处理等法律、行政法规的规定给予行政处罚。"
     scopeNote := "只核第102条第1款依照有关执业医师、护士管理和医疗纠纷预防处理等法律、行政法规的规定给予行政处罚一项触发；镜像引文止于冒号、列举各项镜像未收，列举行为以明示限定为本款下列行为之一的外部事实入参、未逐项建模，处罚种类与幅度由转致的法律、行政法规决定不在本结论内。"
     externalFacts := ["是否违反本法规定", "医疗卫生人员是否有第102条第1款下列行为之一所列行为"] },
   fun violatesThisLaw listedConduct =>
     ⟨(violatesThisLaw.and listedConduct)⟩⟩

theorem article102Paragraph1_established :
    (article102Paragraph1.expected .established .established).firstTrigger = .established := by
  decide

theorem article102Paragraph1_gates :
    (article102Paragraph1.expected .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article102Paragraph1.expected .negated .negated).firstTrigger = .negated := by
  decide

theorem article102Paragraph1_characterization (violatesThisLaw : FactStatus) (listedConduct : FactStatus) :
    ((article102Paragraph1.expected violatesThisLaw listedConduct).firstTrigger = .established ↔
        (violatesThisLaw = .established ∧ listedConduct = .established)) := by
  simp [article102Paragraph1, factStatus_and_established_iff]

@[legal_model] def article102Paragraph2 :
    LegalModel (FactStatus → FactStatus → TriggerSingle) :=
  ⟨{ source := .inEdition ⟨"cn_04_071", "2020-06-01"⟩ 102 "2"
        "前款规定的人员属于政府举办的医疗卫生机构中的人员的，依法给予处分。"
     methods := [.literal]
     conclusion := "前款规定的人员属于政府举办的医疗卫生机构中的人员时，触发依法给予处分。"
     scopeNote := "只核第102条第2款依法给予处分一项触发；是否为前款规定的人员与是否属于政府举办的医疗卫生机构中的人员逐项独立入参，处分种类条文未定不在本结论内。"
     externalFacts := ["是否为第102条第1款前款规定的人员", "是否属于政府举办的医疗卫生机构中的人员"] },
   fun paragraph1Person governmentRunInstitutionPerson =>
     ⟨(paragraph1Person.and governmentRunInstitutionPerson)⟩⟩

theorem article102Paragraph2_established :
    (article102Paragraph2.expected .established .established).firstTrigger = .established := by
  decide

theorem article102Paragraph2_gates :
    (article102Paragraph2.expected .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article102Paragraph2.expected .negated .negated).firstTrigger = .negated := by
  decide

theorem article102Paragraph2_characterization (paragraph1Person : FactStatus) (governmentRunInstitutionPerson : FactStatus) :
    ((article102Paragraph2.expected paragraph1Person governmentRunInstitutionPerson).firstTrigger = .established ↔
        (paragraph1Person = .established ∧ governmentRunInstitutionPerson = .established)) := by
  simp [article102Paragraph2, factStatus_and_established_iff]

@[legal_model] def article103 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Int → Int → Int → Int → TriggerHexa) :=
  ⟨{ source := .inEdition ⟨"cn_04_071", "2020-06-01"⟩ 103 "1"
        "违反本法规定，参加药品采购投标的投标人以低于成本的报价竞标，或者以欺诈、串通投标、滥用市场支配地位等方式竞标的，由县级以上人民政府医疗保障主管部门责令改正，没收违法所得；中标的，中标无效，处中标项目金额千分之五以上千分之十以下的罚款，对法定代表人、主要负责人、直接负责的主管人员和其他责任人员处对单位罚款数额百分之五以上百分之十以下的罚款；情节严重的，取消其二年至五年内参加药品采购投标的资格并予以公告。"
     methods := [.literal]
     conclusion := "参加药品采购投标的投标人以低于成本的报价竞标，或者以欺诈、串通投标、滥用市场支配地位等方式竞标时，触发责令改正与没收违法所得；中标时另触发中标无效、处中标项目金额千分之五以上千分之十以下罚款与对法定代表人、主要负责人、直接负责的主管人员和其他责任人员处对单位罚款数额百分之五以上百分之十以下罚款，拟定罚款额以整数分核对；情节严重时另触发取消二年至五年内参加药品采购投标的资格并予以公告，拟定取消年限以整数年核对。"
     scopeNote := "只核第103条责令改正与没收违法所得、中标无效、单位拟定罚款额合规、责任人员拟定罚款额合规、拟定取消资格年限合规、予以公告六项，依次为第一至第六项结论；低于成本的报价、欺诈、串通投标、滥用市场支配地位与等方式所指其他同类竞标方式逐项独立入参，中标未定时只影响第二至第四项，情节严重未定时只影响第五、第六项，中标项目金额与拟定罚款额以整数分核对、负数金额保留未定且不污染责令改正与公告，中标项目金额为零时单位拟定罚款额只以零分合规，取消资格年限为二年至五年区间拟定值合规核对。"
     externalFacts := ["参加药品采购投标的投标人是否以低于成本的报价竞标", "是否以欺诈方式竞标", "是否以串通投标方式竞标", "是否以滥用市场支配地位方式竞标", "是否以等方式所指其他同类方式竞标", "是否中标", "是否情节严重", "中标项目金额（整数分）", "对单位拟定罚款额（整数分）", "对法定代表人、主要负责人、直接负责的主管人员和其他责任人员拟定罚款额（整数分）", "拟定取消参加药品采购投标的资格年限（整数年）"] },
   fun belowCostBid fraudBid collusiveBid abuseDominanceBid otherSimilarBidMethod wonBid seriousCircumstances winningAmountFen unitProposalFen personnelProposalFen disqualificationYears =>
     ⟨((((belowCostBid.or fraudBid).or collusiveBid).or abuseDominanceBid).or otherSimilarBidMethod), (((((belowCostBid.or fraudBid).or collusiveBid).or abuseDominanceBid).or otherSimilarBidMethod).and wonBid), permilleFineFits (((((belowCostBid.or fraudBid).or collusiveBid).or abuseDominanceBid).or otherSimilarBidMethod).and wonBid) winningAmountFen unitProposalFen, percentFineFits (((((belowCostBid.or fraudBid).or collusiveBid).or abuseDominanceBid).or otherSimilarBidMethod).and wonBid) unitProposalFen personnelProposalFen, rangeProposalFits (((((belowCostBid.or fraudBid).or collusiveBid).or abuseDominanceBid).or otherSimilarBidMethod).and seriousCircumstances) 2 5 disqualificationYears, (((((belowCostBid.or fraudBid).or collusiveBid).or abuseDominanceBid).or otherSimilarBidMethod).and seriousCircumstances)⟩⟩

theorem article103_established :
    (article103.expected .established .established .established .established .established .established .established 100000000 500000 25000 2).firstTrigger = .established ∧
      (article103.expected .established .established .established .established .established .established .established 100000000 500000 25000 2).secondTrigger = .established ∧
      (article103.expected .established .established .established .established .established .established .established 100000000 500000 25000 2).thirdTrigger = .established ∧
      (article103.expected .established .established .established .established .established .established .established 100000000 500000 25000 2).fourthTrigger = .established ∧
      (article103.expected .established .established .established .established .established .established .established 100000000 500000 25000 2).fifthTrigger = .established ∧
      (article103.expected .established .established .established .established .established .established .established 100000000 500000 25000 2).sixthTrigger = .established := by
  decide

theorem article103_gates :
    (article103.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined 0 0 0 0).firstTrigger = .undetermined ∧
      (article103.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined 0 0 0 0).secondTrigger = .undetermined ∧
      (article103.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined 0 0 0 0).thirdTrigger = .undetermined ∧
      (article103.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined 0 0 0 0).fourthTrigger = .undetermined ∧
      (article103.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined 0 0 0 0).fifthTrigger = .undetermined ∧
      (article103.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined 0 0 0 0).sixthTrigger = .undetermined ∧
      (article103.expected .negated .negated .negated .negated .negated .negated .negated 0 0 0 0).firstTrigger = .negated ∧
      (article103.expected .negated .negated .negated .negated .negated .negated .negated 0 0 0 0).secondTrigger = .negated ∧
      (article103.expected .negated .negated .negated .negated .negated .negated .negated 0 0 0 0).thirdTrigger = .established ∧
      (article103.expected .negated .negated .negated .negated .negated .negated .negated 0 0 0 0).fourthTrigger = .established ∧
      (article103.expected .negated .negated .negated .negated .negated .negated .negated 0 0 0 0).fifthTrigger = .established ∧
      (article103.expected .negated .negated .negated .negated .negated .negated .negated 0 0 0 0).sixthTrigger = .negated := by
  decide

theorem article103_characterization (belowCostBid : FactStatus) (fraudBid : FactStatus) (collusiveBid : FactStatus) (abuseDominanceBid : FactStatus) (otherSimilarBidMethod : FactStatus) (wonBid : FactStatus) (seriousCircumstances : FactStatus) (winningAmountFen : Int) (unitProposalFen : Int) (personnelProposalFen : Int) (disqualificationYears : Int) :
    ((article103.expected belowCostBid fraudBid collusiveBid abuseDominanceBid otherSimilarBidMethod wonBid seriousCircumstances winningAmountFen unitProposalFen personnelProposalFen disqualificationYears).firstTrigger = .established ↔
        ((((belowCostBid = .established ∨ fraudBid = .established) ∨ collusiveBid = .established) ∨ abuseDominanceBid = .established) ∨ otherSimilarBidMethod = .established)) ∧
      ((article103.expected belowCostBid fraudBid collusiveBid abuseDominanceBid otherSimilarBidMethod wonBid seriousCircumstances winningAmountFen unitProposalFen personnelProposalFen disqualificationYears).secondTrigger = .established ↔
        (((((belowCostBid = .established ∨ fraudBid = .established) ∨ collusiveBid = .established) ∨ abuseDominanceBid = .established) ∨ otherSimilarBidMethod = .established) ∧ wonBid = .established)) ∧
      ((article103.expected belowCostBid fraudBid collusiveBid abuseDominanceBid otherSimilarBidMethod wonBid seriousCircumstances winningAmountFen unitProposalFen personnelProposalFen disqualificationYears).thirdTrigger = .established ↔
        (0 ≤ winningAmountFen ∧ (((((((belowCostBid = .established ∨ fraudBid = .established) ∨ collusiveBid = .established) ∨ abuseDominanceBid = .established) ∨ otherSimilarBidMethod = .established) ∧ wonBid = .established) ∧ 5 * winningAmountFen ≤ 1000 * unitProposalFen ∧ 1000 * unitProposalFen ≤ 10 * winningAmountFen) ∨ ((((((belowCostBid.or fraudBid).or collusiveBid).or abuseDominanceBid).or otherSimilarBidMethod).and wonBid) = .negated ∧ unitProposalFen = 0)))) ∧
      ((article103.expected belowCostBid fraudBid collusiveBid abuseDominanceBid otherSimilarBidMethod wonBid seriousCircumstances winningAmountFen unitProposalFen personnelProposalFen disqualificationYears).fourthTrigger = .established ↔
        (0 ≤ unitProposalFen ∧ (((((((belowCostBid = .established ∨ fraudBid = .established) ∨ collusiveBid = .established) ∨ abuseDominanceBid = .established) ∨ otherSimilarBidMethod = .established) ∧ wonBid = .established) ∧ 5 * unitProposalFen ≤ 100 * personnelProposalFen ∧ 100 * personnelProposalFen ≤ 10 * unitProposalFen) ∨ ((((((belowCostBid.or fraudBid).or collusiveBid).or abuseDominanceBid).or otherSimilarBidMethod).and wonBid) = .negated ∧ personnelProposalFen = 0)))) ∧
      ((article103.expected belowCostBid fraudBid collusiveBid abuseDominanceBid otherSimilarBidMethod wonBid seriousCircumstances winningAmountFen unitProposalFen personnelProposalFen disqualificationYears).fifthTrigger = .established ↔
        (((((((belowCostBid = .established ∨ fraudBid = .established) ∨ collusiveBid = .established) ∨ abuseDominanceBid = .established) ∨ otherSimilarBidMethod = .established) ∧ seriousCircumstances = .established) ∧ 2 ≤ disqualificationYears ∧ disqualificationYears ≤ 5) ∨ ((((((belowCostBid.or fraudBid).or collusiveBid).or abuseDominanceBid).or otherSimilarBidMethod).and seriousCircumstances) = .negated ∧ disqualificationYears = 0))) ∧
      ((article103.expected belowCostBid fraudBid collusiveBid abuseDominanceBid otherSimilarBidMethod wonBid seriousCircumstances winningAmountFen unitProposalFen personnelProposalFen disqualificationYears).sixthTrigger = .established ↔
        (((((belowCostBid = .established ∨ fraudBid = .established) ∨ collusiveBid = .established) ∨ abuseDominanceBid = .established) ∨ otherSimilarBidMethod = .established) ∧ seriousCircumstances = .established)) := by
  simp [article103, factStatus_or_established_iff, factStatus_and_established_iff, rangeProposalFits_established_iff, permilleFineFits_established_iff, percentFineFits_established_iff]

@[legal_model] def article104 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerSingle) :=
  ⟨{ source := .inEdition ⟨"cn_04_071", "2020-06-01"⟩ 104 "1"
        "违反本法规定，以欺诈、伪造证明材料或者其他手段骗取基本医疗保险待遇，或者基本医疗保险经办机构以及医疗机构、药品经营单位等以欺诈、伪造证明材料或者其他手段骗取基本医疗保险基金支出的，由县级以上人民政府医疗保障主管部门依照有关社会保险的法律、行政法规规定给予行政处罚。"
     methods := [.literal]
     conclusion := "以欺诈、伪造证明材料或者其他手段骗取基本医疗保险待遇，或者基本医疗保险经办机构以及医疗机构、药品经营单位等以欺诈、伪造证明材料或者其他手段骗取基本医疗保险基金支出时，触发由县级以上人民政府医疗保障主管部门依照有关社会保险的法律、行政法规规定给予行政处罚。"
     scopeNote := "只核第104条依照有关社会保险的法律、行政法规规定给予行政处罚一项触发；欺诈、伪造证明材料、其他手段逐项独立入参，骗取基本医疗保险待遇与基本医疗保险经办机构以及医疗机构、药品经营单位等骗取基本医疗保险基金支出逐项独立入参，处罚种类与幅度由转致的社会保险法律、行政法规决定不在本结论内。"
     externalFacts := ["是否以欺诈手段", "是否以伪造证明材料手段", "是否以其他手段", "是否骗取基本医疗保险待遇", "基本医疗保险经办机构以及医疗机构、药品经营单位等是否骗取基本医疗保险基金支出"] },
   fun fraudMeans forgedMaterialsMeans otherMeans obtainsMedicalInsuranceTreatment institutionObtainsFundExpenditure =>
     ⟨(((fraudMeans.or forgedMaterialsMeans).or otherMeans).and (obtainsMedicalInsuranceTreatment.or institutionObtainsFundExpenditure))⟩⟩

theorem article104_established :
    (article104.expected .established .established .established .established .established).firstTrigger = .established := by
  decide

theorem article104_gates :
    (article104.expected .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article104.expected .negated .negated .negated .negated .negated).firstTrigger = .negated := by
  decide

theorem article104_characterization (fraudMeans : FactStatus) (forgedMaterialsMeans : FactStatus) (otherMeans : FactStatus) (obtainsMedicalInsuranceTreatment : FactStatus) (institutionObtainsFundExpenditure : FactStatus) :
    ((article104.expected fraudMeans forgedMaterialsMeans otherMeans obtainsMedicalInsuranceTreatment institutionObtainsFundExpenditure).firstTrigger = .established ↔
        (((fraudMeans = .established ∨ forgedMaterialsMeans = .established) ∨ otherMeans = .established) ∧ (obtainsMedicalInsuranceTreatment = .established ∨ institutionObtainsFundExpenditure = .established))) := by
  simp [article104, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article105 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerSingle) :=
  ⟨{ source := .inEdition ⟨"cn_04_071", "2020-06-01"⟩ 105 "1"
        "违反本法规定，扰乱医疗卫生机构执业场所秩序，威胁、危害医疗卫生人员人身安全，侵犯医疗卫生人员人格尊严，非法收集、使用、加工、传输公民个人健康信息，非法买卖、提供或者公开公民个人健康信息等，构成违反治安管理行为的，依法给予治安管理处罚。"
     methods := [.literal]
     conclusion := "扰乱医疗卫生机构执业场所秩序，威胁、危害医疗卫生人员人身安全，侵犯医疗卫生人员人格尊严，非法收集、使用、加工、传输公民个人健康信息，非法买卖、提供或者公开公民个人健康信息等，构成违反治安管理行为时，触发依法给予治安管理处罚。"
     scopeNote := "只核第105条依法给予治安管理处罚一项触发；扰乱秩序、威胁人身安全、危害人身安全、侵犯人格尊严、非法收集、使用、加工、传输、买卖、提供、公开公民个人健康信息与等所指其他同类行为逐项独立入参，构成违反治安管理行为为独立门控、未定时保留未定，治安管理处罚种类与幅度不在本结论内。"
     externalFacts := ["是否扰乱医疗卫生机构执业场所秩序", "是否威胁医疗卫生人员人身安全", "是否危害医疗卫生人员人身安全", "是否侵犯医疗卫生人员人格尊严", "是否非法收集公民个人健康信息", "是否非法使用公民个人健康信息", "是否非法加工公民个人健康信息", "是否非法传输公民个人健康信息", "是否非法买卖公民个人健康信息", "是否非法提供公民个人健康信息", "是否非法公开公民个人健康信息", "是否有等所指其他同类行为", "是否构成违反治安管理行为"] },
   fun disturbsOrder threatensPersonalSafety endangersPersonalSafety infringesDignity illegallyCollectsHealthInfo illegallyUsesHealthInfo illegallyProcessesHealthInfo illegallyTransmitsHealthInfo illegallyTradesHealthInfo illegallyProvidesHealthInfo illegallyPublishesHealthInfo otherSimilarConduct constitutesPublicSecurityViolation =>
     ⟨((((((((((((disturbsOrder.or threatensPersonalSafety).or endangersPersonalSafety).or infringesDignity).or illegallyCollectsHealthInfo).or illegallyUsesHealthInfo).or illegallyProcessesHealthInfo).or illegallyTransmitsHealthInfo).or illegallyTradesHealthInfo).or illegallyProvidesHealthInfo).or illegallyPublishesHealthInfo).or otherSimilarConduct).and constitutesPublicSecurityViolation)⟩⟩

theorem article105_established :
    (article105.expected .established .established .established .established .established .established .established .established .established .established .established .established .established).firstTrigger = .established := by
  decide

theorem article105_gates :
    (article105.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article105.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated).firstTrigger = .negated := by
  decide

theorem article105_characterization (disturbsOrder : FactStatus) (threatensPersonalSafety : FactStatus) (endangersPersonalSafety : FactStatus) (infringesDignity : FactStatus) (illegallyCollectsHealthInfo : FactStatus) (illegallyUsesHealthInfo : FactStatus) (illegallyProcessesHealthInfo : FactStatus) (illegallyTransmitsHealthInfo : FactStatus) (illegallyTradesHealthInfo : FactStatus) (illegallyProvidesHealthInfo : FactStatus) (illegallyPublishesHealthInfo : FactStatus) (otherSimilarConduct : FactStatus) (constitutesPublicSecurityViolation : FactStatus) :
    ((article105.expected disturbsOrder threatensPersonalSafety endangersPersonalSafety infringesDignity illegallyCollectsHealthInfo illegallyUsesHealthInfo illegallyProcessesHealthInfo illegallyTransmitsHealthInfo illegallyTradesHealthInfo illegallyProvidesHealthInfo illegallyPublishesHealthInfo otherSimilarConduct constitutesPublicSecurityViolation).firstTrigger = .established ↔
        ((((((((((((disturbsOrder = .established ∨ threatensPersonalSafety = .established) ∨ endangersPersonalSafety = .established) ∨ infringesDignity = .established) ∨ illegallyCollectsHealthInfo = .established) ∨ illegallyUsesHealthInfo = .established) ∨ illegallyProcessesHealthInfo = .established) ∨ illegallyTransmitsHealthInfo = .established) ∨ illegallyTradesHealthInfo = .established) ∨ illegallyProvidesHealthInfo = .established) ∨ illegallyPublishesHealthInfo = .established) ∨ otherSimilarConduct = .established) ∧ constitutesPublicSecurityViolation = .established)) := by
  simp [article105, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article106 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := .inEdition ⟨"cn_04_071", "2020-06-01"⟩ 106 "1"
        "违反本法规定，构成犯罪的，依法追究刑事责任；造成人身、财产损害的，依法承担民事责任。"
     methods := [.literal]
     conclusion := "违反本法规定构成犯罪时触发依法追究刑事责任；造成人身或者财产损害时触发依法承担民事责任。"
     scopeNote := "只核第106条依法追究刑事责任、依法承担民事责任两项，依次为第一、第二项结论；构成犯罪、造成人身损害、造成财产损害逐项独立入参，未定时只影响依赖该事实的一项。"
     externalFacts := ["违反本法规定是否构成犯罪", "是否造成人身损害", "是否造成财产损害"] },
   fun constitutesCrime personalDamage propertyDamage =>
     ⟨constitutesCrime, (personalDamage.or propertyDamage)⟩⟩

theorem article106_established :
    (article106.expected .established .established .established).firstTrigger = .established ∧
      (article106.expected .established .established .established).secondTrigger = .established := by
  decide

theorem article106_gates :
    (article106.expected .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article106.expected .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article106.expected .negated .negated .negated).firstTrigger = .negated ∧
      (article106.expected .negated .negated .negated).secondTrigger = .negated := by
  decide

theorem article106_characterization (constitutesCrime : FactStatus) (personalDamage : FactStatus) (propertyDamage : FactStatus) :
    ((article106.expected constitutesCrime personalDamage propertyDamage).firstTrigger = .established ↔
        constitutesCrime = .established) ∧
      ((article106.expected constitutesCrime personalDamage propertyDamage).secondTrigger = .established ↔
        (personalDamage = .established ∨ propertyDamage = .established)) := by
  simp [article106, factStatus_or_established_iff]

end CnLaw.Semantics.Administrative.BasicHealthcare.PenaltyTriggers
