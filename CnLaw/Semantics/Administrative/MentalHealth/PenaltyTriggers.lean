import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国精神卫生法》第72、73、77、78、79、80、81、82条 · 法律责任触发、罚款幅度与处置分流

2012年10月26日通过、2018年4月27日修正本（版本键
2018-04-27），全法共85条。原文逐字核对仓库固定镜像的
逐条规范层（CnLawNational.N.Administrative.S059）。

本专题只核八条：第72条卫生行政部门和其他有关部门未
履行职责或者滥用职权等行为的责令改正、通报批评与处分
分档；第73条不符合条件医疗机构擅自从事精神障碍诊断、
治疗的责令停止、警告、五千元以上一万元以下罚款、没收
违法所得、处分与吊销执业证书；第77条违反第四条第三款
的赔偿责任与单位人员处分；第78条列举情形造成损害的
赔偿责任；第79条监护人拒绝住院等情形的民事责任；
第80条治安管理处罚两款；第81条刑事责任；第82条依法
提起诉讼。既有登记第25、27至44、74、75、76、83条不
重证；第78条镜像引文止于冒号、列举各项镜像未收，以
明示限定外部事实入参未逐项引用原文；第83条用语含义、
第84条军队办法与第85条施行不在本专题内，施行条款不
另写本地日期比较。

并列行为、并列主体、并列处置逐项独立入参；造成严重
后果、有违法所得、构成犯罪等附加事实未定时只影响依赖
该事实的结论，未定不塌陷为否定、也不污染无关结论，
强三值析取中任一分支确立时结论即确立。金额以整数分
入参：区间拟定值触发确立时须落入区间、触发否定时只以
零合规，负数金额为非法输入保留未定且不污染其他结论。
多项结论依次对应各模型结论与范围说明列明的顺序。
-/

namespace CnLaw.Semantics.Administrative.MentalHealth.PenaltyTriggers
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

/-- 4项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerQuad where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  thirdTrigger : FactStatus
  fourthTrigger : FactStatus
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
@[legal_auxiliary "区间拟定值合规核对，供罚款幅度模型使用"]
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

@[legal_auxiliary "区间拟定值触发未定时零或者区间内拟定值保留未定，供边界核对"]
theorem rangeProposalFits_undetermined_zero_or_in_band (low high proposal : Int) (hlow : 0 < low)
    (h : proposal = 0 ∨ (low ≤ proposal ∧ proposal ≤ high)) :
    rangeProposalFits .undetermined low high proposal = .undetermined := by
  unfold rangeProposalFits
  rw [ite_eq_right (by omega : ¬ proposal < 0), ite_eq_left h]

@[legal_model] def article72 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerQuad) :=
  ⟨{ source := .inEdition ⟨"cn_04_059", "2018-04-27"⟩ 72 "1"
        "县级以上人民政府卫生行政部门和其他有关部门未依照本法规定履行精神卫生工作职责，或者滥用职权、玩忽职守、徇私舞弊的，由本级人民政府或者上一级人民政府有关部门责令改正，通报批评，对直接负责的主管人员和其他直接责任人员依法给予警告、记过或者记大过的处分；造成严重后果的，给予降级、撤职或者开除的处分。"
     methods := [.literal]
     conclusion := "县级以上人民政府卫生行政部门或者其他有关部门未依照本法规定履行精神卫生工作职责，或者滥用职权、玩忽职守或者徇私舞弊时，触发责令改正、通报批评与对直接负责的主管人员和其他直接责任人员依法给予警告、记过或者记大过的处分；造成严重后果时另触发给予降级、撤职或者开除的处分。"
     scopeNote := "只核第72条责令改正、通报批评、警告记过或者记大过处分、降级撤职或者开除处分四项，依次为第一至第四项结论；卫生行政部门与其他有关部门两类主体，未履行职责、滥用职权、玩忽职守、徇私舞弊四类行为逐项独立入参，造成严重后果未定时只影响第四项。"
     externalFacts := ["主体是否为县级以上人民政府卫生行政部门", "主体是否为其他有关部门", "是否未依照本法规定履行精神卫生工作职责", "是否滥用职权", "是否玩忽职守", "是否徇私舞弊", "是否造成严重后果"] },
   fun healthDepartment otherDepartment failsToPerformDuties abuseOfPower neglectOfDuty favoritismFraud seriousConsequences =>
     ⟨((healthDepartment.or otherDepartment).and (((failsToPerformDuties.or abuseOfPower).or neglectOfDuty).or favoritismFraud)), ((healthDepartment.or otherDepartment).and (((failsToPerformDuties.or abuseOfPower).or neglectOfDuty).or favoritismFraud)), ((healthDepartment.or otherDepartment).and (((failsToPerformDuties.or abuseOfPower).or neglectOfDuty).or favoritismFraud)), (((healthDepartment.or otherDepartment).and (((failsToPerformDuties.or abuseOfPower).or neglectOfDuty).or favoritismFraud)).and seriousConsequences)⟩⟩

theorem article72_established :
    (article72.expected .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article72.expected .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article72.expected .established .established .established .established .established .established .established).thirdTrigger = .established ∧
      (article72.expected .established .established .established .established .established .established .established).fourthTrigger = .established := by
  decide

theorem article72_gates :
    (article72.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article72.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article72.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article72.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).fourthTrigger = .undetermined ∧
      (article72.expected .negated .negated .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article72.expected .negated .negated .negated .negated .negated .negated .negated).secondTrigger = .negated ∧
      (article72.expected .negated .negated .negated .negated .negated .negated .negated).thirdTrigger = .negated ∧
      (article72.expected .negated .negated .negated .negated .negated .negated .negated).fourthTrigger = .negated := by
  decide

theorem article72_characterization (healthDepartment : FactStatus) (otherDepartment : FactStatus) (failsToPerformDuties : FactStatus) (abuseOfPower : FactStatus) (neglectOfDuty : FactStatus) (favoritismFraud : FactStatus) (seriousConsequences : FactStatus) :
    ((article72.expected healthDepartment otherDepartment failsToPerformDuties abuseOfPower neglectOfDuty favoritismFraud seriousConsequences).firstTrigger = .established ↔
        ((healthDepartment = .established ∨ otherDepartment = .established) ∧ (((failsToPerformDuties = .established ∨ abuseOfPower = .established) ∨ neglectOfDuty = .established) ∨ favoritismFraud = .established))) ∧
      ((article72.expected healthDepartment otherDepartment failsToPerformDuties abuseOfPower neglectOfDuty favoritismFraud seriousConsequences).secondTrigger = .established ↔
        ((healthDepartment = .established ∨ otherDepartment = .established) ∧ (((failsToPerformDuties = .established ∨ abuseOfPower = .established) ∨ neglectOfDuty = .established) ∨ favoritismFraud = .established))) ∧
      ((article72.expected healthDepartment otherDepartment failsToPerformDuties abuseOfPower neglectOfDuty favoritismFraud seriousConsequences).thirdTrigger = .established ↔
        ((healthDepartment = .established ∨ otherDepartment = .established) ∧ (((failsToPerformDuties = .established ∨ abuseOfPower = .established) ∨ neglectOfDuty = .established) ∨ favoritismFraud = .established))) ∧
      ((article72.expected healthDepartment otherDepartment failsToPerformDuties abuseOfPower neglectOfDuty favoritismFraud seriousConsequences).fourthTrigger = .established ↔
        (((healthDepartment = .established ∨ otherDepartment = .established) ∧ (((failsToPerformDuties = .established ∨ abuseOfPower = .established) ∨ neglectOfDuty = .established) ∨ favoritismFraud = .established)) ∧ seriousConsequences = .established)) := by
  simp [article72, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article73 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Int → TriggerHexa) :=
  ⟨{ source := .inEdition ⟨"cn_04_059", "2018-04-27"⟩ 73 "1"
        "不符合本法规定条件的医疗机构擅自从事精神障碍诊断、治疗的，由县级以上人民政府卫生行政部门责令停止相关诊疗活动，给予警告，并处五千元以上一万元以下罚款，有违法所得的，没收违法所得；对直接负责的主管人员和其他直接责任人员依法给予或者责令给予降低岗位等级或者撤职、开除的处分；对有关医务人员，吊销其执业证书。"
     methods := [.literal]
     conclusion := "不符合本法规定条件的医疗机构擅自从事精神障碍诊断或者治疗时，触发责令停止相关诊疗活动、给予警告与处五千元以上一万元以下罚款，拟定罚款额以整数分核对；有违法所得时另触发没收违法所得；并触发对直接负责的主管人员和其他直接责任人员依法给予或者责令给予降低岗位等级或者撤职、开除的处分，与对有关医务人员吊销其执业证书。"
     scopeNote := "只核第73条责令停止相关诊疗活动、给予警告、拟定罚款额合规、没收违法所得、降低岗位等级或者撤职开除处分、吊销有关医务人员执业证书六项，依次为第一至第六项结论；擅自从事诊断与擅自从事治疗逐项独立入参，有违法所得未定时只影响第四项，罚款为五千元以上一万元以下区间拟定额合规核对、负数拟定额保留未定且不污染其他结论。"
     externalFacts := ["医疗机构是否不符合本法规定条件", "是否擅自从事精神障碍诊断", "是否擅自从事精神障碍治疗", "是否有违法所得", "拟定罚款额（整数分）"] },
   fun noncompliantInstitution unauthorizedDiagnosis unauthorizedTreatment hasIllegalGains proposalFen =>
     ⟨(noncompliantInstitution.and (unauthorizedDiagnosis.or unauthorizedTreatment)), (noncompliantInstitution.and (unauthorizedDiagnosis.or unauthorizedTreatment)), rangeProposalFits (noncompliantInstitution.and (unauthorizedDiagnosis.or unauthorizedTreatment)) 500000 1000000 proposalFen, ((noncompliantInstitution.and (unauthorizedDiagnosis.or unauthorizedTreatment)).and hasIllegalGains), (noncompliantInstitution.and (unauthorizedDiagnosis.or unauthorizedTreatment)), (noncompliantInstitution.and (unauthorizedDiagnosis.or unauthorizedTreatment))⟩⟩

theorem article73_established :
    (article73.expected .established .established .established .established 500000).firstTrigger = .established ∧
      (article73.expected .established .established .established .established 500000).secondTrigger = .established ∧
      (article73.expected .established .established .established .established 500000).thirdTrigger = .established ∧
      (article73.expected .established .established .established .established 500000).fourthTrigger = .established ∧
      (article73.expected .established .established .established .established 500000).fifthTrigger = .established ∧
      (article73.expected .established .established .established .established 500000).sixthTrigger = .established := by
  decide

theorem article73_gates :
    (article73.expected .undetermined .undetermined .undetermined .undetermined 0).firstTrigger = .undetermined ∧
      (article73.expected .undetermined .undetermined .undetermined .undetermined 0).secondTrigger = .undetermined ∧
      (article73.expected .undetermined .undetermined .undetermined .undetermined 0).thirdTrigger = .undetermined ∧
      (article73.expected .undetermined .undetermined .undetermined .undetermined 0).fourthTrigger = .undetermined ∧
      (article73.expected .undetermined .undetermined .undetermined .undetermined 0).fifthTrigger = .undetermined ∧
      (article73.expected .undetermined .undetermined .undetermined .undetermined 0).sixthTrigger = .undetermined ∧
      (article73.expected .negated .negated .negated .negated 0).firstTrigger = .negated ∧
      (article73.expected .negated .negated .negated .negated 0).secondTrigger = .negated ∧
      (article73.expected .negated .negated .negated .negated 0).thirdTrigger = .established ∧
      (article73.expected .negated .negated .negated .negated 0).fourthTrigger = .negated ∧
      (article73.expected .negated .negated .negated .negated 0).fifthTrigger = .negated ∧
      (article73.expected .negated .negated .negated .negated 0).sixthTrigger = .negated := by
  decide

theorem article73_characterization (noncompliantInstitution : FactStatus) (unauthorizedDiagnosis : FactStatus) (unauthorizedTreatment : FactStatus) (hasIllegalGains : FactStatus) (proposalFen : Int) :
    ((article73.expected noncompliantInstitution unauthorizedDiagnosis unauthorizedTreatment hasIllegalGains proposalFen).firstTrigger = .established ↔
        (noncompliantInstitution = .established ∧ (unauthorizedDiagnosis = .established ∨ unauthorizedTreatment = .established))) ∧
      ((article73.expected noncompliantInstitution unauthorizedDiagnosis unauthorizedTreatment hasIllegalGains proposalFen).secondTrigger = .established ↔
        (noncompliantInstitution = .established ∧ (unauthorizedDiagnosis = .established ∨ unauthorizedTreatment = .established))) ∧
      ((article73.expected noncompliantInstitution unauthorizedDiagnosis unauthorizedTreatment hasIllegalGains proposalFen).thirdTrigger = .established ↔
        (((noncompliantInstitution = .established ∧ (unauthorizedDiagnosis = .established ∨ unauthorizedTreatment = .established)) ∧ 500000 ≤ proposalFen ∧ proposalFen ≤ 1000000) ∨ ((noncompliantInstitution.and (unauthorizedDiagnosis.or unauthorizedTreatment)) = .negated ∧ proposalFen = 0))) ∧
      ((article73.expected noncompliantInstitution unauthorizedDiagnosis unauthorizedTreatment hasIllegalGains proposalFen).fourthTrigger = .established ↔
        ((noncompliantInstitution = .established ∧ (unauthorizedDiagnosis = .established ∨ unauthorizedTreatment = .established)) ∧ hasIllegalGains = .established)) ∧
      ((article73.expected noncompliantInstitution unauthorizedDiagnosis unauthorizedTreatment hasIllegalGains proposalFen).fifthTrigger = .established ↔
        (noncompliantInstitution = .established ∧ (unauthorizedDiagnosis = .established ∨ unauthorizedTreatment = .established))) ∧
      ((article73.expected noncompliantInstitution unauthorizedDiagnosis unauthorizedTreatment hasIllegalGains proposalFen).sixthTrigger = .established ↔
        (noncompliantInstitution = .established ∧ (unauthorizedDiagnosis = .established ∨ unauthorizedTreatment = .established))) := by
  simp [article73, factStatus_or_established_iff, factStatus_and_established_iff, rangeProposalFits_established_iff]

@[legal_model] def article77 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := .inEdition ⟨"cn_04_059", "2018-04-27"⟩ 77 "1"
        "有关单位和个人违反本法第四条第三款规定，给精神障碍患者造成损害的，依法承担赔偿责任；对单位直接负责的主管人员和其他直接责任人员，还应当依法给予处分。"
     methods := [.literal]
     conclusion := "有关单位或者个人违反本法第四条第三款规定，给精神障碍患者造成损害时，触发依法承担赔偿责任；行为主体为单位时另触发对单位直接负责的主管人员和其他直接责任人员依法给予处分。"
     scopeNote := "只核第77条依法承担赔偿责任、依法给予处分两项，依次为第一、第二项结论；单位与个人两类主体逐项独立入参，第二项只对单位主体触发，个人主体时不触发单位人员处分，主体未定时第二项保留未定。"
     externalFacts := ["主体是否为有关单位", "主体是否为个人", "是否违反本法第四条第三款规定", "是否给精神障碍患者造成损害"] },
   fun isUnit isIndividual violatesArticle4Paragraph3 causesDamageToPatient =>
     ⟨(((isUnit.or isIndividual).and violatesArticle4Paragraph3).and causesDamageToPatient), ((isUnit.and violatesArticle4Paragraph3).and causesDamageToPatient)⟩⟩

theorem article77_established :
    (article77.expected .established .established .established .established).firstTrigger = .established ∧
      (article77.expected .established .established .established .established).secondTrigger = .established := by
  decide

theorem article77_gates :
    (article77.expected .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article77.expected .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article77.expected .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article77.expected .negated .negated .negated .negated).secondTrigger = .negated := by
  decide

theorem article77_characterization (isUnit : FactStatus) (isIndividual : FactStatus) (violatesArticle4Paragraph3 : FactStatus) (causesDamageToPatient : FactStatus) :
    ((article77.expected isUnit isIndividual violatesArticle4Paragraph3 causesDamageToPatient).firstTrigger = .established ↔
        (((isUnit = .established ∨ isIndividual = .established) ∧ violatesArticle4Paragraph3 = .established) ∧ causesDamageToPatient = .established)) ∧
      ((article77.expected isUnit isIndividual violatesArticle4Paragraph3 causesDamageToPatient).secondTrigger = .established ↔
        ((isUnit = .established ∧ violatesArticle4Paragraph3 = .established) ∧ causesDamageToPatient = .established)) := by
  simp [article77, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article78 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerSingle) :=
  ⟨{ source := .inEdition ⟨"cn_04_059", "2018-04-27"⟩ 78 "1"
        "违反本法规定，有下列情形之一，给精神障碍患者或者其他公民造成人身、财产或者其他损害的，依法承担赔偿责任："
     methods := [.literal]
     conclusion := "违反本法规定，有第78条下列情形之一，给精神障碍患者或者其他公民造成人身、财产或者其他损害时，触发依法承担赔偿责任。"
     scopeNote := "只核第78条依法承担赔偿责任一项触发；镜像引文止于冒号、列举各项镜像未收，五类情形以明示限定为本条下列情形的外部事实逐项独立入参、未逐项引用原文，受害对象与人身、财产、其他损害逐项独立入参，赔偿数额条文未定不在本结论内。"
     externalFacts := ["是否违反本法规定", "是否有第78条第（一）项将非精神障碍患者故意作为精神障碍患者送入医疗机构治疗的情形", "是否有第78条第（二）项精神障碍患者的监护人遗弃患者或者不履行监护职责的其他情形", "是否有第78条第（三）项歧视、侮辱、虐待精神障碍患者侵害患者人格尊严、人身安全的情形", "是否有第78条第（四）项非法限制精神障碍患者人身自由的情形", "是否有第78条第（五）项其他侵害精神障碍患者合法权益的情形", "是否给精神障碍患者造成损害", "是否给其他公民造成损害", "是否造成人身损害", "是否造成财产损害", "是否造成其他损害"] },
   fun violatesThisLaw sendsNonPatientForTreatment guardianAbandonsOrNeglects discriminatesInsultsAbuses illegallyRestrictsPersonalFreedom otherInfringementOfRights damageToPatient damageToOtherCitizen personalDamage propertyDamage otherDamage =>
     ⟨(((violatesThisLaw.and ((((sendsNonPatientForTreatment.or guardianAbandonsOrNeglects).or discriminatesInsultsAbuses).or illegallyRestrictsPersonalFreedom).or otherInfringementOfRights)).and (damageToPatient.or damageToOtherCitizen)).and ((personalDamage.or propertyDamage).or otherDamage))⟩⟩

theorem article78_established :
    (article78.expected .established .established .established .established .established .established .established .established .established .established .established).firstTrigger = .established := by
  decide

theorem article78_gates :
    (article78.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article78.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated).firstTrigger = .negated := by
  decide

theorem article78_characterization (violatesThisLaw : FactStatus) (sendsNonPatientForTreatment : FactStatus) (guardianAbandonsOrNeglects : FactStatus) (discriminatesInsultsAbuses : FactStatus) (illegallyRestrictsPersonalFreedom : FactStatus) (otherInfringementOfRights : FactStatus) (damageToPatient : FactStatus) (damageToOtherCitizen : FactStatus) (personalDamage : FactStatus) (propertyDamage : FactStatus) (otherDamage : FactStatus) :
    ((article78.expected violatesThisLaw sendsNonPatientForTreatment guardianAbandonsOrNeglects discriminatesInsultsAbuses illegallyRestrictsPersonalFreedom otherInfringementOfRights damageToPatient damageToOtherCitizen personalDamage propertyDamage otherDamage).firstTrigger = .established ↔
        (((violatesThisLaw = .established ∧ ((((sendsNonPatientForTreatment = .established ∨ guardianAbandonsOrNeglects = .established) ∨ discriminatesInsultsAbuses = .established) ∨ illegallyRestrictsPersonalFreedom = .established) ∨ otherInfringementOfRights = .established)) ∧ (damageToPatient = .established ∨ damageToOtherCitizen = .established)) ∧ ((personalDamage = .established ∨ propertyDamage = .established) ∨ otherDamage = .established))) := by
  simp [article78, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article79 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerSingle) :=
  ⟨{ source := .inEdition ⟨"cn_04_059", "2018-04-27"⟩ 79 "1"
        "医疗机构出具的诊断结论表明精神障碍患者应当住院治疗而其监护人拒绝，致使患者造成他人人身、财产损害的，或者患者有其他造成他人人身、财产损害情形的，其监护人依法承担民事责任。"
     methods := [.literal]
     conclusion := "医疗机构出具的诊断结论表明精神障碍患者应当住院治疗而其监护人拒绝，致使患者造成他人人身或者财产损害，或者患者有其他造成他人人身或者财产损害情形时，触发其监护人依法承担民事责任。"
     scopeNote := "只核第79条监护人依法承担民事责任一项触发；诊断结论表明应当住院治疗、监护人拒绝、患者造成他人人身损害、患者造成他人财产损害与其他造成他人人身、财产损害情形逐项独立入参，两条并列路径任一确立时结论即确立，未定不污染已确立的另一路径。"
     externalFacts := ["医疗机构出具的诊断结论是否表明精神障碍患者应当住院治疗", "监护人是否拒绝", "是否致使患者造成他人人身损害", "是否致使患者造成他人财产损害", "患者是否有其他造成他人人身损害情形", "患者是否有其他造成他人财产损害情形"] },
   fun diagnosisIndicatesInpatient guardianRefuses patientCausesPersonalDamage patientCausesPropertyDamage otherPersonalDamageSituation otherPropertyDamageSituation =>
     ⟨(((diagnosisIndicatesInpatient.and guardianRefuses).and (patientCausesPersonalDamage.or patientCausesPropertyDamage)).or (otherPersonalDamageSituation.or otherPropertyDamageSituation))⟩⟩

theorem article79_established :
    (article79.expected .established .established .established .established .established .established).firstTrigger = .established := by
  decide

theorem article79_gates :
    (article79.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article79.expected .negated .negated .negated .negated .negated .negated).firstTrigger = .negated := by
  decide

theorem article79_characterization (diagnosisIndicatesInpatient : FactStatus) (guardianRefuses : FactStatus) (patientCausesPersonalDamage : FactStatus) (patientCausesPropertyDamage : FactStatus) (otherPersonalDamageSituation : FactStatus) (otherPropertyDamageSituation : FactStatus) :
    ((article79.expected diagnosisIndicatesInpatient guardianRefuses patientCausesPersonalDamage patientCausesPropertyDamage otherPersonalDamageSituation otherPropertyDamageSituation).firstTrigger = .established ↔
        (((diagnosisIndicatesInpatient = .established ∧ guardianRefuses = .established) ∧ (patientCausesPersonalDamage = .established ∨ patientCausesPropertyDamage = .established)) ∨ (otherPersonalDamageSituation = .established ∨ otherPropertyDamageSituation = .established))) := by
  simp [article79, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article80Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerSingle) :=
  ⟨{ source := .inEdition ⟨"cn_04_059", "2018-04-27"⟩ 80 "1"
        "在精神障碍的诊断、治疗、鉴定过程中，寻衅滋事，阻挠有关工作人员依照本法的规定履行职责，扰乱医疗机构、鉴定机构工作秩序的，依法给予治安管理处罚。"
     methods := [.literal]
     conclusion := "在精神障碍的诊断、治疗或者鉴定过程中，寻衅滋事，阻挠有关工作人员依照本法的规定履行职责，或者扰乱医疗机构、鉴定机构工作秩序时，触发依法给予治安管理处罚。"
     scopeNote := "只核第80条第1款依法给予治安管理处罚一项触发；诊断、治疗、鉴定三类过程与寻衅滋事、阻挠履行职责、扰乱医疗机构工作秩序、扰乱鉴定机构工作秩序四类行为逐项独立入参，治安管理处罚种类与幅度不在本结论内。"
     externalFacts := ["是否在精神障碍的诊断过程中", "是否在精神障碍的治疗过程中", "是否在精神障碍的鉴定过程中", "是否寻衅滋事", "是否阻挠有关工作人员依照本法的规定履行职责", "是否扰乱医疗机构工作秩序", "是否扰乱鉴定机构工作秩序"] },
   fun inDiagnosisProcess inTreatmentProcess inAppraisalProcess picksQuarrels obstructsStaff disturbsMedicalOrder disturbsAppraisalOrder =>
     ⟨(((inDiagnosisProcess.or inTreatmentProcess).or inAppraisalProcess).and (((picksQuarrels.or obstructsStaff).or disturbsMedicalOrder).or disturbsAppraisalOrder))⟩⟩

theorem article80Paragraph1_established :
    (article80Paragraph1.expected .established .established .established .established .established .established .established).firstTrigger = .established := by
  decide

theorem article80Paragraph1_gates :
    (article80Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article80Paragraph1.expected .negated .negated .negated .negated .negated .negated .negated).firstTrigger = .negated := by
  decide

theorem article80Paragraph1_characterization (inDiagnosisProcess : FactStatus) (inTreatmentProcess : FactStatus) (inAppraisalProcess : FactStatus) (picksQuarrels : FactStatus) (obstructsStaff : FactStatus) (disturbsMedicalOrder : FactStatus) (disturbsAppraisalOrder : FactStatus) :
    ((article80Paragraph1.expected inDiagnosisProcess inTreatmentProcess inAppraisalProcess picksQuarrels obstructsStaff disturbsMedicalOrder disturbsAppraisalOrder).firstTrigger = .established ↔
        (((inDiagnosisProcess = .established ∨ inTreatmentProcess = .established) ∨ inAppraisalProcess = .established) ∧ (((picksQuarrels = .established ∨ obstructsStaff = .established) ∨ disturbsMedicalOrder = .established) ∨ disturbsAppraisalOrder = .established))) := by
  simp [article80Paragraph1, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article80Paragraph2 :
    LegalModel (FactStatus → FactStatus → TriggerSingle) :=
  ⟨{ source := .inEdition ⟨"cn_04_059", "2018-04-27"⟩ 80 "2"
        "违反本法规定，有其他构成违反治安管理行为的，依法给予治安管理处罚。"
     methods := [.literal]
     conclusion := "违反本法规定，有其他构成违反治安管理行为时，触发依法给予治安管理处罚。"
     scopeNote := "只核第80条第2款依法给予治安管理处罚一项触发；其他构成违反治安管理行为为独立门控、未定时保留未定，治安管理处罚种类与幅度不在本结论内。"
     externalFacts := ["是否违反本法规定", "是否有其他构成违反治安管理行为"] },
   fun violatesThisLaw otherPublicSecurityViolation =>
     ⟨(violatesThisLaw.and otherPublicSecurityViolation)⟩⟩

theorem article80Paragraph2_established :
    (article80Paragraph2.expected .established .established).firstTrigger = .established := by
  decide

theorem article80Paragraph2_gates :
    (article80Paragraph2.expected .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article80Paragraph2.expected .negated .negated).firstTrigger = .negated := by
  decide

theorem article80Paragraph2_characterization (violatesThisLaw : FactStatus) (otherPublicSecurityViolation : FactStatus) :
    ((article80Paragraph2.expected violatesThisLaw otherPublicSecurityViolation).firstTrigger = .established ↔
        (violatesThisLaw = .established ∧ otherPublicSecurityViolation = .established)) := by
  simp [article80Paragraph2, factStatus_and_established_iff]

@[legal_model] def article81 :
    LegalModel (FactStatus → FactStatus → TriggerSingle) :=
  ⟨{ source := .inEdition ⟨"cn_04_059", "2018-04-27"⟩ 81 "1"
        "违反本法规定，构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "违反本法规定，构成犯罪时，触发依法追究刑事责任。"
     scopeNote := "只核第81条依法追究刑事责任一项触发；构成犯罪为独立门控、未定时保留未定，罪名与刑罚不在本结论内。"
     externalFacts := ["是否违反本法规定", "是否构成犯罪"] },
   fun violatesThisLaw constitutesCrime =>
     ⟨(violatesThisLaw.and constitutesCrime)⟩⟩

theorem article81_established :
    (article81.expected .established .established).firstTrigger = .established := by
  decide

theorem article81_gates :
    (article81.expected .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article81.expected .negated .negated).firstTrigger = .negated := by
  decide

theorem article81_characterization (violatesThisLaw : FactStatus) (constitutesCrime : FactStatus) :
    ((article81.expected violatesThisLaw constitutesCrime).firstTrigger = .established ↔
        (violatesThisLaw = .established ∧ constitutesCrime = .established)) := by
  simp [article81, factStatus_and_established_iff]

@[legal_model] def article82 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerSingle) :=
  ⟨{ source := .inEdition ⟨"cn_04_059", "2018-04-27"⟩ 82 "1"
        "精神障碍患者或者其监护人、近亲属认为行政机关、医疗机构或者其他有关单位和个人违反本法规定侵害患者合法权益的，可以依法提起诉讼。"
     methods := [.literal]
     conclusion := "精神障碍患者或者其监护人、近亲属认为行政机关、医疗机构或者其他有关单位和个人违反本法规定侵害患者合法权益时，触发可以依法提起诉讼。"
     scopeNote := "只核第82条可以依法提起诉讼一项触发；患者、监护人、近亲属三类起诉主体与认为行政机关、医疗机构、其他有关单位、个人侵害患者合法权益四类认识对象逐项独立入参，诉讼类型与裁判结果不在本结论内。"
     externalFacts := ["起诉主体是否为精神障碍患者", "起诉主体是否为精神障碍患者的监护人", "起诉主体是否为精神障碍患者的近亲属", "是否认为行政机关违反本法规定侵害患者合法权益", "是否认为医疗机构违反本法规定侵害患者合法权益", "是否认为其他有关单位违反本法规定侵害患者合法权益", "是否认为个人违反本法规定侵害患者合法权益"] },
   fun claimantIsPatient claimantIsGuardian claimantIsCloseRelative believesAdminOrganInfringes believesMedicalInstitutionInfringes believesOtherUnitInfringes believesIndividualInfringes =>
     ⟨(((claimantIsPatient.or claimantIsGuardian).or claimantIsCloseRelative).and (((believesAdminOrganInfringes.or believesMedicalInstitutionInfringes).or believesOtherUnitInfringes).or believesIndividualInfringes))⟩⟩

theorem article82_established :
    (article82.expected .established .established .established .established .established .established .established).firstTrigger = .established := by
  decide

theorem article82_gates :
    (article82.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article82.expected .negated .negated .negated .negated .negated .negated .negated).firstTrigger = .negated := by
  decide

theorem article82_characterization (claimantIsPatient : FactStatus) (claimantIsGuardian : FactStatus) (claimantIsCloseRelative : FactStatus) (believesAdminOrganInfringes : FactStatus) (believesMedicalInstitutionInfringes : FactStatus) (believesOtherUnitInfringes : FactStatus) (believesIndividualInfringes : FactStatus) :
    ((article82.expected claimantIsPatient claimantIsGuardian claimantIsCloseRelative believesAdminOrganInfringes believesMedicalInstitutionInfringes believesOtherUnitInfringes believesIndividualInfringes).firstTrigger = .established ↔
        (((claimantIsPatient = .established ∨ claimantIsGuardian = .established) ∨ claimantIsCloseRelative = .established) ∧ (((believesAdminOrganInfringes = .established ∨ believesMedicalInstitutionInfringes = .established) ∨ believesOtherUnitInfringes = .established) ∨ believesIndividualInfringes = .established))) := by
  simp [article82, factStatus_or_established_iff, factStatus_and_established_iff]

end CnLaw.Semantics.Administrative.MentalHealth.PenaltyTriggers
