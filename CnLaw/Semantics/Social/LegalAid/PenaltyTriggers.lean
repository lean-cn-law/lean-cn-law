import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国法律援助法》第61、62、64至67条 · 法律责任触发、罚款幅度与处置分流

2021年8月20日通过、2022年1月1日施行本（版本键
2022-01-01），全法共71条。原文逐字核对仓库固定镜像的
逐条规范层（CnLawNational.N.Social.S027）。

本专题只核六条：第61条法律援助机构及其工作人员七种
情形的责令限期改正、退还或者没收违法所得、处分；
第62条律师事务所、基层法律服务所四种情形的处罚；
第64条受援人以欺骗或者其他不正当手段获得法律援助
的责令支付已实施法律援助的费用与三千元以下罚款；
第65条冒用法律援助名义提供法律服务并谋取利益的
责令改正、没收违法所得与违法所得一倍以上三倍以下
罚款；第66条国家机关及其工作人员滥用职权、玩忽职守、
徇私舞弊的处分；第67条违反本法规定构成犯罪的刑事
责任。既有登记第20、25至27、32、42至44、46至48、
55、56、63条不重证，第63条律师、基层法律服务工作者
处罚不在本专题内；第61、62条镜像引文止于冒号、列举
情形镜像未逐项收录，以明示限定外部事实入参未逐项
引用原文；第68条群团组织参照适用、第69条外国人和
无国籍人法律援助、第70条军人军属具体办法与第71条
施行不在本专题内，施行条款不另写本地日期比较。

并列行为、并列主体、并列处置逐项独立入参；有无违法
所得、构成犯罪等附加事实未定时只影响依赖该事实的
结论，未定不塌陷为否定、也不污染无关结论，强三值
析取中任一分支确立时结论即确立。罚款金额以整数分计，
拟定罚款额为负数时罚款合规结论保留未定、不污染其他
触发；违法所得为负数时第65条罚款合规保留未定，
违法所得为零时一倍以上三倍以下区间退化为零。多项
结论依次对应各模型结论与范围说明列明的顺序。
-/

namespace CnLaw.Semantics.Social.LegalAid.PenaltyTriggers
open CnLaw CnLaw.Organization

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

@[legal_auxiliary "三值析取确证条件，供并列行为独立入参的刻画证明"]
theorem factStatus_or_established_iff (a b : FactStatus) :
    (a.or b) = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_auxiliary "三值合取确证条件，供附加事实门控的刻画证明"]
theorem factStatus_and_established_iff (a b : FactStatus) :
    (a.and b) = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.and]

@[legal_model] def article61 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := .inEdition ⟨"cn_06_027", "2022-01-01"⟩ 61 "1"
        "法律援助机构及其工作人员有下列情形之一的，由设立该法律援助机构的司法行政部门责令限期改正；有违法所得的，责令退还或者没收违法所得；对直接负责的主管人员和其他直接责任人员，依法给予处分："
     methods := [.literal]
     conclusion := "法律援助机构及其工作人员有本条所列七种情形之一时，触发由设立该法律援助机构的司法行政部门责令限期改正，与对直接负责的主管人员和其他直接责任人员依法给予处分；有违法所得时另触发责令退还或者没收违法所得。"
     scopeNote := "只核第61条责令限期改正、责令退还或者没收违法所得、依法给予处分三项，依次为第一至第三项结论；镜像引文止于冒号、列举七项情形镜像未逐项收录，七项情形以明示限定为本条下列情形的外部事实逐项独立入参、未逐项引用原文，任一情形确立时第一、第三项即确立，有无违法所得未定时只影响第二项。"
     externalFacts := ["法律援助机构及其工作人员是否有第61条所列第1种情形", "法律援助机构及其工作人员是否有第61条所列第2种情形", "法律援助机构及其工作人员是否有第61条所列第3种情形", "法律援助机构及其工作人员是否有第61条所列第4种情形", "法律援助机构及其工作人员是否有第61条所列第5种情形", "法律援助机构及其工作人员是否有第61条所列第6种情形", "法律援助机构及其工作人员是否有第61条所列第7种情形", "是否有违法所得"] },
   fun circumstance1 circumstance2 circumstance3 circumstance4 circumstance5 circumstance6 circumstance7 hasIllegalGains =>
     ⟨((((((circumstance1.or circumstance2).or circumstance3).or circumstance4).or circumstance5).or circumstance6).or circumstance7), (((((((circumstance1.or circumstance2).or circumstance3).or circumstance4).or circumstance5).or circumstance6).or circumstance7).and hasIllegalGains), ((((((circumstance1.or circumstance2).or circumstance3).or circumstance4).or circumstance5).or circumstance6).or circumstance7)⟩⟩

theorem article61_established :
    (article61.expected .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article61.expected .established .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article61.expected .established .established .established .established .established .established .established .established).thirdTrigger = .established := by
  decide

theorem article61_gates :
    (article61.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article61.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article61.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article61.expected .negated .negated .negated .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article61.expected .negated .negated .negated .negated .negated .negated .negated .negated).secondTrigger = .negated ∧
      (article61.expected .negated .negated .negated .negated .negated .negated .negated .negated).thirdTrigger = .negated := by
  decide

theorem article61_characterization (circumstance1 : FactStatus) (circumstance2 : FactStatus) (circumstance3 : FactStatus) (circumstance4 : FactStatus) (circumstance5 : FactStatus) (circumstance6 : FactStatus) (circumstance7 : FactStatus) (hasIllegalGains : FactStatus) :
    ((article61.expected circumstance1 circumstance2 circumstance3 circumstance4 circumstance5 circumstance6 circumstance7 hasIllegalGains).firstTrigger = .established ↔
        ((((((circumstance1 = .established ∨ circumstance2 = .established) ∨ circumstance3 = .established) ∨ circumstance4 = .established) ∨ circumstance5 = .established) ∨ circumstance6 = .established) ∨ circumstance7 = .established)) ∧
      ((article61.expected circumstance1 circumstance2 circumstance3 circumstance4 circumstance5 circumstance6 circumstance7 hasIllegalGains).secondTrigger = .established ↔
        (((((((circumstance1 = .established ∨ circumstance2 = .established) ∨ circumstance3 = .established) ∨ circumstance4 = .established) ∨ circumstance5 = .established) ∨ circumstance6 = .established) ∨ circumstance7 = .established) ∧ hasIllegalGains = .established)) ∧
      ((article61.expected circumstance1 circumstance2 circumstance3 circumstance4 circumstance5 circumstance6 circumstance7 hasIllegalGains).thirdTrigger = .established ↔
        ((((((circumstance1 = .established ∨ circumstance2 = .established) ∨ circumstance3 = .established) ∨ circumstance4 = .established) ∨ circumstance5 = .established) ∨ circumstance6 = .established) ∨ circumstance7 = .established)) := by
  simp [article61, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article62 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := .inEdition ⟨"cn_06_027", "2022-01-01"⟩ 62 "1"
        "律师事务所、基层法律服务所有下列情形之一的，由司法行政部门依法给予处罚："
     methods := [.literal]
     conclusion := "律师事务所有本条所列四种情形之一时，触发由司法行政部门依法给予处罚；基层法律服务所有本条所列四种情形之一时，同样触发由司法行政部门依法给予处罚，两类主体分别门控、互不替代。"
     scopeNote := "只核第62条对律师事务所、基层法律服务所依法给予处罚两项，依次为第一、第二项结论；镜像引文止于冒号、列举四项情形镜像未逐项收录，四项情形以明示限定为本条下列情形的外部事实逐项独立入参、未逐项引用原文，主体类别逐项独立入参，处罚种类与幅度条文未定不在本结论内。"
     externalFacts := ["主体是否为律师事务所", "主体是否为基层法律服务所", "是否有第62条所列第1种情形", "是否有第62条所列第2种情形", "是否有第62条所列第3种情形", "是否有第62条所列第4种情形"] },
   fun subjectLawFirm subjectGrassrootsOffice circumstance1 circumstance2 circumstance3 circumstance4 =>
     ⟨(subjectLawFirm.and (((circumstance1.or circumstance2).or circumstance3).or circumstance4)), (subjectGrassrootsOffice.and (((circumstance1.or circumstance2).or circumstance3).or circumstance4))⟩⟩

theorem article62_established :
    (article62.expected .established .established .established .established .established .established).firstTrigger = .established ∧
      (article62.expected .established .established .established .established .established .established).secondTrigger = .established := by
  decide

theorem article62_gates :
    (article62.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article62.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article62.expected .negated .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article62.expected .negated .negated .negated .negated .negated .negated).secondTrigger = .negated := by
  decide

theorem article62_characterization (subjectLawFirm : FactStatus) (subjectGrassrootsOffice : FactStatus) (circumstance1 : FactStatus) (circumstance2 : FactStatus) (circumstance3 : FactStatus) (circumstance4 : FactStatus) :
    ((article62.expected subjectLawFirm subjectGrassrootsOffice circumstance1 circumstance2 circumstance3 circumstance4).firstTrigger = .established ↔
        (subjectLawFirm = .established ∧ (((circumstance1 = .established ∨ circumstance2 = .established) ∨ circumstance3 = .established) ∨ circumstance4 = .established))) ∧
      ((article62.expected subjectLawFirm subjectGrassrootsOffice circumstance1 circumstance2 circumstance3 circumstance4).secondTrigger = .established ↔
        (subjectGrassrootsOffice = .established ∧ (((circumstance1 = .established ∨ circumstance2 = .established) ∨ circumstance3 = .established) ∨ circumstance4 = .established))) := by
  simp [article62, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article64 :
    LegalModel (FactStatus → FactStatus → Int → TriggerTriple) :=
  ⟨{ source := .inEdition ⟨"cn_06_027", "2022-01-01"⟩ 64 "1"
        "受援人以欺骗或者其他不正当手段获得法律援助的，由司法行政部门责令其支付已实施法律援助的费用，并处三千元以下罚款。"
     methods := [.literal]
     conclusion := "受援人以欺骗或者其他不正当手段获得法律援助时，触发由司法行政部门责令其支付已实施法律援助的费用，与并处三千元以下罚款；拟定罚款额为正数且不超过三千元时罚款合规结论确立，拟定罚款额为零或者超过三千元时罚款合规结论不成立。"
     scopeNote := "只核第64条责令支付已实施法律援助的费用、并处三千元以下罚款、拟定罚款额合规三项，依次为第一至第三项结论；以欺骗手段与以其他不正当手段逐项独立入参，拟定罚款额以整数分计、为负数时第三项保留未定且不污染第一、第二项，已实施法律援助费用的具体数额不在本结论内。"
     externalFacts := ["受援人是否以欺骗手段获得法律援助", "受援人是否以其他不正当手段获得法律援助", "拟定罚款额（整数分）"] },
   fun byDeception byOtherImproperMeans proposedFineFen =>
     let trigger := (byDeception.or byOtherImproperMeans)
     let amountStatus : FactStatus :=
       if proposedFineFen < 0 then .undetermined
       else if 0 < proposedFineFen ∧ proposedFineFen ≤ 300000 then .established
       else .negated
     ⟨trigger, trigger, (trigger.and amountStatus)⟩⟩

theorem article64_established :
    (article64.expected .established .established 300000).firstTrigger = .established ∧
      (article64.expected .established .established 300000).secondTrigger = .established ∧
      (article64.expected .established .established 300000).thirdTrigger = .established := by
  decide

theorem article64_gates :
    (article64.expected .undetermined .undetermined 300000).firstTrigger = .undetermined ∧
      (article64.expected .undetermined .undetermined 300000).secondTrigger = .undetermined ∧
      (article64.expected .undetermined .undetermined 300000).thirdTrigger = .undetermined ∧
      (article64.expected .negated .negated 300000).firstTrigger = .negated ∧
      (article64.expected .negated .negated 300000).secondTrigger = .negated ∧
      (article64.expected .negated .negated 300000).thirdTrigger = .negated := by
  decide

theorem article64_characterization (byDeception : FactStatus) (byOtherImproperMeans : FactStatus) (proposedFineFen : Int) :
    ((article64.expected byDeception byOtherImproperMeans proposedFineFen).firstTrigger = .established ↔
        (byDeception = .established ∨ byOtherImproperMeans = .established)) ∧
      ((article64.expected byDeception byOtherImproperMeans proposedFineFen).secondTrigger = .established ↔
        (byDeception = .established ∨ byOtherImproperMeans = .established)) ∧
      ((article64.expected byDeception byOtherImproperMeans proposedFineFen).thirdTrigger = .established ↔
        ((byDeception = .established ∨ byOtherImproperMeans = .established) ∧ (0 < proposedFineFen ∧ proposedFineFen ≤ 300000))) := by
  by_cases hneg : proposedFineFen < 0
  · simp [article64, factStatus_or_established_iff, factStatus_and_established_iff, hneg]
    omega
  · by_cases hrange : 0 < proposedFineFen ∧ proposedFineFen ≤ 300000
    · simp [article64, factStatus_or_established_iff, factStatus_and_established_iff, hneg, hrange]
    · simp [article64, factStatus_or_established_iff, factStatus_and_established_iff, hneg, hrange]

theorem article64_fine_boundary :
    (article64.expected .established .negated 1).thirdTrigger = .established ∧
      (article64.expected .established .negated 300001).thirdTrigger = .negated ∧
      (article64.expected .established .negated 0).thirdTrigger = .negated ∧
      (article64.expected .established .negated (-1)).thirdTrigger = .undetermined ∧
      (article64.expected .established .negated (-1)).firstTrigger = .established := by
  decide

@[legal_model] def article65 :
    LegalModel (FactStatus → FactStatus → FactStatus → Int → Int → TriggerTriple) :=
  ⟨{ source := .inEdition ⟨"cn_06_027", "2022-01-01"⟩ 65 "1"
        "违反本法规定，冒用法律援助名义提供法律服务并谋取利益的，由司法行政部门责令改正，没收违法所得，并处违法所得一倍以上三倍以下罚款。"
     methods := [.literal]
     conclusion := "违反本法规定，冒用法律援助名义提供法律服务并谋取利益时，触发由司法行政部门责令改正，与没收违法所得；拟定罚款额不低于违法所得一倍且不超过三倍时罚款合规结论确立，低于一倍或者超过三倍时罚款合规结论不成立。"
     scopeNote := "只核第65条责令改正、没收违法所得、拟定罚款额合规三项，依次为第一至第三项结论；违反本法规定、冒用法律援助名义提供法律服务、谋取利益逐项独立入参，违法所得与拟定罚款额以整数分计，任一为负数时第三项保留未定且不污染第一、第二项，违法所得为零时一倍以上三倍以下区间退化为零。"
     externalFacts := ["是否违反本法规定", "是否冒用法律援助名义提供法律服务", "是否谋取利益", "违法所得（整数分）", "拟定罚款额（整数分）"] },
   fun violatesThisLaw impersonatesLegalAid seeksBenefit illegalGainsFen proposedFineFen =>
     let trigger := ((violatesThisLaw.and impersonatesLegalAid).and seeksBenefit)
     let amountStatus : FactStatus :=
       if illegalGainsFen < 0 ∨ proposedFineFen < 0 then .undetermined
       else if illegalGainsFen ≤ proposedFineFen ∧ proposedFineFen ≤ 3 * illegalGainsFen then .established
       else .negated
     ⟨trigger, trigger, (trigger.and amountStatus)⟩⟩

theorem article65_established :
    (article65.expected .established .established .established 10000 30000).firstTrigger = .established ∧
      (article65.expected .established .established .established 10000 30000).secondTrigger = .established ∧
      (article65.expected .established .established .established 10000 30000).thirdTrigger = .established := by
  decide

theorem article65_gates :
    (article65.expected .undetermined .undetermined .undetermined 10000 10000).firstTrigger = .undetermined ∧
      (article65.expected .undetermined .undetermined .undetermined 10000 10000).secondTrigger = .undetermined ∧
      (article65.expected .undetermined .undetermined .undetermined 10000 10000).thirdTrigger = .undetermined ∧
      (article65.expected .negated .negated .negated 10000 10000).firstTrigger = .negated ∧
      (article65.expected .negated .negated .negated 10000 10000).secondTrigger = .negated ∧
      (article65.expected .negated .negated .negated 10000 10000).thirdTrigger = .negated := by
  decide

theorem article65_characterization (violatesThisLaw : FactStatus) (impersonatesLegalAid : FactStatus) (seeksBenefit : FactStatus) (illegalGainsFen : Int) (proposedFineFen : Int) :
    ((article65.expected violatesThisLaw impersonatesLegalAid seeksBenefit illegalGainsFen proposedFineFen).firstTrigger = .established ↔
        ((violatesThisLaw = .established ∧ impersonatesLegalAid = .established) ∧ seeksBenefit = .established)) ∧
      ((article65.expected violatesThisLaw impersonatesLegalAid seeksBenefit illegalGainsFen proposedFineFen).secondTrigger = .established ↔
        ((violatesThisLaw = .established ∧ impersonatesLegalAid = .established) ∧ seeksBenefit = .established)) ∧
      ((article65.expected violatesThisLaw impersonatesLegalAid seeksBenefit illegalGainsFen proposedFineFen).thirdTrigger = .established ↔
        (((violatesThisLaw = .established ∧ impersonatesLegalAid = .established) ∧ seeksBenefit = .established) ∧ (0 ≤ illegalGainsFen ∧ (illegalGainsFen ≤ proposedFineFen ∧ proposedFineFen ≤ 3 * illegalGainsFen)))) := by
  by_cases hneg : illegalGainsFen < 0 ∨ proposedFineFen < 0
  · simp [article65, factStatus_and_established_iff, hneg]
    omega
  · by_cases hrange : illegalGainsFen ≤ proposedFineFen ∧ proposedFineFen ≤ 3 * illegalGainsFen
    · simp [article65, factStatus_and_established_iff, hneg, hrange]
      omega
    · simp [article65, factStatus_and_established_iff, hneg, hrange]

theorem article65_fine_boundary :
    (article65.expected .established .established .established 10000 10000).thirdTrigger = .established ∧
      (article65.expected .established .established .established 10000 9999).thirdTrigger = .negated ∧
      (article65.expected .established .established .established 10000 30001).thirdTrigger = .negated ∧
      (article65.expected .established .established .established 0 0).thirdTrigger = .established ∧
      (article65.expected .established .established .established 0 1).thirdTrigger = .negated ∧
      (article65.expected .established .established .established (-1) 0).thirdTrigger = .undetermined ∧
      (article65.expected .established .established .established (-1) 0).firstTrigger = .established := by
  decide

@[legal_model] def article66 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := .inEdition ⟨"cn_06_027", "2022-01-01"⟩ 66 "1"
        "国家机关及其工作人员在法律援助工作中滥用职权、玩忽职守、徇私舞弊的，对直接负责的主管人员和其他直接责任人员，依法给予处分。"
     methods := [.literal]
     conclusion := "国家机关及其工作人员在法律援助工作中滥用职权、玩忽职守或者徇私舞弊时，触发对直接负责的主管人员依法给予处分，与对其他直接责任人员依法给予处分。"
     scopeNote := "只核第66条对直接负责的主管人员、其他直接责任人员依法给予处分两项，依次为第一、第二项结论；国家机关与工作人员两类主体、滥用职权与玩忽职守与徇私舞弊三类行为逐项独立入参，任一主体与任一行为确立时两项结论即确立。"
     externalFacts := ["主体是否为国家机关", "主体是否为国家机关工作人员", "是否在法律援助工作中滥用职权", "是否在法律援助工作中玩忽职守", "是否在法律援助工作中徇私舞弊"] },
   fun stateOrgan stateStaff abuseOfPower neglectOfDuty favoritism =>
     ⟨((stateOrgan.or stateStaff).and ((abuseOfPower.or neglectOfDuty).or favoritism)), ((stateOrgan.or stateStaff).and ((abuseOfPower.or neglectOfDuty).or favoritism))⟩⟩

theorem article66_established :
    (article66.expected .established .established .established .established .established).firstTrigger = .established ∧
      (article66.expected .established .established .established .established .established).secondTrigger = .established := by
  decide

theorem article66_gates :
    (article66.expected .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article66.expected .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article66.expected .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article66.expected .negated .negated .negated .negated .negated).secondTrigger = .negated := by
  decide

theorem article66_characterization (stateOrgan : FactStatus) (stateStaff : FactStatus) (abuseOfPower : FactStatus) (neglectOfDuty : FactStatus) (favoritism : FactStatus) :
    ((article66.expected stateOrgan stateStaff abuseOfPower neglectOfDuty favoritism).firstTrigger = .established ↔
        ((stateOrgan = .established ∨ stateStaff = .established) ∧ ((abuseOfPower = .established ∨ neglectOfDuty = .established) ∨ favoritism = .established))) ∧
      ((article66.expected stateOrgan stateStaff abuseOfPower neglectOfDuty favoritism).secondTrigger = .established ↔
        ((stateOrgan = .established ∨ stateStaff = .established) ∧ ((abuseOfPower = .established ∨ neglectOfDuty = .established) ∨ favoritism = .established))) := by
  simp [article66, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article67 :
    LegalModel (FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := .inEdition ⟨"cn_06_027", "2022-01-01"⟩ 67 "1"
        "违反本法规定，构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "违反本法规定构成犯罪时，触发依法追究刑事责任；违反本法规定未定或者构成犯罪未定时，刑事责任触发保留未定，不塌陷为否定。"
     scopeNote := "只核第67条依法追究刑事责任一项，为第一项结论，第二项为同一触发的复述以便与处分分流对照；违反本法规定与构成犯罪逐项独立入参，罪名与刑罚不在本结论内。"
     externalFacts := ["是否违反本法规定", "是否构成犯罪"] },
   fun violatesThisLaw constitutesCrime =>
     ⟨(violatesThisLaw.and constitutesCrime), (violatesThisLaw.and constitutesCrime)⟩⟩

theorem article67_established :
    (article67.expected .established .established).firstTrigger = .established ∧
      (article67.expected .established .established).secondTrigger = .established := by
  decide

theorem article67_gates :
    (article67.expected .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article67.expected .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article67.expected .negated .negated).firstTrigger = .negated ∧
      (article67.expected .negated .negated).secondTrigger = .negated := by
  decide

theorem article67_characterization (violatesThisLaw : FactStatus) (constitutesCrime : FactStatus) :
    ((article67.expected violatesThisLaw constitutesCrime).firstTrigger = .established ↔
        (violatesThisLaw = .established ∧ constitutesCrime = .established)) ∧
      ((article67.expected violatesThisLaw constitutesCrime).secondTrigger = .established ↔
        (violatesThisLaw = .established ∧ constitutesCrime = .established)) := by
  simp [article67, factStatus_and_established_iff]

end CnLaw.Semantics.Social.LegalAid.PenaltyTriggers
