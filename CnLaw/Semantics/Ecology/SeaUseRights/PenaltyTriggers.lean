import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国海域使用管理法》第42、43、44、49、50、51条 · 法律责任触发、罚款幅度与处置分流

2001年10月27日通过、2002年1月1日施行本（版本键
2002-01-01），全法共54条。原文逐字核对仓库固定镜像的
逐条规范层（CnLawNational.N.Ecology.S013）。

本专题只核六条：第42条未经批准或者骗取批准非法占用
海域的责令退还、恢复原状、没收违法所得与五倍以上
十五倍以下罚款，及围海、填海活动的十倍以上二十倍
以下罚款；第43条非法批准使用海域的批准文件无效、
收回海域与责任人员行政处分；第44条阻挠、妨害海域
使用权人依法使用海域的排除妨害、诉讼与损害赔偿；
第49条拒不接受监督检查等行为的责令限期改正、警告
与可以并处二万元以下罚款；第50条行政处罚决定机关
与除外情形；第51条违法颁证等情形的行政处分与刑事
责任。既有登记第16至18、21、25、28、30、35、36、
46、48条不重证，第46条擅自改变海域用途与第48条
不按期缴纳海域使用金不在本专题内；在审 PR 已覆盖的
第45条期满继续使用与第47条拒不拆除不在本专题内；
第52条临时海域使用证、第53条军事用海管理办法与
第54条施行不在本专题内，施行条款不另写本地日期比较。

并列行为、并列主体、并列处置逐项独立入参；造成损失、
构成犯罪、本法已对处罚机关作出规定等附加事实未定时
只影响依赖该事实的结论，未定不塌陷为否定、也不污染
无关结论，强三值析取中任一分支确立时结论即确立。
金额一律以人民币分整数计，负数拟定罚款或负数应缴纳
海域使用金保留未定、不落入否定分支。多项结论依次
对应各模型结论与范围说明列明的顺序。
-/

namespace CnLaw.Semantics.Ecology.SeaUseRights.PenaltyTriggers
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

@[legal_auxiliary "三值否定确证条件，供除外情形门控的刻画证明"]
theorem factStatus_not_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> simp [FactStatus.not]


@[legal_model] def article42 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_07_013", "2002-01-01", 42, "1"⟩, "未经批准或者骗取批准，非法占用海域的，责令退还非法占用的海域，恢复海域原状，没收违法所得，并处非法占用海域期间内该海域面积应缴纳的海域使用金五倍以上十五倍以下的罚款；对未经批准或者骗取批准，进行围海、填海活动的，并处非法占用海域期间内该海域面积应缴纳的海域使用金十倍以上二十倍以下的罚款。"⟩
     methods := [.literal]
     conclusion := "未经批准或者骗取批准，非法占用海域时，触发责令退还非法占用的海域、恢复海域原状、没收违法所得，并触发并处非法占用海域期间内该海域面积应缴纳的海域使用金五倍以上十五倍以下罚款；未经批准或者骗取批准进行围海或者填海活动时，另触发并处该期间应缴纳海域使用金十倍以上二十倍以下罚款。"
     scopeNote := "只核第42条非法占用海域的责令退还、恢复原状、没收违法所得与五倍以上十五倍以下罚款触发（第一项结论），以及围海、填海活动的十倍以上二十倍以下罚款触发（第二项结论）；未经批准与骗取批准、围海与填海逐项独立入参，罚款倍数区间的金额合规另由 article42Fine 核对，应缴纳海域使用金的核定不在本结论内。"
     externalFacts := ["是否未经批准", "是否骗取批准", "是否非法占用海域", "是否进行围海活动", "是否进行填海活动"] },
   fun withoutApproval fraudulentApproval illegallyOccupiedSea enclosingSea fillingSea => ⟨((withoutApproval.or fraudulentApproval).and illegallyOccupiedSea), ((withoutApproval.or fraudulentApproval).and (enclosingSea.or fillingSea))⟩⟩

theorem article42_established :
    (article42.expected .established .established .established .established .established).firstTrigger = .established ∧
      (article42.expected .established .established .established .established .established).secondTrigger = .established := by
  decide

theorem article42_gates :
    (article42.expected .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article42.expected .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article42.expected .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article42.expected .negated .negated .negated .negated .negated).secondTrigger = .negated := by
  decide

theorem article42_characterization (withoutApproval : FactStatus) (fraudulentApproval : FactStatus) (illegallyOccupiedSea : FactStatus) (enclosingSea : FactStatus) (fillingSea : FactStatus) :
    ((article42.expected withoutApproval fraudulentApproval illegallyOccupiedSea enclosingSea fillingSea).firstTrigger = .established ↔
        ((withoutApproval = .established ∨ fraudulentApproval = .established) ∧ illegallyOccupiedSea = .established)) ∧
      ((article42.expected withoutApproval fraudulentApproval illegallyOccupiedSea enclosingSea fillingSea).secondTrigger = .established ↔
        ((withoutApproval = .established ∨ fraudulentApproval = .established) ∧ (enclosingSea = .established ∨ fillingSea = .established))) := by
  simp [article42, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article42Fine :
    LegalModel (Int → Int → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_07_013", "2002-01-01", 42, "1"⟩, "并处非法占用海域期间内该海域面积应缴纳的海域使用金五倍以上十五倍以下的罚款；对未经批准或者骗取批准，进行围海、填海活动的，并处非法占用海域期间内该海域面积应缴纳的海域使用金十倍以上二十倍以下的罚款。"⟩
     methods := [.literal]
     conclusion := "拟定罚款在非法占用海域期间内该海域面积应缴纳的海域使用金五倍以上十五倍以下时，第一项幅度合规确立；拟定罚款在该应缴纳海域使用金十倍以上二十倍以下时，第二项幅度合规确立；两区间在十倍至十五倍重叠。"
     scopeNote := "只核第42条两档罚款倍数区间的金额合规，依次为第一、第二项结论；应缴纳海域使用金与拟定罚款均以人民币分整数入参，任一为负数保留未定、不落入否定分支，应缴纳金额为零时两区间均退化为零，倍数区间含本数，应缴纳金额的核定与是否并处不在本结论内。"
     externalFacts := ["非法占用海域期间内该海域面积应缴纳的海域使用金（人民币分）", "拟定罚款金额（人民币分）"] },
   fun feeCents fineCents =>
     if feeCents < 0 ∨ fineCents < 0 then ⟨.undetermined, .undetermined⟩
     else ⟨if 5 * feeCents ≤ fineCents ∧ fineCents ≤ 15 * feeCents
         then .established else .negated,
       if 10 * feeCents ≤ fineCents ∧ fineCents ≤ 20 * feeCents
         then .established else .negated⟩⟩

theorem article42Fine_established :
    (article42Fine.expected 100 500).firstTrigger = .established ∧
      (article42Fine.expected 100 1500).firstTrigger = .established ∧
      (article42Fine.expected 100 1000).secondTrigger = .established ∧
      (article42Fine.expected 100 2000).secondTrigger = .established ∧
      (article42Fine.expected 100 1200).firstTrigger = .established ∧
      (article42Fine.expected 100 1200).secondTrigger = .established := by
  decide

theorem article42Fine_gates :
    (article42Fine.expected 100 499).firstTrigger = .negated ∧
      (article42Fine.expected 100 1501).firstTrigger = .negated ∧
      (article42Fine.expected 100 999).secondTrigger = .negated ∧
      (article42Fine.expected 100 2001).secondTrigger = .negated ∧
      (article42Fine.expected 0 0).firstTrigger = .established ∧
      (article42Fine.expected 0 0).secondTrigger = .established ∧
      (article42Fine.expected 0 1).firstTrigger = .negated ∧
      (article42Fine.expected (-1) 500).firstTrigger = .undetermined ∧
      (article42Fine.expected (-1) 500).secondTrigger = .undetermined ∧
      (article42Fine.expected 100 (-1)).firstTrigger = .undetermined ∧
      (article42Fine.expected 100 (-1)).secondTrigger = .undetermined := by
  decide

theorem article42Fine_characterization (feeCents fineCents : Int)
    (hfee : 0 ≤ feeCents) (hfine : 0 ≤ fineCents) :
    ((article42Fine.expected feeCents fineCents).firstTrigger = .established ↔
        5 * feeCents ≤ fineCents ∧ fineCents ≤ 15 * feeCents) ∧
      ((article42Fine.expected feeCents fineCents).secondTrigger = .established ↔
        10 * feeCents ≤ fineCents ∧ fineCents ≤ 20 * feeCents) := by
  have h : ¬ (feeCents < 0 ∨ fineCents < 0) := by omega
  by_cases h1 : 5 * feeCents ≤ fineCents ∧ fineCents ≤ 15 * feeCents <;>
    by_cases h2 : 10 * feeCents ≤ fineCents ∧ fineCents ≤ 20 * feeCents <;>
    simp [article42Fine, h, h1, h2]

@[legal_model] def article43 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_07_013", "2002-01-01", 43, "1"⟩, "无权批准使用海域的单位非法批准使用海域的，超越批准权限非法批准使用海域的，或者不按海洋功能区划批准使用海域的，批准文件无效，收回非法使用的海域；对非法批准使用海域的直接负责的主管人员和其他直接责任人员，依法给予行政处分。"⟩
     methods := [.literal]
     conclusion := "无权批准使用海域的单位非法批准使用海域、超越批准权限非法批准使用海域，或者不按海洋功能区划批准使用海域时，触发批准文件无效与收回非法使用的海域；对非法批准使用海域的直接负责的主管人员和其他直接责任人员，另触发依法给予行政处分。"
     scopeNote := "只核第43条批准文件无效与收回非法使用的海域（第一项结论），以及对直接负责的主管人员和其他直接责任人员依法给予行政处分（第二项结论）；三种非法批准情形、两类责任人员逐项独立入参，行政处分的具体种类不在本结论内。"
     externalFacts := ["是否无权批准使用海域的单位非法批准使用海域", "是否超越批准权限非法批准使用海域", "是否不按海洋功能区划批准使用海域", "是否为非法批准使用海域的直接负责的主管人员", "是否为非法批准使用海域的其他直接责任人员"] },
   fun unitWithoutAuthorityIllegallyApproved exceedingAuthorityIllegallyApproved approvedNotPerMarineZoning directlyResponsibleSupervisor otherDirectlyResponsiblePerson => ⟨((unitWithoutAuthorityIllegallyApproved.or exceedingAuthorityIllegallyApproved).or approvedNotPerMarineZoning), (((unitWithoutAuthorityIllegallyApproved.or exceedingAuthorityIllegallyApproved).or approvedNotPerMarineZoning).and (directlyResponsibleSupervisor.or otherDirectlyResponsiblePerson))⟩⟩

theorem article43_established :
    (article43.expected .established .established .established .established .established).firstTrigger = .established ∧
      (article43.expected .established .established .established .established .established).secondTrigger = .established := by
  decide

theorem article43_gates :
    (article43.expected .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article43.expected .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article43.expected .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article43.expected .negated .negated .negated .negated .negated).secondTrigger = .negated := by
  decide

theorem article43_characterization (unitWithoutAuthorityIllegallyApproved : FactStatus) (exceedingAuthorityIllegallyApproved : FactStatus) (approvedNotPerMarineZoning : FactStatus) (directlyResponsibleSupervisor : FactStatus) (otherDirectlyResponsiblePerson : FactStatus) :
    ((article43.expected unitWithoutAuthorityIllegallyApproved exceedingAuthorityIllegallyApproved approvedNotPerMarineZoning directlyResponsibleSupervisor otherDirectlyResponsiblePerson).firstTrigger = .established ↔
        ((unitWithoutAuthorityIllegallyApproved = .established ∨ exceedingAuthorityIllegallyApproved = .established) ∨ approvedNotPerMarineZoning = .established)) ∧
      ((article43.expected unitWithoutAuthorityIllegallyApproved exceedingAuthorityIllegallyApproved approvedNotPerMarineZoning directlyResponsibleSupervisor otherDirectlyResponsiblePerson).secondTrigger = .established ↔
        (((unitWithoutAuthorityIllegallyApproved = .established ∨ exceedingAuthorityIllegallyApproved = .established) ∨ approvedNotPerMarineZoning = .established) ∧ (directlyResponsibleSupervisor = .established ∨ otherDirectlyResponsiblePerson = .established))) := by
  simp [article43, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article44 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := ⟨⟨.registered "cn_07_013", "2002-01-01", 44, "1"⟩, "违反本法第二十三条规定，阻挠、妨害海域使用权人依法使用海域的，海域使用权人可以请求海洋行政主管部门排除妨害，也可以依法向人民法院提起诉讼；造成损失的，可以依法请求损害赔偿。"⟩
     methods := [.literal]
     conclusion := "违反本法第二十三条规定，阻挠或者妨害海域使用权人依法使用海域时，海域使用权人触发可以请求海洋行政主管部门排除妨害，也可以依法向人民法院提起诉讼；造成损失时，另触发可以依法请求损害赔偿。"
     scopeNote := "只核第44条请求海洋行政主管部门排除妨害、依法向人民法院提起诉讼、依法请求损害赔偿三项，依次为第一至第三项结论；阻挠与妨害逐项独立入参，造成损失未定时只影响第三项，损害赔偿的数额不在本结论内。"
     externalFacts := ["是否违反本法第二十三条规定", "是否阻挠海域使用权人依法使用海域", "是否妨害海域使用权人依法使用海域", "是否造成损失"] },
   fun violatesArticle23 obstructedSeaUse hinderedSeaUse causedLoss => ⟨(violatesArticle23.and (obstructedSeaUse.or hinderedSeaUse)), (violatesArticle23.and (obstructedSeaUse.or hinderedSeaUse)), ((violatesArticle23.and (obstructedSeaUse.or hinderedSeaUse)).and causedLoss)⟩⟩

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

theorem article44_characterization (violatesArticle23 : FactStatus) (obstructedSeaUse : FactStatus) (hinderedSeaUse : FactStatus) (causedLoss : FactStatus) :
    ((article44.expected violatesArticle23 obstructedSeaUse hinderedSeaUse causedLoss).firstTrigger = .established ↔
        (violatesArticle23 = .established ∧ (obstructedSeaUse = .established ∨ hinderedSeaUse = .established))) ∧
      ((article44.expected violatesArticle23 obstructedSeaUse hinderedSeaUse causedLoss).secondTrigger = .established ↔
        (violatesArticle23 = .established ∧ (obstructedSeaUse = .established ∨ hinderedSeaUse = .established))) ∧
      ((article44.expected violatesArticle23 obstructedSeaUse hinderedSeaUse causedLoss).thirdTrigger = .established ↔
        ((violatesArticle23 = .established ∧ (obstructedSeaUse = .established ∨ hinderedSeaUse = .established)) ∧ causedLoss = .established)) := by
  simp [article44, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article49 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := ⟨⟨.registered "cn_07_013", "2002-01-01", 49, "1"⟩, "违反本法规定，拒不接受海洋行政主管部门监督检查、不如实反映情况或者不提供有关资料的，责令限期改正，给予警告，可以并处二万元以下的罚款。"⟩
     methods := [.literal]
     conclusion := "违反本法规定，拒不接受海洋行政主管部门监督检查、不如实反映情况或者不提供有关资料时，触发责令限期改正、给予警告，并触发可以并处二万元以下的罚款。"
     scopeNote := "只核第49条责令限期改正、给予警告、可以并处二万元以下罚款三项，依次为第一至第三项结论；三种行为逐项独立入参，罚款为可以并处、是否实际并处属裁量，拟定罚款金额是否在二万元以下另由 article49Fine 核对。"
     externalFacts := ["是否违反本法规定", "是否拒不接受海洋行政主管部门监督检查", "是否不如实反映情况", "是否不提供有关资料"] },
   fun violatesThisLaw refusedSupervisionInspection untruthfulReport failedToProvideMaterials => ⟨(violatesThisLaw.and ((refusedSupervisionInspection.or untruthfulReport).or failedToProvideMaterials)), (violatesThisLaw.and ((refusedSupervisionInspection.or untruthfulReport).or failedToProvideMaterials)), (violatesThisLaw.and ((refusedSupervisionInspection.or untruthfulReport).or failedToProvideMaterials))⟩⟩

theorem article49_established :
    (article49.expected .established .established .established .established).firstTrigger = .established ∧
      (article49.expected .established .established .established .established).secondTrigger = .established ∧
      (article49.expected .established .established .established .established).thirdTrigger = .established := by
  decide

theorem article49_gates :
    (article49.expected .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article49.expected .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article49.expected .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article49.expected .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article49.expected .negated .negated .negated .negated).secondTrigger = .negated ∧
      (article49.expected .negated .negated .negated .negated).thirdTrigger = .negated := by
  decide

theorem article49_characterization (violatesThisLaw : FactStatus) (refusedSupervisionInspection : FactStatus) (untruthfulReport : FactStatus) (failedToProvideMaterials : FactStatus) :
    ((article49.expected violatesThisLaw refusedSupervisionInspection untruthfulReport failedToProvideMaterials).firstTrigger = .established ↔
        (violatesThisLaw = .established ∧ ((refusedSupervisionInspection = .established ∨ untruthfulReport = .established) ∨ failedToProvideMaterials = .established))) ∧
      ((article49.expected violatesThisLaw refusedSupervisionInspection untruthfulReport failedToProvideMaterials).secondTrigger = .established ↔
        (violatesThisLaw = .established ∧ ((refusedSupervisionInspection = .established ∨ untruthfulReport = .established) ∨ failedToProvideMaterials = .established))) ∧
      ((article49.expected violatesThisLaw refusedSupervisionInspection untruthfulReport failedToProvideMaterials).thirdTrigger = .established ↔
        (violatesThisLaw = .established ∧ ((refusedSupervisionInspection = .established ∨ untruthfulReport = .established) ∨ failedToProvideMaterials = .established))) := by
  simp [article49, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article49Fine :
    LegalModel (Int → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_013", "2002-01-01", 49, "1"⟩, "可以并处二万元以下的罚款"⟩
     methods := [.literal]
     conclusion := "拟定罚款为正数且不超过二万元时，幅度合规确立；恰为二万元在内，超过二万元一分即出界。"
     scopeNote := "只核第49条可以并处二万元以下罚款的金额上限；拟定罚款以人民币分整数入参，负数保留未定、不落入否定分支，零表示未拟定罚款、不编码为合规罚款，是否实际并处属裁量、不在本结论内。"
     externalFacts := ["拟定罚款金额（人民币分）"] },
   fun fineCents =>
     if fineCents < 0 then .undetermined
     else if 0 < fineCents ∧ fineCents ≤ 2000000 then .established else .negated⟩

theorem article49Fine_established :
    article49Fine.expected 1 = .established ∧
      article49Fine.expected 2000000 = .established := by
  decide

theorem article49Fine_gates :
    article49Fine.expected 0 = .negated ∧
      article49Fine.expected 2000001 = .negated ∧
      article49Fine.expected (-1) = .undetermined := by
  decide

theorem article49Fine_characterization (fineCents : Int) (hfine : 0 ≤ fineCents) :
    article49Fine.expected fineCents = .established ↔
      0 < fineCents ∧ fineCents ≤ 2000000 := by
  have h : ¬ fineCents < 0 := by omega
  by_cases hc : 0 < fineCents ∧ fineCents ≤ 2000000 <;>
    simp [article49Fine, h, hc]

@[legal_model] def article50 :
    LegalModel (FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_07_013", "2002-01-01", 50, "1"⟩, "本法规定的行政处罚，由县级以上人民政府海洋行政主管部门依据职权决定。但是，本法已对处罚机关作出规定的除外。"⟩
     methods := [.literal]
     conclusion := "本法规定的行政处罚，在本法未对处罚机关作出规定时，触发由县级以上人民政府海洋行政主管部门依据职权决定；本法已对处罚机关作出规定时，触发除外情形、不适用前项的决定机关规则。"
     scopeNote := "只核第50条县级以上人民政府海洋行政主管部门依据职权决定（第一项结论）与本法已对处罚机关作出规定时的除外情形（第二项结论）；除外情形下具体由何机关决定须看作出规定的条款、不在本结论内，已规定事实未定时两项均保留未定、不塌陷为否定。"
     externalFacts := ["是否为本法规定的行政处罚", "本法是否已对处罚机关作出规定"] },
   fun penaltyUnderThisLaw penaltyAuthorityAlreadySpecified => ⟨(penaltyUnderThisLaw.and (penaltyAuthorityAlreadySpecified.not)), (penaltyUnderThisLaw.and penaltyAuthorityAlreadySpecified)⟩⟩

theorem article50_established :
    (article50.expected .established .negated).firstTrigger = .established ∧
      (article50.expected .established .established).secondTrigger = .established := by
  decide

theorem article50_gates :
    (article50.expected .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article50.expected .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article50.expected .negated .negated).firstTrigger = .negated ∧
      (article50.expected .negated .negated).secondTrigger = .negated := by
  decide

theorem article50_characterization (penaltyUnderThisLaw : FactStatus) (penaltyAuthorityAlreadySpecified : FactStatus) :
    ((article50.expected penaltyUnderThisLaw penaltyAuthorityAlreadySpecified).firstTrigger = .established ↔
        (penaltyUnderThisLaw = .established ∧ penaltyAuthorityAlreadySpecified = .negated)) ∧
      ((article50.expected penaltyUnderThisLaw penaltyAuthorityAlreadySpecified).secondTrigger = .established ↔
        (penaltyUnderThisLaw = .established ∧ penaltyAuthorityAlreadySpecified = .established)) := by
  simp [article50, factStatus_and_established_iff, factStatus_not_established_iff]

@[legal_model] def article51 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_07_013", "2002-01-01", 51, "1"⟩, "国务院海洋行政主管部门和县级以上地方人民政府违反本法规定颁发海域使用权证书，或者颁发海域使用权证书后不进行监督管理，或者发现违法行为不予查处的，对直接负责的主管人员和其他直接责任人员，依法给予行政处分；徇私舞弊、滥用职权或者玩忽职守构成犯罪的，依法追究刑事责任。"⟩
     methods := [.literal]
     conclusion := "国务院海洋行政主管部门或者县级以上地方人民政府违反本法规定颁发海域使用权证书、颁发后不进行监督管理，或者发现违法行为不予查处时，对直接负责的主管人员和其他直接责任人员触发依法给予行政处分；上述人员徇私舞弊、滥用职权或者玩忽职守构成犯罪时，另触发依法追究刑事责任。"
     scopeNote := "只核第51条依法给予行政处分、依法追究刑事责任两项，依次为第一、第二项结论；两类主体、三种违法情形、两类责任人员、徇私舞弊与滥用职权与玩忽职守逐项独立入参，构成犯罪未定时只影响第二项，行政处分种类、罪名与刑罚不在本结论内；第二项以两类责任人员为门控属解释取舍，待法学复核。"
     externalFacts := ["主体是否为国务院海洋行政主管部门", "主体是否为县级以上地方人民政府", "是否违反本法规定颁发海域使用权证书", "是否颁发海域使用权证书后不进行监督管理", "是否发现违法行为不予查处", "是否为直接负责的主管人员", "是否为其他直接责任人员", "是否徇私舞弊", "是否滥用职权", "是否玩忽职守", "是否构成犯罪"] },
   fun subjectStateCouncilMarineDepartment subjectCountyOrAboveLocalGovernment issuedCertificateInViolation noSupervisionAfterIssuing failedToInvestigateDiscoveredViolation directlyResponsibleSupervisor otherDirectlyResponsiblePerson practicedFavoritism abusedPower neglectedDuty constitutesCrime => ⟨(((subjectStateCouncilMarineDepartment.or subjectCountyOrAboveLocalGovernment).and ((issuedCertificateInViolation.or noSupervisionAfterIssuing).or failedToInvestigateDiscoveredViolation)).and (directlyResponsibleSupervisor.or otherDirectlyResponsiblePerson)), ((((subjectStateCouncilMarineDepartment.or subjectCountyOrAboveLocalGovernment).and ((issuedCertificateInViolation.or noSupervisionAfterIssuing).or failedToInvestigateDiscoveredViolation)).and (directlyResponsibleSupervisor.or otherDirectlyResponsiblePerson)).and (((practicedFavoritism.or abusedPower).or neglectedDuty).and constitutesCrime))⟩⟩

theorem article51_established :
    (article51.expected .established .established .established .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article51.expected .established .established .established .established .established .established .established .established .established .established .established).secondTrigger = .established := by
  decide

theorem article51_gates :
    (article51.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article51.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article51.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article51.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated).secondTrigger = .negated := by
  decide

theorem article51_characterization (subjectStateCouncilMarineDepartment : FactStatus) (subjectCountyOrAboveLocalGovernment : FactStatus) (issuedCertificateInViolation : FactStatus) (noSupervisionAfterIssuing : FactStatus) (failedToInvestigateDiscoveredViolation : FactStatus) (directlyResponsibleSupervisor : FactStatus) (otherDirectlyResponsiblePerson : FactStatus) (practicedFavoritism : FactStatus) (abusedPower : FactStatus) (neglectedDuty : FactStatus) (constitutesCrime : FactStatus) :
    ((article51.expected subjectStateCouncilMarineDepartment subjectCountyOrAboveLocalGovernment issuedCertificateInViolation noSupervisionAfterIssuing failedToInvestigateDiscoveredViolation directlyResponsibleSupervisor otherDirectlyResponsiblePerson practicedFavoritism abusedPower neglectedDuty constitutesCrime).firstTrigger = .established ↔
        (((subjectStateCouncilMarineDepartment = .established ∨ subjectCountyOrAboveLocalGovernment = .established) ∧ ((issuedCertificateInViolation = .established ∨ noSupervisionAfterIssuing = .established) ∨ failedToInvestigateDiscoveredViolation = .established)) ∧ (directlyResponsibleSupervisor = .established ∨ otherDirectlyResponsiblePerson = .established))) ∧
      ((article51.expected subjectStateCouncilMarineDepartment subjectCountyOrAboveLocalGovernment issuedCertificateInViolation noSupervisionAfterIssuing failedToInvestigateDiscoveredViolation directlyResponsibleSupervisor otherDirectlyResponsiblePerson practicedFavoritism abusedPower neglectedDuty constitutesCrime).secondTrigger = .established ↔
        ((((subjectStateCouncilMarineDepartment = .established ∨ subjectCountyOrAboveLocalGovernment = .established) ∧ ((issuedCertificateInViolation = .established ∨ noSupervisionAfterIssuing = .established) ∨ failedToInvestigateDiscoveredViolation = .established)) ∧ (directlyResponsibleSupervisor = .established ∨ otherDirectlyResponsiblePerson = .established)) ∧ (((practicedFavoritism = .established ∨ abusedPower = .established) ∨ neglectedDuty = .established) ∧ constitutesCrime = .established))) := by
  simp [article51, factStatus_or_established_iff, factStatus_and_established_iff]

end CnLaw.Semantics.Ecology.SeaUseRights.PenaltyTriggers
