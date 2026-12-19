import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国水土保持法》第48、49、50、52、53、54、55、57条 · 法律责任触发、罚款幅度与处置分流

2010年12月25日修订、2011年3月1日施行本（版本键
2011-03-01），全法共60条。原文逐字核对仓库固定镜像的
逐条规范层（CnLawNational.N.Ecology.S009）。

本专题只核八条：第48条崩塌滑坡危险区与泥石流易发区
取土挖砂采石等的责令停止、没收违法所得与个人、单位
两档罚款；第49条陡坡地与植物保护带开垦开发的责令
停止、补救措施与按面积罚款；第50条毁林、毁草开垦
转致森林法、草原法处罚；第52条林区采伐不采取防止
水土流失措施的限期改正、补救与按面积罚款；第53条
水土保持方案三类行为的责令停止、限期补办、逾期罚款
与处分；第54条设施未验收或验收不合格投产使用的
责令停止与罚款；第55条专门存放地以外倾倒的责令
停止、限期清理、按数量罚款与代为清理；第57条拒不
缴纳水土保持补偿费的限期缴纳、滞纳金与三倍以下
罚款。既有登记第51条不重证；在审工作已覆盖的第41、
43、45、47、56、58条不在本专题内；第59条负责机构、
第60条施行不在本专题内，施行条款不另写本地日期比较。

并列行为、并列主体、并列处置逐项独立入参；造成水土
流失、逾期不补办手续、逾期仍不清理、逾期不缴纳等
附加事实未定时只影响依赖该事实的结论，未定不塌陷为
否定、也不污染无关结论，强三值析取中任一分支确立时
结论即确立。金额一律以人民币分整数计，面积以整平方
米、倾倒数量以整立方米整数计，负数保留未定或无结果、
不落入否定分支。多项结论依次对应各模型结论与范围
说明列明的顺序。
-/

namespace CnLaw.Semantics.Ecology.SoilWaterConservation.PenaltyTriggers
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


@[legal_model] def article48 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := ⟨⟨.registered "cn_07_009", "2011-03-01", 48, "1"⟩, "违反本法规定，在崩塌、滑坡危险区或者泥石流易发区从事取土、挖砂、采石等可能造成水土流失的活动的，由县级以上地方人民政府水行政主管部门责令停止违法行为，没收违法所得，对个人处一千元以上一万元以下的罚款，对单位处二万元以上二十万元以下的罚款。"⟩
     methods := [.literal]
     conclusion := "违反本法规定，在崩塌、滑坡危险区或者泥石流易发区从事取土、挖砂、采石等可能造成水土流失的活动时，触发责令停止违法行为与没收违法所得；对个人另触发一千元以上一万元以下罚款，对单位另触发二万元以上二十万元以下罚款。"
     scopeNote := "只核第48条责令停止违法行为与没收违法所得（第一项结论）、对个人一千元以上一万元以下罚款（第二项结论）、对单位二万元以上二十万元以下罚款（第三项结论）；崩塌滑坡危险区与泥石流易发区、取土与挖砂与采石与等其他可能造成水土流失的活动、个人与单位逐项独立入参，罚款金额区间合规另由 article48Fine 核对，违法所得数额不在本结论内。"
     externalFacts := ["是否违反本法规定", "是否在崩塌、滑坡危险区", "是否在泥石流易发区", "是否从事取土活动", "是否从事挖砂活动", "是否从事采石活动", "是否从事等其他可能造成水土流失的活动", "主体是否为个人", "主体是否为单位"] },
   fun violatesThisLaw inCollapseOrLandslideDangerZone inDebrisFlowProneZone takingSoil diggingSand quarrying otherActivityPossiblyCausingSoilErosion subjectIsIndividual subjectIsUnit => ⟨(violatesThisLaw.and ((inCollapseOrLandslideDangerZone.or inDebrisFlowProneZone).and ((takingSoil.or diggingSand).or (quarrying.or otherActivityPossiblyCausingSoilErosion)))), ((violatesThisLaw.and ((inCollapseOrLandslideDangerZone.or inDebrisFlowProneZone).and ((takingSoil.or diggingSand).or (quarrying.or otherActivityPossiblyCausingSoilErosion)))).and subjectIsIndividual), ((violatesThisLaw.and ((inCollapseOrLandslideDangerZone.or inDebrisFlowProneZone).and ((takingSoil.or diggingSand).or (quarrying.or otherActivityPossiblyCausingSoilErosion)))).and subjectIsUnit)⟩⟩

theorem article48_established :
    (article48.expected .established .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article48.expected .established .established .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article48.expected .established .established .established .established .established .established .established .established .established).thirdTrigger = .established := by
  decide

theorem article48_gates :
    (article48.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article48.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article48.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article48.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article48.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated).secondTrigger = .negated ∧
      (article48.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated).thirdTrigger = .negated := by
  decide

theorem article48_characterization (violatesThisLaw : FactStatus) (inCollapseOrLandslideDangerZone : FactStatus) (inDebrisFlowProneZone : FactStatus) (takingSoil : FactStatus) (diggingSand : FactStatus) (quarrying : FactStatus) (otherActivityPossiblyCausingSoilErosion : FactStatus) (subjectIsIndividual : FactStatus) (subjectIsUnit : FactStatus) :
    ((article48.expected violatesThisLaw inCollapseOrLandslideDangerZone inDebrisFlowProneZone takingSoil diggingSand quarrying otherActivityPossiblyCausingSoilErosion subjectIsIndividual subjectIsUnit).firstTrigger = .established ↔
        (violatesThisLaw = .established ∧ ((inCollapseOrLandslideDangerZone = .established ∨ inDebrisFlowProneZone = .established) ∧ ((takingSoil = .established ∨ diggingSand = .established) ∨ (quarrying = .established ∨ otherActivityPossiblyCausingSoilErosion = .established))))) ∧
      ((article48.expected violatesThisLaw inCollapseOrLandslideDangerZone inDebrisFlowProneZone takingSoil diggingSand quarrying otherActivityPossiblyCausingSoilErosion subjectIsIndividual subjectIsUnit).secondTrigger = .established ↔
        ((violatesThisLaw = .established ∧ ((inCollapseOrLandslideDangerZone = .established ∨ inDebrisFlowProneZone = .established) ∧ ((takingSoil = .established ∨ diggingSand = .established) ∨ (quarrying = .established ∨ otherActivityPossiblyCausingSoilErosion = .established)))) ∧ subjectIsIndividual = .established)) ∧
      ((article48.expected violatesThisLaw inCollapseOrLandslideDangerZone inDebrisFlowProneZone takingSoil diggingSand quarrying otherActivityPossiblyCausingSoilErosion subjectIsIndividual subjectIsUnit).thirdTrigger = .established ↔
        ((violatesThisLaw = .established ∧ ((inCollapseOrLandslideDangerZone = .established ∨ inDebrisFlowProneZone = .established) ∧ ((takingSoil = .established ∨ diggingSand = .established) ∨ (quarrying = .established ∨ otherActivityPossiblyCausingSoilErosion = .established)))) ∧ subjectIsUnit = .established)) := by
  simp [article48, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article48Fine :
    LegalModel (Int → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_07_009", "2011-03-01", 48, "1"⟩, "对个人处一千元以上一万元以下的罚款，对单位处二万元以上二十万元以下的罚款"⟩
     methods := [.literal]
     conclusion := "拟定罚款在一千元以上一万元以下时，对个人幅度合规确立；拟定罚款在二万元以上二十万元以下时，对单位幅度合规确立；两区间不重叠，一万元至二万元之间两项均不合规。"
     scopeNote := "只核第48条对个人与对单位两档罚款区间的金额合规，依次为第一、第二项结论；拟定罚款以人民币分整数入参，负数保留未定、不落入否定分支，区间含本数，是否实际处罚及对何主体处罚不在本结论内。"
     externalFacts := ["拟定罚款金额（人民币分）"] },
   fun fineCents =>
     if fineCents < 0 then ⟨.undetermined, .undetermined⟩
     else ⟨if 100000 ≤ fineCents ∧ fineCents ≤ 1000000
         then .established else .negated,
       if 2000000 ≤ fineCents ∧ fineCents ≤ 20000000
         then .established else .negated⟩⟩

theorem article48Fine_established :
    (article48Fine.expected 100000).firstTrigger = .established ∧
      (article48Fine.expected 1000000).firstTrigger = .established ∧
      (article48Fine.expected 2000000).secondTrigger = .established ∧
      (article48Fine.expected 20000000).secondTrigger = .established := by
  decide

theorem article48Fine_gates :
    (article48Fine.expected 99999).firstTrigger = .negated ∧
      (article48Fine.expected 1000001).firstTrigger = .negated ∧
      (article48Fine.expected 1500000).firstTrigger = .negated ∧
      (article48Fine.expected 1500000).secondTrigger = .negated ∧
      (article48Fine.expected 1999999).secondTrigger = .negated ∧
      (article48Fine.expected 20000001).secondTrigger = .negated ∧
      (article48Fine.expected 0).firstTrigger = .negated ∧
      (article48Fine.expected 0).secondTrigger = .negated ∧
      (article48Fine.expected (-1)).firstTrigger = .undetermined ∧
      (article48Fine.expected (-1)).secondTrigger = .undetermined := by
  decide

theorem article48Fine_characterization (fineCents : Int) (hfine : 0 ≤ fineCents) :
    ((article48Fine.expected fineCents).firstTrigger = .established ↔
        100000 ≤ fineCents ∧ fineCents ≤ 1000000) ∧
      ((article48Fine.expected fineCents).secondTrigger = .established ↔
        2000000 ≤ fineCents ∧ fineCents ≤ 20000000) := by
  have h : ¬ fineCents < 0 := by omega
  by_cases h1 : 100000 ≤ fineCents ∧ fineCents ≤ 1000000 <;>
    by_cases h2 : 2000000 ≤ fineCents ∧ fineCents ≤ 20000000 <;>
    simp [article48Fine, h, h1, h2]

@[legal_model] def article49 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := ⟨⟨.registered "cn_07_009", "2011-03-01", 49, "1"⟩, "违反本法规定，在禁止开垦坡度以上陡坡地开垦种植农作物，或者在禁止开垦、开发的植物保护带内开垦、开发的，由县级以上地方人民政府水行政主管部门责令停止违法行为，采取退耕、恢复植被等补救措施；按照开垦或者开发面积，可以对个人处每平方米二元以下的罚款、对单位处每平方米十元以下的罚款。"⟩
     methods := [.literal]
     conclusion := "违反本法规定，在禁止开垦坡度以上陡坡地开垦种植农作物，或者在禁止开垦、开发的植物保护带内开垦、开发时，触发责令停止违法行为，触发采取退耕、恢复植被等补救措施，并触发可以按照开垦或者开发面积对个人处每平方米二元以下、对单位处每平方米十元以下的罚款。"
     scopeNote := "只核第49条责令停止违法行为（第一项结论）、采取退耕恢复植被等补救措施（第二项结论）、可以按面积罚款（第三项结论）；陡坡地开垦种植农作物、植物保护带内开垦、植物保护带内开发逐项独立入参，罚款为可以处、是否实际处属裁量，按面积上限另由 article49Fine 核对，禁止开垦坡度的具体数值不在本结论内。"
     externalFacts := ["是否违反本法规定", "是否在禁止开垦坡度以上陡坡地开垦种植农作物", "是否在禁止开垦、开发的植物保护带内开垦", "是否在禁止开垦、开发的植物保护带内开发"] },
   fun violatesThisLaw reclaimedSteepSlopeForCrops reclaimedInPlantProtectionBelt developedInPlantProtectionBelt => ⟨(violatesThisLaw.and (reclaimedSteepSlopeForCrops.or (reclaimedInPlantProtectionBelt.or developedInPlantProtectionBelt))), (violatesThisLaw.and (reclaimedSteepSlopeForCrops.or (reclaimedInPlantProtectionBelt.or developedInPlantProtectionBelt))), (violatesThisLaw.and (reclaimedSteepSlopeForCrops.or (reclaimedInPlantProtectionBelt.or developedInPlantProtectionBelt)))⟩⟩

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

theorem article49_characterization (violatesThisLaw : FactStatus) (reclaimedSteepSlopeForCrops : FactStatus) (reclaimedInPlantProtectionBelt : FactStatus) (developedInPlantProtectionBelt : FactStatus) :
    ((article49.expected violatesThisLaw reclaimedSteepSlopeForCrops reclaimedInPlantProtectionBelt developedInPlantProtectionBelt).firstTrigger = .established ↔
        (violatesThisLaw = .established ∧ (reclaimedSteepSlopeForCrops = .established ∨ (reclaimedInPlantProtectionBelt = .established ∨ developedInPlantProtectionBelt = .established)))) ∧
      ((article49.expected violatesThisLaw reclaimedSteepSlopeForCrops reclaimedInPlantProtectionBelt developedInPlantProtectionBelt).secondTrigger = .established ↔
        (violatesThisLaw = .established ∧ (reclaimedSteepSlopeForCrops = .established ∨ (reclaimedInPlantProtectionBelt = .established ∨ developedInPlantProtectionBelt = .established)))) ∧
      ((article49.expected violatesThisLaw reclaimedSteepSlopeForCrops reclaimedInPlantProtectionBelt developedInPlantProtectionBelt).thirdTrigger = .established ↔
        (violatesThisLaw = .established ∧ (reclaimedSteepSlopeForCrops = .established ∨ (reclaimedInPlantProtectionBelt = .established ∨ developedInPlantProtectionBelt = .established)))) := by
  simp [article49, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article49Fine :
    LegalModel (Int → Int → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_07_009", "2011-03-01", 49, "1"⟩, "按照开垦或者开发面积，可以对个人处每平方米二元以下的罚款、对单位处每平方米十元以下的罚款"⟩
     methods := [.literal]
     conclusion := "拟定罚款为正数且不超过开垦或者开发面积每平方米二元时，对个人幅度合规确立；拟定罚款为正数且不超过每平方米十元时，对单位幅度合规确立。"
     scopeNote := "只核第49条按面积罚款上限，依次为对个人、对单位两项结论；面积以整平方米整数、拟定罚款以人民币分整数入参，任一为负数保留未定、不落入否定分支，面积为零或拟定罚款为零时不编码为合规罚款，不足一平方米面积的核定与是否实际处罚不在本结论内。"
     externalFacts := ["开垦或者开发面积（整平方米）", "拟定罚款金额（人民币分）"] },
   fun areaSqm fineCents =>
     if areaSqm < 0 ∨ fineCents < 0 then ⟨.undetermined, .undetermined⟩
     else ⟨if 0 < fineCents ∧ fineCents ≤ 200 * areaSqm
         then .established else .negated,
       if 0 < fineCents ∧ fineCents ≤ 1000 * areaSqm
         then .established else .negated⟩⟩

theorem article49Fine_established :
    (article49Fine.expected 10 2000).firstTrigger = .established ∧
      (article49Fine.expected 10 10000).secondTrigger = .established ∧
      (article49Fine.expected 1 1).firstTrigger = .established := by
  decide

theorem article49Fine_gates :
    (article49Fine.expected 10 2001).firstTrigger = .negated ∧
      (article49Fine.expected 10 10001).secondTrigger = .negated ∧
      (article49Fine.expected 0 1).firstTrigger = .negated ∧
      (article49Fine.expected 0 1).secondTrigger = .negated ∧
      (article49Fine.expected 10 0).firstTrigger = .negated ∧
      (article49Fine.expected 10 0).secondTrigger = .negated ∧
      (article49Fine.expected (-1) 100).firstTrigger = .undetermined ∧
      (article49Fine.expected (-1) 100).secondTrigger = .undetermined ∧
      (article49Fine.expected 10 (-1)).firstTrigger = .undetermined ∧
      (article49Fine.expected 10 (-1)).secondTrigger = .undetermined := by
  decide

theorem article49Fine_characterization (areaSqm fineCents : Int) (harea : 0 ≤ areaSqm) (hfine : 0 ≤ fineCents) :
    ((article49Fine.expected areaSqm fineCents).firstTrigger = .established ↔
        0 < fineCents ∧ fineCents ≤ 200 * areaSqm) ∧
      ((article49Fine.expected areaSqm fineCents).secondTrigger = .established ↔
        0 < fineCents ∧ fineCents ≤ 1000 * areaSqm) := by
  have h : ¬ (areaSqm < 0 ∨ fineCents < 0) := by omega
  by_cases h1 : 0 < fineCents ∧ fineCents ≤ 200 * areaSqm <;>
    by_cases h2 : 0 < fineCents ∧ fineCents ≤ 1000 * areaSqm <;>
    simp [article49Fine, h, h1, h2]

@[legal_model] def article50 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_07_009", "2011-03-01", 50, "1"⟩, "违反本法规定，毁林、毁草开垦的，依照《中华人民共和国森林法》、《中华人民共和国草原法》的有关规定处罚。"⟩
     methods := [.literal]
     conclusion := "违反本法规定毁林开垦时，触发依照《中华人民共和国森林法》的有关规定处罚；违反本法规定毁草开垦时，触发依照《中华人民共和国草原法》的有关规定处罚。"
     scopeNote := "只核第50条毁林开垦转致森林法处罚（第一项结论）与毁草开垦转致草原法处罚（第二项结论）；毁林开垦与毁草开垦逐项独立入参，两法具体处罚种类与幅度须看被转致条款、不在本结论内。"
     externalFacts := ["是否违反本法规定", "是否毁林开垦", "是否毁草开垦"] },
   fun violatesThisLaw destroyedForestToReclaim destroyedGrasslandToReclaim => ⟨(violatesThisLaw.and destroyedForestToReclaim), (violatesThisLaw.and destroyedGrasslandToReclaim)⟩⟩

theorem article50_established :
    (article50.expected .established .established .established).firstTrigger = .established ∧
      (article50.expected .established .established .established).secondTrigger = .established := by
  decide

theorem article50_gates :
    (article50.expected .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article50.expected .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article50.expected .negated .negated .negated).firstTrigger = .negated ∧
      (article50.expected .negated .negated .negated).secondTrigger = .negated := by
  decide

theorem article50_characterization (violatesThisLaw : FactStatus) (destroyedForestToReclaim : FactStatus) (destroyedGrasslandToReclaim : FactStatus) :
    ((article50.expected violatesThisLaw destroyedForestToReclaim destroyedGrasslandToReclaim).firstTrigger = .established ↔
        (violatesThisLaw = .established ∧ destroyedForestToReclaim = .established)) ∧
      ((article50.expected violatesThisLaw destroyedForestToReclaim destroyedGrasslandToReclaim).secondTrigger = .established ↔
        (violatesThisLaw = .established ∧ destroyedGrasslandToReclaim = .established)) := by
  simp [article50, factStatus_and_established_iff]

@[legal_model] def article52 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := ⟨⟨.registered "cn_07_009", "2011-03-01", 52, "1"⟩, "在林区采伐林木不依法采取防止水土流失措施的，由县级以上地方人民政府林业主管部门、水行政主管部门责令限期改正，采取补救措施；造成水土流失的，由水行政主管部门按照造成水土流失的面积处每平方米二元以上十元以下的罚款。"⟩
     methods := [.literal]
     conclusion := "在林区采伐林木不依法采取防止水土流失措施时，触发责令限期改正，触发采取补救措施；造成水土流失时，另触发按照造成水土流失的面积处每平方米二元以上十元以下罚款。"
     scopeNote := "只核第52条责令限期改正（第一项结论）、采取补救措施（第二项结论）、造成水土流失时按面积罚款（第三项结论）；造成水土流失未定时只影响第三项，按面积区间另由 article52Fine 核对，防止水土流失措施的具体内容不在本结论内。"
     externalFacts := ["是否在林区采伐林木", "是否不依法采取防止水土流失措施", "是否造成水土流失"] },
   fun loggingInForestArea failedToTakeSoilErosionPreventionMeasuresAsRequiredByLaw causedSoilErosion => ⟨(loggingInForestArea.and failedToTakeSoilErosionPreventionMeasuresAsRequiredByLaw), (loggingInForestArea.and failedToTakeSoilErosionPreventionMeasuresAsRequiredByLaw), ((loggingInForestArea.and failedToTakeSoilErosionPreventionMeasuresAsRequiredByLaw).and causedSoilErosion)⟩⟩

theorem article52_established :
    (article52.expected .established .established .established).firstTrigger = .established ∧
      (article52.expected .established .established .established).secondTrigger = .established ∧
      (article52.expected .established .established .established).thirdTrigger = .established := by
  decide

theorem article52_gates :
    (article52.expected .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article52.expected .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article52.expected .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article52.expected .negated .negated .negated).firstTrigger = .negated ∧
      (article52.expected .negated .negated .negated).secondTrigger = .negated ∧
      (article52.expected .negated .negated .negated).thirdTrigger = .negated := by
  decide

theorem article52_characterization (loggingInForestArea : FactStatus) (failedToTakeSoilErosionPreventionMeasuresAsRequiredByLaw : FactStatus) (causedSoilErosion : FactStatus) :
    ((article52.expected loggingInForestArea failedToTakeSoilErosionPreventionMeasuresAsRequiredByLaw causedSoilErosion).firstTrigger = .established ↔
        (loggingInForestArea = .established ∧ failedToTakeSoilErosionPreventionMeasuresAsRequiredByLaw = .established)) ∧
      ((article52.expected loggingInForestArea failedToTakeSoilErosionPreventionMeasuresAsRequiredByLaw causedSoilErosion).secondTrigger = .established ↔
        (loggingInForestArea = .established ∧ failedToTakeSoilErosionPreventionMeasuresAsRequiredByLaw = .established)) ∧
      ((article52.expected loggingInForestArea failedToTakeSoilErosionPreventionMeasuresAsRequiredByLaw causedSoilErosion).thirdTrigger = .established ↔
        ((loggingInForestArea = .established ∧ failedToTakeSoilErosionPreventionMeasuresAsRequiredByLaw = .established) ∧ causedSoilErosion = .established)) := by
  simp [article52, factStatus_and_established_iff]

@[legal_model] def article52Fine :
    LegalModel (Int → Int → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_009", "2011-03-01", 52, "1"⟩, "按照造成水土流失的面积处每平方米二元以上十元以下的罚款"⟩
     methods := [.literal]
     conclusion := "造成水土流失面积为正数且拟定罚款在该面积每平方米二元以上十元以下时，幅度合规确立。"
     scopeNote := "只核第52条按造成水土流失面积罚款的区间合规；面积以整平方米整数、拟定罚款以人民币分整数入参，任一为负数保留未定、不落入否定分支，面积为零时不编码为合规罚款，不足一平方米面积的核定不在本结论内。"
     externalFacts := ["造成水土流失的面积（整平方米）", "拟定罚款金额（人民币分）"] },
   fun areaSqm fineCents =>
     if areaSqm < 0 ∨ fineCents < 0 then .undetermined
     else if 0 < areaSqm ∧ 200 * areaSqm ≤ fineCents ∧ fineCents ≤ 1000 * areaSqm
         then .established else .negated⟩

theorem article52Fine_established :
    article52Fine.expected 10 2000 = .established ∧
      article52Fine.expected 10 10000 = .established ∧
      article52Fine.expected 1 200 = .established := by
  decide

theorem article52Fine_gates :
    article52Fine.expected 10 1999 = .negated ∧
      article52Fine.expected 10 10001 = .negated ∧
      article52Fine.expected 0 0 = .negated ∧
      article52Fine.expected 0 200 = .negated ∧
      article52Fine.expected (-1) 200 = .undetermined ∧
      article52Fine.expected 10 (-1) = .undetermined := by
  decide

theorem article52Fine_characterization (areaSqm fineCents : Int) (harea : 0 ≤ areaSqm) (hfine : 0 ≤ fineCents) :
    article52Fine.expected areaSqm fineCents = .established ↔
      0 < areaSqm ∧ 200 * areaSqm ≤ fineCents ∧ fineCents ≤ 1000 * areaSqm := by
  have h : ¬ (areaSqm < 0 ∨ fineCents < 0) := by omega
  by_cases hc : 0 < areaSqm ∧ 200 * areaSqm ≤ fineCents ∧ fineCents ≤ 1000 * areaSqm <;>
    simp [article52Fine, h, hc]

@[legal_model] def article53 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := ⟨⟨.registered "cn_07_009", "2011-03-01", 53, "1"⟩, "违反本法规定，有下列行为之一的，由县级以上人民政府水行政主管部门责令停止违法行为，限期补办手续；逾期不补办手续的，处五万元以上五十万元以下的罚款；对生产建设单位直接负责的主管人员和其他直接责任人员依法给予处分："⟩
     methods := [.literal]
     conclusion := "违反本法规定有第53条列举行为之一时，触发责令停止违法行为、限期补办手续；逾期不补办手续时，另触发五万元以上五十万元以下罚款；对生产建设单位直接负责的主管人员和其他直接责任人员另触发依法给予处分。"
     scopeNote := "只核第53条责令停止违法行为与限期补办手续（第一项结论）、逾期不补办手续的五万元以上五十万元以下罚款（第二项结论）、对直接负责的主管人员和其他直接责任人员依法给予处分（第三项结论）；三种列举行为、两类责任人员逐项独立入参，逾期不补办手续未定时只影响第二项，罚款区间另由 article53Fine 核对，处分具体种类不在本结论内；镜像条文以冒号结尾，列举项以外部事实逐项编码其完整限定。"
     externalFacts := ["是否违反本法规定", "是否依法应当编制水土保持方案的生产建设项目未编制水土保持方案或者编制的水土保持方案未经批准而开工建设", "是否生产建设项目的地点、规模发生重大变化，未补充、修改水土保持方案或者补充、修改的水土保持方案未经原审批机关批准", "是否水土保持方案实施过程中未经原审批机关批准对水土保持措施作出重大变更", "是否逾期不补办手续", "是否为生产建设单位直接负责的主管人员", "是否为其他直接责任人员"] },
   fun violatesThisLaw startedConstructionWithoutApprovedSoilWaterPlan majorChangeWithoutApprovedPlanRevision majorMeasureChangeWithoutOriginalApproval overdueFailedToCompleteProcedures directlyResponsibleSupervisor otherDirectlyResponsiblePerson => ⟨(violatesThisLaw.and ((startedConstructionWithoutApprovedSoilWaterPlan.or majorChangeWithoutApprovedPlanRevision).or majorMeasureChangeWithoutOriginalApproval)), ((violatesThisLaw.and ((startedConstructionWithoutApprovedSoilWaterPlan.or majorChangeWithoutApprovedPlanRevision).or majorMeasureChangeWithoutOriginalApproval)).and overdueFailedToCompleteProcedures), ((violatesThisLaw.and ((startedConstructionWithoutApprovedSoilWaterPlan.or majorChangeWithoutApprovedPlanRevision).or majorMeasureChangeWithoutOriginalApproval)).and (directlyResponsibleSupervisor.or otherDirectlyResponsiblePerson))⟩⟩

theorem article53_established :
    (article53.expected .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article53.expected .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article53.expected .established .established .established .established .established .established .established).thirdTrigger = .established := by
  decide

theorem article53_gates :
    (article53.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article53.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article53.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article53.expected .negated .negated .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article53.expected .negated .negated .negated .negated .negated .negated .negated).secondTrigger = .negated ∧
      (article53.expected .negated .negated .negated .negated .negated .negated .negated).thirdTrigger = .negated := by
  decide

theorem article53_characterization (violatesThisLaw : FactStatus) (startedConstructionWithoutApprovedSoilWaterPlan : FactStatus) (majorChangeWithoutApprovedPlanRevision : FactStatus) (majorMeasureChangeWithoutOriginalApproval : FactStatus) (overdueFailedToCompleteProcedures : FactStatus) (directlyResponsibleSupervisor : FactStatus) (otherDirectlyResponsiblePerson : FactStatus) :
    ((article53.expected violatesThisLaw startedConstructionWithoutApprovedSoilWaterPlan majorChangeWithoutApprovedPlanRevision majorMeasureChangeWithoutOriginalApproval overdueFailedToCompleteProcedures directlyResponsibleSupervisor otherDirectlyResponsiblePerson).firstTrigger = .established ↔
        (violatesThisLaw = .established ∧ ((startedConstructionWithoutApprovedSoilWaterPlan = .established ∨ majorChangeWithoutApprovedPlanRevision = .established) ∨ majorMeasureChangeWithoutOriginalApproval = .established))) ∧
      ((article53.expected violatesThisLaw startedConstructionWithoutApprovedSoilWaterPlan majorChangeWithoutApprovedPlanRevision majorMeasureChangeWithoutOriginalApproval overdueFailedToCompleteProcedures directlyResponsibleSupervisor otherDirectlyResponsiblePerson).secondTrigger = .established ↔
        ((violatesThisLaw = .established ∧ ((startedConstructionWithoutApprovedSoilWaterPlan = .established ∨ majorChangeWithoutApprovedPlanRevision = .established) ∨ majorMeasureChangeWithoutOriginalApproval = .established)) ∧ overdueFailedToCompleteProcedures = .established)) ∧
      ((article53.expected violatesThisLaw startedConstructionWithoutApprovedSoilWaterPlan majorChangeWithoutApprovedPlanRevision majorMeasureChangeWithoutOriginalApproval overdueFailedToCompleteProcedures directlyResponsibleSupervisor otherDirectlyResponsiblePerson).thirdTrigger = .established ↔
        ((violatesThisLaw = .established ∧ ((startedConstructionWithoutApprovedSoilWaterPlan = .established ∨ majorChangeWithoutApprovedPlanRevision = .established) ∨ majorMeasureChangeWithoutOriginalApproval = .established)) ∧ (directlyResponsibleSupervisor = .established ∨ otherDirectlyResponsiblePerson = .established))) := by
  simp [article53, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article53Fine :
    LegalModel (Int → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_009", "2011-03-01", 53, "1"⟩, "逾期不补办手续的，处五万元以上五十万元以下的罚款"⟩
     methods := [.literal]
     conclusion := "拟定罚款在五万元以上五十万元以下时，幅度合规确立；恰为五万元与五十万元均在内。"
     scopeNote := "只核第53条五万元以上五十万元以下罚款的金额区间；拟定罚款以人民币分整数入参，负数保留未定、不落入否定分支，区间含本数，是否实际处罚不在本结论内。"
     externalFacts := ["拟定罚款金额（人民币分）"] },
   fun fineCents =>
     if fineCents < 0 then .undetermined
     else if 5000000 ≤ fineCents ∧ fineCents ≤ 50000000
         then .established else .negated⟩

theorem article53Fine_established :
    article53Fine.expected 5000000 = .established ∧
      article53Fine.expected 50000000 = .established := by
  decide

theorem article53Fine_gates :
    article53Fine.expected 4999999 = .negated ∧
      article53Fine.expected 50000001 = .negated ∧
      article53Fine.expected 0 = .negated ∧
      article53Fine.expected (-1) = .undetermined := by
  decide

theorem article53Fine_characterization (fineCents : Int) (hfine : 0 ≤ fineCents) :
    article53Fine.expected fineCents = .established ↔
      5000000 ≤ fineCents ∧ fineCents ≤ 50000000 := by
  have h : ¬ fineCents < 0 := by omega
  by_cases hc : 5000000 ≤ fineCents ∧ fineCents ≤ 50000000 <;>
    simp [article53Fine, h, hc]

@[legal_model] def article54 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_07_009", "2011-03-01", 54, "1"⟩, "违反本法规定，水土保持设施未经验收或者验收不合格将生产建设项目投产使用的，由县级以上人民政府水行政主管部门责令停止生产或者使用，直至验收合格，并处五万元以上五十万元以下的罚款。"⟩
     methods := [.literal]
     conclusion := "违反本法规定，水土保持设施未经验收或者验收不合格将生产建设项目投产使用时，触发责令停止生产或者使用直至验收合格，并触发五万元以上五十万元以下罚款。"
     scopeNote := "只核第54条责令停止生产或者使用直至验收合格（第一项结论）与五万元以上五十万元以下罚款（第二项结论）；未经验收与验收不合格逐项独立入参，罚款区间另由 article54Fine 核对，验收合格的具体标准不在本结论内。"
     externalFacts := ["是否违反本法规定", "是否水土保持设施未经验收", "是否水土保持设施验收不合格", "是否将生产建设项目投产使用"] },
   fun violatesThisLaw soilWaterFacilitiesNotAccepted soilWaterFacilitiesFailedAcceptance putProjectIntoProductionOrUse => ⟨(violatesThisLaw.and ((soilWaterFacilitiesNotAccepted.or soilWaterFacilitiesFailedAcceptance).and putProjectIntoProductionOrUse)), (violatesThisLaw.and ((soilWaterFacilitiesNotAccepted.or soilWaterFacilitiesFailedAcceptance).and putProjectIntoProductionOrUse))⟩⟩

theorem article54_established :
    (article54.expected .established .established .established .established).firstTrigger = .established ∧
      (article54.expected .established .established .established .established).secondTrigger = .established := by
  decide

theorem article54_gates :
    (article54.expected .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article54.expected .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article54.expected .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article54.expected .negated .negated .negated .negated).secondTrigger = .negated := by
  decide

theorem article54_characterization (violatesThisLaw : FactStatus) (soilWaterFacilitiesNotAccepted : FactStatus) (soilWaterFacilitiesFailedAcceptance : FactStatus) (putProjectIntoProductionOrUse : FactStatus) :
    ((article54.expected violatesThisLaw soilWaterFacilitiesNotAccepted soilWaterFacilitiesFailedAcceptance putProjectIntoProductionOrUse).firstTrigger = .established ↔
        (violatesThisLaw = .established ∧ ((soilWaterFacilitiesNotAccepted = .established ∨ soilWaterFacilitiesFailedAcceptance = .established) ∧ putProjectIntoProductionOrUse = .established))) ∧
      ((article54.expected violatesThisLaw soilWaterFacilitiesNotAccepted soilWaterFacilitiesFailedAcceptance putProjectIntoProductionOrUse).secondTrigger = .established ↔
        (violatesThisLaw = .established ∧ ((soilWaterFacilitiesNotAccepted = .established ∨ soilWaterFacilitiesFailedAcceptance = .established) ∧ putProjectIntoProductionOrUse = .established))) := by
  simp [article54, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article54Fine :
    LegalModel (Int → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_009", "2011-03-01", 54, "1"⟩, "并处五万元以上五十万元以下的罚款"⟩
     methods := [.literal]
     conclusion := "拟定罚款在五万元以上五十万元以下时，幅度合规确立；恰为五万元与五十万元均在内。"
     scopeNote := "只核第54条五万元以上五十万元以下罚款的金额区间；拟定罚款以人民币分整数入参，负数保留未定、不落入否定分支，区间含本数，是否实际处罚不在本结论内。"
     externalFacts := ["拟定罚款金额（人民币分）"] },
   fun fineCents =>
     if fineCents < 0 then .undetermined
     else if 5000000 ≤ fineCents ∧ fineCents ≤ 50000000
         then .established else .negated⟩

theorem article54Fine_established :
    article54Fine.expected 5000000 = .established ∧
      article54Fine.expected 50000000 = .established := by
  decide

theorem article54Fine_gates :
    article54Fine.expected 4999999 = .negated ∧
      article54Fine.expected 50000001 = .negated ∧
      article54Fine.expected 0 = .negated ∧
      article54Fine.expected (-1) = .undetermined := by
  decide

theorem article54Fine_characterization (fineCents : Int) (hfine : 0 ≤ fineCents) :
    article54Fine.expected fineCents = .established ↔
      5000000 ≤ fineCents ∧ fineCents ≤ 50000000 := by
  have h : ¬ fineCents < 0 := by omega
  by_cases hc : 5000000 ≤ fineCents ∧ fineCents ≤ 50000000 <;>
    simp [article54Fine, h, hc]

@[legal_model] def article55 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := ⟨⟨.registered "cn_07_009", "2011-03-01", 55, "1"⟩, "违反本法规定，在水土保持方案确定的专门存放地以外的区域倾倒砂、石、土、矸石、尾矿、废渣等的，由县级以上地方人民政府水行政主管部门责令停止违法行为，限期清理，按照倾倒数量处每立方米十元以上二十元以下的罚款；逾期仍不清理的，县级以上地方人民政府水行政主管部门可以指定有清理能力的单位代为清理，所需费用由违法行为人承担。"⟩
     methods := [.literal]
     conclusion := "违反本法规定，在水土保持方案确定的专门存放地以外的区域倾倒砂、石、土、矸石、尾矿、废渣等时，触发责令停止违法行为、限期清理，触发按照倾倒数量处每立方米十元以上二十元以下罚款；逾期仍不清理时，另触发可以指定有清理能力的单位代为清理且所需费用由违法行为人承担。"
     scopeNote := "只核第55条责令停止违法行为与限期清理（第一项结论）、按倾倒数量罚款（第二项结论）、逾期仍不清理时代为清理及费用承担（第三项结论）；逾期仍不清理未定时只影响第三项，代为清理为可以指定、是否实际指定属裁量，按数量区间另由 article55Fine 核对。"
     externalFacts := ["是否违反本法规定", "是否在水土保持方案确定的专门存放地以外的区域倾倒砂、石、土、矸石、尾矿、废渣等", "是否逾期仍不清理"] },
   fun violatesThisLaw dumpedOutsideDesignatedStorageArea overdueStillNotCleanedUp => ⟨(violatesThisLaw.and dumpedOutsideDesignatedStorageArea), (violatesThisLaw.and dumpedOutsideDesignatedStorageArea), ((violatesThisLaw.and dumpedOutsideDesignatedStorageArea).and overdueStillNotCleanedUp)⟩⟩

theorem article55_established :
    (article55.expected .established .established .established).firstTrigger = .established ∧
      (article55.expected .established .established .established).secondTrigger = .established ∧
      (article55.expected .established .established .established).thirdTrigger = .established := by
  decide

theorem article55_gates :
    (article55.expected .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article55.expected .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article55.expected .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article55.expected .negated .negated .negated).firstTrigger = .negated ∧
      (article55.expected .negated .negated .negated).secondTrigger = .negated ∧
      (article55.expected .negated .negated .negated).thirdTrigger = .negated := by
  decide

theorem article55_characterization (violatesThisLaw : FactStatus) (dumpedOutsideDesignatedStorageArea : FactStatus) (overdueStillNotCleanedUp : FactStatus) :
    ((article55.expected violatesThisLaw dumpedOutsideDesignatedStorageArea overdueStillNotCleanedUp).firstTrigger = .established ↔
        (violatesThisLaw = .established ∧ dumpedOutsideDesignatedStorageArea = .established)) ∧
      ((article55.expected violatesThisLaw dumpedOutsideDesignatedStorageArea overdueStillNotCleanedUp).secondTrigger = .established ↔
        (violatesThisLaw = .established ∧ dumpedOutsideDesignatedStorageArea = .established)) ∧
      ((article55.expected violatesThisLaw dumpedOutsideDesignatedStorageArea overdueStillNotCleanedUp).thirdTrigger = .established ↔
        ((violatesThisLaw = .established ∧ dumpedOutsideDesignatedStorageArea = .established) ∧ overdueStillNotCleanedUp = .established)) := by
  simp [article55, factStatus_and_established_iff]

@[legal_model] def article55Fine :
    LegalModel (Int → Int → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_009", "2011-03-01", 55, "1"⟩, "按照倾倒数量处每立方米十元以上二十元以下的罚款"⟩
     methods := [.literal]
     conclusion := "倾倒数量为正数且拟定罚款在该数量每立方米十元以上二十元以下时，幅度合规确立。"
     scopeNote := "只核第55条按倾倒数量罚款的区间合规；数量以整立方米整数、拟定罚款以人民币分整数入参，任一为负数保留未定、不落入否定分支，数量为零时不编码为合规罚款，不足一立方米数量的核定不在本结论内。"
     externalFacts := ["倾倒数量（整立方米）", "拟定罚款金额（人民币分）"] },
   fun volumeCubicMeters fineCents =>
     if volumeCubicMeters < 0 ∨ fineCents < 0 then .undetermined
     else if 0 < volumeCubicMeters ∧ 1000 * volumeCubicMeters ≤ fineCents ∧ fineCents ≤ 2000 * volumeCubicMeters
         then .established else .negated⟩

theorem article55Fine_established :
    article55Fine.expected 10 10000 = .established ∧
      article55Fine.expected 10 20000 = .established ∧
      article55Fine.expected 1 1000 = .established := by
  decide

theorem article55Fine_gates :
    article55Fine.expected 10 9999 = .negated ∧
      article55Fine.expected 10 20001 = .negated ∧
      article55Fine.expected 0 0 = .negated ∧
      article55Fine.expected 0 1000 = .negated ∧
      article55Fine.expected (-1) 1000 = .undetermined ∧
      article55Fine.expected 10 (-1) = .undetermined := by
  decide

theorem article55Fine_characterization (volumeCubicMeters fineCents : Int) (hvolume : 0 ≤ volumeCubicMeters) (hfine : 0 ≤ fineCents) :
    article55Fine.expected volumeCubicMeters fineCents = .established ↔
      0 < volumeCubicMeters ∧ 1000 * volumeCubicMeters ≤ fineCents ∧ fineCents ≤ 2000 * volumeCubicMeters := by
  have h : ¬ (volumeCubicMeters < 0 ∨ fineCents < 0) := by omega
  by_cases hc : 0 < volumeCubicMeters ∧ 1000 * volumeCubicMeters ≤ fineCents ∧ fineCents ≤ 2000 * volumeCubicMeters <;>
    simp [article55Fine, h, hc]

@[legal_model] def article57 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := ⟨⟨.registered "cn_07_009", "2011-03-01", 57, "1"⟩, "违反本法规定，拒不缴纳水土保持补偿费的，由县级以上人民政府水行政主管部门责令限期缴纳；逾期不缴纳的，自滞纳之日起按日加收滞纳部分万分之五的滞纳金，可以处应缴水土保持补偿费三倍以下的罚款。"⟩
     methods := [.literal]
     conclusion := "违反本法规定拒不缴纳水土保持补偿费时，触发责令限期缴纳；逾期不缴纳时，另触发自滞纳之日起按日加收滞纳部分万分之五的滞纳金，并触发可以处应缴水土保持补偿费三倍以下罚款。"
     scopeNote := "只核第57条责令限期缴纳（第一项结论）、逾期不缴纳的滞纳金加收（第二项结论）、可以处应缴水土保持补偿费三倍以下罚款（第三项结论）；逾期不缴纳未定时只影响第二、第三项，滞纳金金额另由 article57LateFee 核对，罚款上限另由 article57Fine 核对，应缴补偿费的核定不在本结论内。"
     externalFacts := ["是否违反本法规定", "是否拒不缴纳水土保持补偿费", "是否逾期不缴纳"] },
   fun violatesThisLaw refusedToPaySoilWaterCompensationFee overdueFailedToPay => ⟨(violatesThisLaw.and refusedToPaySoilWaterCompensationFee), ((violatesThisLaw.and refusedToPaySoilWaterCompensationFee).and overdueFailedToPay), ((violatesThisLaw.and refusedToPaySoilWaterCompensationFee).and overdueFailedToPay)⟩⟩

theorem article57_established :
    (article57.expected .established .established .established).firstTrigger = .established ∧
      (article57.expected .established .established .established).secondTrigger = .established ∧
      (article57.expected .established .established .established).thirdTrigger = .established := by
  decide

theorem article57_gates :
    (article57.expected .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article57.expected .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article57.expected .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article57.expected .negated .negated .negated).firstTrigger = .negated ∧
      (article57.expected .negated .negated .negated).secondTrigger = .negated ∧
      (article57.expected .negated .negated .negated).thirdTrigger = .negated := by
  decide

theorem article57_characterization (violatesThisLaw : FactStatus) (refusedToPaySoilWaterCompensationFee : FactStatus) (overdueFailedToPay : FactStatus) :
    ((article57.expected violatesThisLaw refusedToPaySoilWaterCompensationFee overdueFailedToPay).firstTrigger = .established ↔
        (violatesThisLaw = .established ∧ refusedToPaySoilWaterCompensationFee = .established)) ∧
      ((article57.expected violatesThisLaw refusedToPaySoilWaterCompensationFee overdueFailedToPay).secondTrigger = .established ↔
        ((violatesThisLaw = .established ∧ refusedToPaySoilWaterCompensationFee = .established) ∧ overdueFailedToPay = .established)) ∧
      ((article57.expected violatesThisLaw refusedToPaySoilWaterCompensationFee overdueFailedToPay).thirdTrigger = .established ↔
        ((violatesThisLaw = .established ∧ refusedToPaySoilWaterCompensationFee = .established) ∧ overdueFailedToPay = .established)) := by
  simp [article57, factStatus_and_established_iff]

@[legal_model] def article57Fine :
    LegalModel (Int → Int → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_009", "2011-03-01", 57, "1"⟩, "可以处应缴水土保持补偿费三倍以下的罚款"⟩
     methods := [.literal]
     conclusion := "拟定罚款为正数且不超过应缴水土保持补偿费三倍时，幅度合规确立；恰为三倍在内。"
     scopeNote := "只核第57条可以处应缴水土保持补偿费三倍以下罚款的上限；应缴补偿费与拟定罚款均以人民币分整数入参，任一为负数保留未定、不落入否定分支，应缴金额为零或拟定罚款为零时不编码为合规罚款，应缴金额的核定与是否实际处罚不在本结论内。"
     externalFacts := ["应缴水土保持补偿费（人民币分）", "拟定罚款金额（人民币分）"] },
   fun feeCents fineCents =>
     if feeCents < 0 ∨ fineCents < 0 then .undetermined
     else if 0 < fineCents ∧ fineCents ≤ 3 * feeCents
         then .established else .negated⟩

theorem article57Fine_established :
    article57Fine.expected 10000 30000 = .established ∧
      article57Fine.expected 10000 1 = .established := by
  decide

theorem article57Fine_gates :
    article57Fine.expected 10000 30001 = .negated ∧
      article57Fine.expected 0 1 = .negated ∧
      article57Fine.expected 10000 0 = .negated ∧
      article57Fine.expected (-1) 100 = .undetermined ∧
      article57Fine.expected 10000 (-1) = .undetermined := by
  decide

theorem article57Fine_characterization (feeCents fineCents : Int) (hfee : 0 ≤ feeCents) (hfine : 0 ≤ fineCents) :
    article57Fine.expected feeCents fineCents = .established ↔
      0 < fineCents ∧ fineCents ≤ 3 * feeCents := by
  have h : ¬ (feeCents < 0 ∨ fineCents < 0) := by omega
  by_cases hc : 0 < fineCents ∧ fineCents ≤ 3 * feeCents <;>
    simp [article57Fine, h, hc]

@[legal_model] def article57LateFee :
    LegalModel (Int → Int → Option Int) :=
  ⟨{ source := ⟨⟨.registered "cn_07_009", "2011-03-01", 57, "1"⟩, "自滞纳之日起按日加收滞纳部分万分之五的滞纳金"⟩
     methods := [.literal]
     conclusion := "滞纳金以万分之一分为单位精确计为滞纳部分（人民币分）乘以五再乘以滞纳日数，即每日按滞纳部分万分之五加收；滞纳部分或日数为负数时无结果。"
     scopeNote := "只核第57条滞纳金的精确金额，输出单位为万分之一分（即人民币分的万分之一），避免不足一分的舍入虚构；滞纳部分以人民币分整数、滞纳日数以整数入参，任一为负数返回无结果，滞纳部分为零或日数为零时滞纳金为零，折算为整分时的舍入与滞纳起算日不在本结论内。"
     externalFacts := ["滞纳部分金额（人民币分）", "滞纳日数"] },
   fun overdueCents days =>
     if overdueCents < 0 ∨ days < 0 then none
     else some (overdueCents * 5 * days)⟩

theorem article57LateFee_established :
    article57LateFee.expected 10000 1 = some 50000 ∧
      article57LateFee.expected 10000 10 = some 500000 ∧
      article57LateFee.expected 20000 1 = some 100000 := by
  decide

theorem article57LateFee_gates :
    article57LateFee.expected 0 10 = some 0 ∧
      article57LateFee.expected 10000 0 = some 0 ∧
      article57LateFee.expected (-1) 1 = none ∧
      article57LateFee.expected 10000 (-1) = none := by
  decide

theorem article57LateFee_characterization (overdueCents days : Int) (hoverdue : 0 ≤ overdueCents) (hdays : 0 ≤ days) :
    article57LateFee.expected overdueCents days = some (overdueCents * 5 * days) := by
  have h : ¬ (overdueCents < 0 ∨ days < 0) := by omega
  simp [article57LateFee, h]

end CnLaw.Semantics.Ecology.SoilWaterConservation.PenaltyTriggers
