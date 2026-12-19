import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国道路交通安全法》第70条至第77条 · 交通事故处理

2003-10-28 通过，2007、2011、2021 三次修正。2021-04-29 主席令第八十一号
《全国人民代表大会常务委员会关于修改〈中华人民共和国道路交通安全法〉等
八部法律的决定》第三次修正，自 2021-04-29 公布之日起施行，全法 8 章 124 条。
第三次修正仅修改第20条第一款驾驶培训备案管理，本专题所核第五章「交通事故
处理」第70条至第77条现行文本自 2007 年第一次修正第76条后未变。原文逐字核对
仓库固定镜像的逐条规范层（CnLawNational.N.Administrative.S044，施行日期标注
2021-04-29）与上海市人民政府官网现行文本，逐条一致。

本专题核八条：第70条行政道路交通事故现场立即停车保护、人身伤亡抢救报告与
标明位置、无伤亡无争议撤离协商及不撤离的报告义务、轻微财产损失先撤离；第71条
逃逸事故的目击与知情人员举报义务及核实奖励；第72条接警派警、组织抢救与恢复
交通、现场勘验检查收集证据、扣留事故车辆妥善保管、专门机构鉴定及鉴定人签名；
第73条交通事故认定书的制作依据、证据属性、载明事项与送达；第74条损害赔偿
争议的调解与民事诉讼两条路径及调解未成或调解书不履行的诉讼救济；第75条医疗
机构及时抢救义务、强制保险支付抢救费用、社会救助基金先行垫付及追偿权；第76条
强制保险限额内赔偿第一层、机动车之间过错责任与按比例分担、机动车与非机动车
驾驶人及行人之间的无过错责任、过错减轻与机动车无过错不超过百分之十上限、故意
碰撞免责；第77条道路以外通行事故接到报案参照办理。

事实未定时按强克莱尼三值语义传播：未定只在可能影响结果时使结果未定，已有析取
分支确立或者合取项被否定而恒定结果时不污染结果。条文只对特定主体或者特定对象
给出结论的，适用前提不成立返回未定（本条不适用），不编码为结论否定。「可以」
是裁量性授权或者程序权利资格（调解、扣留、撤离），「应当」是羁束义务，分列建模。
-/

namespace CnLaw.Semantics.Administrative.RoadTraffic.AccidentHandling
open CnLaw CnLaw.Organization

/-- 第70条第一款：在道路上发生交通事故，驾驶人应当立即停车、保护现场；
造成人身伤亡的，应当立即抢救受伤人员并迅速报告执勤交警或者公安机关交通
管理部门；因抢救受伤人员变动现场的，应当标明位置；乘车人、过往车辆驾驶人、
过往行人应当予以协助。责任主体的义务各自确定；不在道路上发生事故时本条
不适用，返回未定。 -/
@[legal_model] structure AccidentResponseResult where
  stopAndProtect : FactStatus
  rescueAndReport : FactStatus
  positionMarking : FactStatus
  assistance : FactStatus

@[legal_model] def accidentImmediateDuties :
    LegalModel (FactStatus → FactStatus → FactStatus → AccidentResponseResult) :=
  ⟨{ source := ⟨⟨.registered "cn_04_044", "2021-04-29", 70, "1"⟩,
        "在道路上发生交通事故，车辆驾驶人应当立即停车，保护现场；造成人身伤亡的，车辆驾驶人应当立即抢救受伤人员，并迅速报告执勤的交通警察或者公安机关交通管理部门。因抢救受伤人员变动现场的，应当标明位置。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_04_044", "2021-04-29", 70, "1"⟩,
       "乘车人、过往车辆驾驶人、过往行人应当予以协助。"⟩,
       .relatedProvision, "同款并列规定事故现场其他主体的协助义务，与驾驶人义务分列。"⟩]
     conclusion := "在道路上发生交通事故，驾驶人立即停车保护现场、造成人身伤亡时抢救并报告、因抢救变动现场时标明位置均为羁束义务；乘车人等现场其他主体应当协助。"
     scopeNote := "只核第70条第一款现场立即处置义务与协助义务；「道路上」依第119条第一项界定，道路以外事故见第77条；事故责任认定与赔偿另见第73-76条，不在本模型内。"
     externalFacts := ["事故是否发生在道路上", "事故是否造成人身伤亡", "是否因抢救受伤人员变动现场"] },
   fun onRoadAccident personalInjury sceneChangedForRescue =>
     match onRoadAccident with
     | .established =>
       ⟨.established, personalInjury,
        personalInjury.and sceneChangedForRescue, .established⟩
     | _ => ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem accidentImmediateDuties_stop_and_assist (b c : FactStatus) :
    (accidentImmediateDuties.expected .established b c).stopAndProtect = .established ∧
      (accidentImmediateDuties.expected .established b c).assistance = .established := by
  cases b <;> cases c <;> decide

theorem accidentImmediateDuties_rescue_iff (b c : FactStatus) :
    (accidentImmediateDuties.expected .established b c).rescueAndReport = b := by
  cases b <;> cases c <;> rfl

theorem accidentImmediateDuties_marking_iff (b c : FactStatus) :
    (accidentImmediateDuties.expected .established b c).positionMarking = .established ↔
      b = .established ∧ c = .established := by
  cases b <;> cases c <;> decide

theorem accidentImmediateDuties_outside_scope :
    (accidentImmediateDuties.expected .negated .established .established).rescueAndReport =
        .undetermined ∧
      (accidentImmediateDuties.expected .undetermined .established .established).stopAndProtect =
        .undetermined := by
  exact ⟨rfl, rfl⟩

/-- 第70条第二款：未造成人身伤亡且当事人对事实及成因无争议的，可以即行
撤离现场、恢复交通、自行协商处理损害赔偿；不即行撤离现场的，应当迅速报告
执勤交警或者公安机关交通管理部门。撤离协商是裁量性程序权利资格，不即行撤离
时的报告则是羁束义务，二者分列。 -/
@[legal_model] structure WithdrawalNegotiationResult where
  withdrawalPermitted : FactStatus
  stayReportDuty : FactStatus

@[legal_model] def accidentWithdrawalNegotiation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      WithdrawalNegotiationResult) :=
  ⟨{ source := ⟨⟨.registered "cn_04_044", "2021-04-29", 70, "2"⟩,
        "在道路上发生交通事故，未造成人身伤亡，当事人对事实及成因无争议的，可以即行撤离现场，恢复交通，自行协商处理损害赔偿事宜；"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_04_044", "2021-04-29", 70, "2"⟩,
       "不即行撤离现场的，应当迅速报告执勤的交通警察或者公安机关交通管理部门。"⟩,
       .relatedProvision, "同款后半句为不撤离时的报告义务，与撤离许可分列。"⟩]
     conclusion := "未造成人身伤亡且对事实及成因无争议的，当事人可以即行撤离现场自行协商赔偿；不即行撤离现场的，应当迅速报告执勤交警或者公安机关交通管理部门。"
     scopeNote := "只核第70条第二款无伤亡无争议撤离许可与不撤离的报告义务；已造成人身伤亡的适用第一款与第三款，不在本模型内；撤离后损害赔偿协议的具体效力另依民法典判断。"
     externalFacts := ["事故是否发生在道路上", "事故是否未造成人身伤亡", "当事人对事实及成因是否无争议", "当事人是否不即行撤离现场"] },
   fun onRoadAccident noPersonalInjury noDispute staysAtScene =>
     match onRoadAccident with
     | .established =>
       let mayWithdraw := noPersonalInjury.and noDispute
       ⟨mayWithdraw, mayWithdraw.and staysAtScene⟩
     | _ => ⟨.undetermined, .undetermined⟩⟩

theorem accidentWithdrawal_withdrawal_iff (b c d : FactStatus) :
    (accidentWithdrawalNegotiation.expected .established b c d).withdrawalPermitted =
        .established ↔
      b = .established ∧ c = .established := by
  cases b <;> cases c <;> cases d <;> decide

theorem accidentWithdrawal_stay_report_iff (b c d : FactStatus) :
    (accidentWithdrawalNegotiation.expected .established b c d).stayReportDuty =
        .established ↔
      b = .established ∧ c = .established ∧ d = .established := by
  cases b <;> cases c <;> cases d <;> decide

theorem accidentWithdrawal_stay_report_negated (b : FactStatus) :
    (accidentWithdrawalNegotiation.expected .established .established .established
        .negated).stayReportDuty = .negated ∧
      (accidentWithdrawalNegotiation.expected .established b .established
        .established).withdrawalPermitted = b := by
  cases b <;> decide

theorem accidentWithdrawal_outside_scope :
    (accidentWithdrawalNegotiation.expected .negated .established .established
        .established).withdrawalPermitted = .undetermined ∧
      (accidentWithdrawalNegotiation.expected .undetermined .established .established
        .negated).stayReportDuty = .undetermined := by
  exact ⟨rfl, rfl⟩

/-- 第70条第三款：仅造成轻微财产损失且基本事实清楚的，当事人应当先撤离
现场再进行协商处理，系羁束义务；与第二款的「可以撤离」分列。 -/
@[legal_model] structure MinorLossClearanceResult where
  clearanceFirstDuty : FactStatus

@[legal_model] def minorLossClearance :
    LegalModel (FactStatus → FactStatus → FactStatus → MinorLossClearanceResult) :=
  ⟨{ source := ⟨⟨.registered "cn_04_044", "2021-04-29", 70, "3"⟩,
        "在道路上发生交通事故，仅造成轻微财产损失，并且基本事实清楚的，当事人应当先撤离现场再进行协商处理。"⟩
     methods := [.literal]
     conclusion := "仅造成轻微财产损失且基本事实清楚的，当事人应当先撤离现场再协商处理。"
     scopeNote := "只核第70条第三款轻微财产损失先撤离义务；「轻微财产损失」「基本事实清楚」的认定标准条文未规定，为外部事实；不满足时本款不适用，返回未定。"
     externalFacts := ["事故是否发生在道路上", "事故是否仅造成轻微财产损失", "基本事实是否清楚"] },
   fun onRoadAccident minorPropertyLossOnly basicFactsClear =>
     match onRoadAccident with
     | .established => ⟨minorPropertyLossOnly.and basicFactsClear⟩
     | _ => ⟨.undetermined⟩⟩

theorem minorLossClearance_duty_iff (b c : FactStatus) :
    (minorLossClearance.expected .established b c).clearanceFirstDuty = .established ↔
      b = .established ∧ c = .established := by
  cases b <;> cases c <;> decide

theorem minorLossClearance_outside_scope :
    (minorLossClearance.expected .negated .established .established).clearanceFirstDuty =
        .undetermined ∧
      (minorLossClearance.expected .undetermined .established .established).clearanceFirstDuty =
        .undetermined := by
  exact ⟨rfl, rfl⟩

/-- 第71条：车辆发生交通事故后逃逸的，事故现场目击人员和其他知情人员
应当向公安机关交通管理部门或者交通警察举报（羁束义务）；举报属实的，
公安机关交通管理部门应当给予奖励（羁束义务）。两项义务主体不同，分列。 -/
@[legal_model] structure HitAndRunReportResult where
  reportDuty : FactStatus
  rewardDuty : FactStatus

@[legal_model] def hitAndRunReporting :
    LegalModel (FactStatus → FactStatus → FactStatus → HitAndRunReportResult) :=
  ⟨{ source := ⟨⟨.registered "cn_04_044", "2021-04-29", 71, "1"⟩,
        "车辆发生交通事故后逃逸的，事故现场目击人员和其他知情人员应当向公安机关交通管理部门或者交通警察举报。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_04_044", "2021-04-29", 71, "1"⟩,
       "举报属实的，公安机关交通管理部门应当给予奖励。"⟩,
       .relatedProvision, "同条后半句规定举报属实后的奖励义务，与举报义务分列。"⟩]
     conclusion := "事故后逃逸的，现场目击人员和其他知情人员应当向公安机关交通管理部门或者交通警察举报；举报属实的，该部门应当给予奖励。"
     scopeNote := "只核第71条举报义务与核实奖励义务；事故逃逸的认定与责任依第99条、第101条及刑法判断，不在本模型内；不属于目击人员或者知情人员的，举报义务不成立；未发生逃逸时本条不适用，返回未定。"
     externalFacts := ["车辆是否发生交通事故后逃逸", "举报人是否为事故现场目击人员或者其他知情人员", "举报是否经核实属实"] },
   fun fledAfterAccident reporterDutyBearing reportVerified =>
     match fledAfterAccident with
     | .established => ⟨reporterDutyBearing, reportVerified⟩
     | _ => ⟨.undetermined, .undetermined⟩⟩

theorem hitAndRunReporting_report_iff (b c : FactStatus) :
    (hitAndRunReporting.expected .established b c).reportDuty = .established ↔
      b = .established := by
  cases b <;> cases c <;> decide

theorem hitAndRunReporting_reward_iff (b c : FactStatus) :
    (hitAndRunReporting.expected .established b c).rewardDuty = .established ↔
      c = .established := by
  cases b <;> cases c <;> decide

theorem hitAndRunReporting_outside_scope :
    (hitAndRunReporting.expected .negated .established .established).reportDuty =
        .undetermined ∧
      (hitAndRunReporting.expected .undetermined .established .established).rewardDuty =
        .undetermined := by
  exact ⟨rfl, rfl⟩

/-- 第72条第一款：公安机关交通管理部门接到交通事故报警后，应当立即派交通
警察赶赴现场，先组织抢救受伤人员，并采取措施尽快恢复交通。三项均为羁束义务。 -/
@[legal_model] structure PoliceResponseResult where
  dispatchDuty : FactStatus
  rescueDuty : FactStatus
  restoreTrafficDuty : FactStatus

@[legal_model] def policeResponseDuties :
    LegalModel (FactStatus → PoliceResponseResult) :=
  ⟨{ source := ⟨⟨.registered "cn_04_044", "2021-04-29", 72, "1"⟩,
        "公安机关交通管理部门接到交通事故报警后，应当立即派交通警察赶赴现场，先组织抢救受伤人员，并采取措施，尽快恢复交通。"⟩
     methods := [.literal]
     conclusion := "公安机关交通管理部门接到交通事故报警后，应当立即派交通警察赶赴现场，先组织抢救受伤人员，并采取措施尽快恢复交通。"
     scopeNote := "只核第72条第一款接警后的派警、组织抢救与恢复交通义务；接到报警之外的其他启动方式条文未规定；具体时限、警力配置与恢复交通措施不在本模型内。"
     externalFacts := ["公安机关交通管理部门是否接到交通事故报警"] },
   fun alarmReceived =>
     match alarmReceived with
     | .established => ⟨.established, .established, .established⟩
     | _ => ⟨.undetermined, .undetermined, .undetermined⟩⟩

theorem policeResponseDuties_on_alarm :
    (policeResponseDuties.expected .established).dispatchDuty = .established ∧
      (policeResponseDuties.expected .established).rescueDuty = .established ∧
        (policeResponseDuties.expected .established).restoreTrafficDuty = .established := by
  exact ⟨rfl, rfl, rfl⟩

theorem policeResponseDuties_outside_scope :
    (policeResponseDuties.expected .negated).dispatchDuty = .undetermined ∧
      (policeResponseDuties.expected .undetermined).rescueDuty = .undetermined ∧
        (policeResponseDuties.expected .negated).restoreTrafficDuty = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

/-- 第72条第二款：交通警察应当对事故现场进行勘验、检查、收集证据（羁束
义务）；因收集证据的需要，可以扣留事故车辆（裁量授权），但应当妥善保管
以备核查（羁束义务）。扣留许可与妥善保管义务分列。 -/
@[legal_model] structure SceneInvestigationResult where
  inspectionDuty : FactStatus
  impoundPermitted : FactStatus
  safekeepingDuty : FactStatus

@[legal_model] def sceneInvestigationImpound :
    LegalModel (FactStatus → FactStatus → FactStatus → SceneInvestigationResult) :=
  ⟨{ source := ⟨⟨.registered "cn_04_044", "2021-04-29", 72, "2"⟩,
        "交通警察应当对交通事故现场进行勘验、检查，收集证据；"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_04_044", "2021-04-29", 72, "2"⟩,
       "因收集证据的需要，可以扣留事故车辆，但是应当妥善保管，以备核查。"⟩,
       .relatedProvision, "同款后半句规定扣留事故车辆的裁量许可与妥善保管义务，与勘验检查义务分列。"⟩]
     conclusion := "交通警察应当勘验、检查事故现场收集证据；因收集证据需要可以扣留事故车辆，扣留后应当妥善保管以备核查。"
     scopeNote := "只核第72条第二款现场勘验检查义务、扣留事故车辆的裁量许可与妥善保管义务；「因收集证据的需要」为外部事实；扣留期限、返还程序与保管费用条文未规定；非公安机关交通管理部门处理事故时本条不适用，返回未定。"
     externalFacts := ["是否由公安机关交通管理部门交通警察处理事故", "是否因收集证据需要扣留事故车辆", "事故车辆是否实际被扣留"] },
   fun accidentHandled impoundNeededForEvidence vehicleImpounded =>
     match accidentHandled with
     | .established =>
       ⟨.established, impoundNeededForEvidence, vehicleImpounded⟩
     | _ => ⟨.undetermined, .undetermined, .undetermined⟩⟩

theorem sceneInvestigation_inspection_duty (b c : FactStatus) :
    (sceneInvestigationImpound.expected .established b c).inspectionDuty = .established := by
  cases b <;> cases c <;> rfl

theorem sceneInvestigation_impound_iff (b c : FactStatus) :
    (sceneInvestigationImpound.expected .established b c).impoundPermitted = .established ↔
      b = .established := by
  cases b <;> cases c <;> decide

theorem sceneInvestigation_safekeeping_iff (b c : FactStatus) :
    (sceneInvestigationImpound.expected .established b c).safekeepingDuty = .established ↔
      c = .established := by
  cases b <;> cases c <;> decide

theorem sceneInvestigation_outside_scope :
    (sceneInvestigationImpound.expected .negated .established .established).inspectionDuty =
        .undetermined ∧
      (sceneInvestigationImpound.expected .undetermined .established .established).impoundPermitted =
        .undetermined := by
  exact ⟨rfl, rfl⟩

/-- 第72条第三款：对当事人的生理、精神状况等专业性较强的检验，公安机关
交通管理部门应当委托专门机构进行鉴定（羁束义务）；鉴定结论应当由鉴定人
签名（羁束义务）。两项分列，鉴定结论未作出时签名义务未触发。 -/
@[legal_model] structure SpecializedAppraisalResult where
  entrustmentDuty : FactStatus
  appraiserSignatureDuty : FactStatus

@[legal_model] def specializedAppraisal :
    LegalModel (FactStatus → FactStatus → SpecializedAppraisalResult) :=
  ⟨{ source := ⟨⟨.registered "cn_04_044", "2021-04-29", 72, "3"⟩,
        "对当事人的生理、精神状况等专业性较强的检验，公安机关交通管理部门应当委托专门机构进行鉴定。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_04_044", "2021-04-29", 72, "3"⟩,
       "鉴定结论应当由鉴定人签名。"⟩,
       .relatedProvision, "同款后半句规定鉴定人签名义务，与委托鉴定分列。"⟩]
     conclusion := "对当事人生理、精神状况等专业性较强的检验，公安机关交通管理部门应当委托专门机构鉴定；鉴定结论应当由鉴定人签名。"
     scopeNote := "只核第72条第三款委托专门机构鉴定与鉴定人签名义务；「专门机构」资质、鉴定程序与重新鉴定规则条文未规定，依其他规定；不属于专业性较强的检验不触发委托义务，返回未定。"
     externalFacts := ["是否属于对当事人生理、精神状况等专业性较强的检验", "鉴定结论是否已作出"] },
   fun specializedExamination appraisalConcluded =>
     match specializedExamination with
     | .established => ⟨.established, appraisalConcluded⟩
     | _ => ⟨.undetermined, .undetermined⟩⟩

theorem specializedAppraisal_entrustment (b : FactStatus) :
    (specializedAppraisal.expected .established b).entrustmentDuty = .established ∧
      (specializedAppraisal.expected .negated b).entrustmentDuty = .undetermined := by
  cases b <;> decide

theorem specializedAppraisal_signature_iff (b : FactStatus) :
    (specializedAppraisal.expected .established b).appraiserSignatureDuty = b := by
  cases b <;> rfl

/-- 第73条：公安机关交通管理部门应当根据现场勘验、检查、调查情况与
检验、鉴定结论，及时制作交通事故认定书，作为处理交通事故的证据（羁束
义务与证据属性）；认定书应当载明基本事实、成因和当事人责任，并送达
当事人。本模型分列制作义务、送达义务与证据属性。 -/
@[legal_model] structure DeterminationLetterResult where
  letterMakingDuty : FactStatus
  serviceDuty : FactStatus
  evidenceEffect : FactStatus

@[legal_model] def accidentDeterminationLetter :
    LegalModel (FactStatus → FactStatus → DeterminationLetterResult) :=
  ⟨{ source := ⟨⟨.registered "cn_04_044", "2021-04-29", 73, "1"⟩,
        "公安机关交通管理部门应当根据交通事故现场勘验、检查、调查情况和有关的检验、鉴定结论，及时制作交通事故认定书，作为处理交通事故的证据。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_04_044", "2021-04-29", 73, "1"⟩,
       "交通事故认定书应当载明交通事故的基本事实、成因和当事人的责任，并送达当事人。"⟩,
       .relatedProvision, "同条后半句规定认定书载明事项与送达，与制作义务分列。"⟩]
     conclusion := "公安机关交通管理部门应当依据现场勘验、检查、调查与检验鉴定结论及时制作交通事故认定书作为处理事故的证据；认定书应载明基本事实、成因和当事人责任，并送达当事人。"
     scopeNote := "只核第73条认定书制作义务、证据属性与送达义务；「及时」的具体期限、认定书载明事项的完整度与送达方式条文未规定；对认定书不服的救济为依第74条请求调解或者提起民事诉讼，不在本模型内。"
     externalFacts := ["是否由公安机关交通管理部门处理该事故", "交通事故认定书是否已制作"] },
   fun deptHandlesAccident letterMade =>
     match deptHandlesAccident with
     | .established => ⟨.established, letterMade, letterMade⟩
     | _ => ⟨.undetermined, .undetermined, .undetermined⟩⟩

theorem accidentDeterminationLetter_making_duty (b : FactStatus) :
    (accidentDeterminationLetter.expected .established b).letterMakingDuty = .established ∧
      (accidentDeterminationLetter.expected .negated b).letterMakingDuty = .undetermined := by
  cases b <;> decide

theorem accidentDeterminationLetter_service_and_evidence (b : FactStatus) :
    (accidentDeterminationLetter.expected .established b).serviceDuty = b ∧
      (accidentDeterminationLetter.expected .established b).evidenceEffect = b := by
  cases b <;> exact ⟨rfl, rfl⟩

/-- 第74条：对交通事故损害赔偿的争议，当事人可以请求公安机关交通管理部门
调解，也可以直接向人民法院提起民事诉讼（并列的程序权利资格）；经调解
未达成协议或者调解书生效后不履行的，当事人可以向人民法院提起民事诉讼。 -/
@[legal_model] structure DamageDisputeRemedyResult where
  mediationPermitted : FactStatus
  directLitigationPermitted : FactStatus
  postMediationLitigationPermitted : FactStatus

@[legal_model] def damageDisputeRemedy :
    LegalModel (FactStatus → FactStatus → DamageDisputeRemedyResult) :=
  ⟨{ source := ⟨⟨.registered "cn_04_044", "2021-04-29", 74, "1"⟩,
        "对交通事故损害赔偿的争议，当事人可以请求公安机关交通管理部门调解"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_04_044", "2021-04-29", 74, "1"⟩,
       "也可以直接向人民法院提起民事诉讼。"⟩,
       .relatedProvision, "同款并列表彰直接起诉路径，与调解请求并列，不以先调解为前提。"⟩]
     conclusion := "对交通事故损害赔偿争议，当事人可以请求公安机关交通管理部门调解，也可以直接向人民法院提起民事诉讼；经调解未达成协议或者调解书生效后不履行的，当事人可以向人民法院提起民事诉讼。"
     scopeNote := "只核第74条损害赔偿争议的调解请求、直接起诉与调解后起诉三项程序权利资格；调解的自愿性、调解协议效力、赔偿范围与举证责任依民法典、民事诉讼法及相关司法解释判断，不在本模型内。"
     externalFacts := ["是否存在交通事故损害赔偿的争议", "是否经公安机关交通管理部门调解未达成协议或者调解书生效后不履行"] },
   fun damageDispute mediationConcludedUnsuccessfully =>
     match damageDispute with
     | .established =>
       ⟨.established, .established, mediationConcludedUnsuccessfully⟩
     | _ => ⟨.undetermined, .undetermined, .undetermined⟩⟩

theorem damageDispute_mediation_and_direct_suit (b : FactStatus) :
    (damageDisputeRemedy.expected .established b).mediationPermitted = .established ∧
      (damageDisputeRemedy.expected .established b).directLitigationPermitted =
        .established := by
  cases b <;> decide

theorem damageDispute_post_mediation_suit_iff (b : FactStatus) :
    (damageDisputeRemedy.expected .established b).postMediationLitigationPermitted = b := by
  cases b <;> rfl

theorem damageDispute_outside_scope (b : FactStatus) :
    (damageDisputeRemedy.expected .negated b).mediationPermitted = .undetermined ∧
      (damageDisputeRemedy.expected .undetermined b).directLitigationPermitted =
        .undetermined := by
  cases b <;> decide

/-- 第75条：医疗机构对事故受伤人员应当及时抢救（羁束义务），不得因抢救
费用未及时支付而拖延救治；肇事车辆参加机动车第三者责任强制保险的，由保险
公司在责任限额范围内支付抢救费用；抢救费用超过责任限额、未参加强制保险或者
肇事后逃逸的，由道路交通事故社会救助基金先行垫付部分或者全部抢救费用，
基金管理机构有权向交通事故责任人追偿。 -/
@[legal_model] structure RescueCostResult where
  medicalRescueDuty : FactStatus
  insurerRescuePayment : FactStatus
  fundAdvance : FactStatus
  fundRecoveryRight : FactStatus

@[legal_model] def rescueCostFunding :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      RescueCostResult) :=
  ⟨{ source := ⟨⟨.registered "cn_04_044", "2021-04-29", 75, "1"⟩,
        "医疗机构对交通事故中的受伤人员应当及时抢救"⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_04_044", "2021-04-29", 75, "1"⟩,
        "不得因抢救费用未及时支付而拖延救治。"⟩,
        .relatedProvision, "同款禁止因费用未付拖延救治，与及时抢救义务相互印证。"⟩,
       ⟨⟨⟨.registered "cn_04_044", "2021-04-29", 75, "1"⟩,
        "肇事车辆参加机动车第三者责任强制保险的，由保险公司在责任限额范围内支付抢救费用"⟩,
        .relatedProvision, "同款后句规定强制保险支付抢救费用，与医疗机构义务分列。"⟩,
       ⟨⟨⟨.registered "cn_04_044", "2021-04-29", 75, "1"⟩,
        "抢救费用超过责任限额的，未参加机动车第三者责任强制保险或者肇事后逃逸的，由道路交通事故社会救助基金先行垫付部分或者全部抢救费用"⟩,
        .relatedProvision, "同款后句规定社会救助基金先行垫付的三种情形。"⟩,
       ⟨⟨⟨.registered "cn_04_044", "2021-04-29", 75, "1"⟩,
        "道路交通事故社会救助基金管理机构有权向交通事故责任人追偿。"⟩,
        .relatedProvision, "同款末句规定救助基金管理机构的追偿权，随垫付发生。"⟩]
     conclusion := "医疗机构应当及时抢救事故受伤人员，不得因抢救费用未及时支付而拖延救治；肇事车辆参加强制保险的，由保险公司在责任限额内支付抢救费用；超过责任限额、未参保或者肇事逃逸的，由社会救助基金先行垫付部分或者全部抢救费用，基金管理机构有权向责任人追偿。"
     scopeNote := "只核第75条医疗机构及时抢救义务、强制保险支付抢救费用、社会救助基金先行垫付的三种情形与追偿权；抢救费用的具体范围、责任限额、基金管理办法与追偿程序依国务院规定及国务院财政部门、保险监督管理机构等规定，不在本模型内；未发生事故受伤人员需抢救时本条不适用，返回未定。"
     externalFacts := ["是否有交通事故中的受伤人员", "肇事车辆是否参加机动车第三者责任强制保险", "抢救费用是否超过责任限额", "是否肇事后逃逸", "强制保险责任限额的具体数额"] },
   fun accidentInjury insuredCompulsory exceedsLimit fledAfterAccident =>
     match accidentInjury with
     | .established =>
       let advance := (exceedsLimit.or insuredCompulsory.not).or fledAfterAccident
       ⟨.established, insuredCompulsory, advance, advance⟩
     | _ => ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem rescueCostFunding_medical_duty (b c d : FactStatus) :
    (rescueCostFunding.expected .established b c d).medicalRescueDuty = .established ∧
      (rescueCostFunding.expected .negated b c d).medicalRescueDuty = .undetermined := by
  cases b <;> cases c <;> cases d <;> decide

theorem rescueCostFunding_insurer_iff (b c d : FactStatus) :
    (rescueCostFunding.expected .established b c d).insurerRescuePayment = .established ↔
      b = .established := by
  cases b <;> cases c <;> cases d <;> decide

theorem rescueCostFunding_fund_advance_iff (b c d : FactStatus) :
    (rescueCostFunding.expected .established b c d).fundAdvance = .established ↔
      c = .established ∨ b = .negated ∨ d = .established := by
  cases b <;> cases c <;> cases d <;> decide

theorem rescueCostFunding_recovery_tracks_advance (b c d : FactStatus) :
    (rescueCostFunding.expected .established b c d).fundRecoveryRight =
      (rescueCostFunding.expected .established b c d).fundAdvance := by
  cases b <;> cases c <;> cases d <;> rfl

theorem rescueCostFunding_outside_scope (b c d : FactStatus) :
    (rescueCostFunding.expected .negated b c d).insurerRescuePayment = .undetermined ∧
      (rescueCostFunding.expected .undetermined b c d).fundAdvance = .undetermined := by
  cases b <;> cases c <;> cases d <;> decide

/-- 第76条第一款首句：机动车发生交通事故造成人身伤亡、财产损失的，
由保险公司在机动车第三者责任强制保险责任限额范围内予以赔偿，系第一层
法定赔偿，不问过错；超出限额的不足部分依同款第一项、第二项分配。 -/
@[legal_model] def compulsoryInsuranceCompensation :
    LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_044", "2021-04-29", 76, "1"⟩,
        "机动车发生交通事故造成人身伤亡、财产损失的，由保险公司在机动车第三者责任强制保险责任限额范围内予以赔偿"⟩
     methods := [.literal]
     conclusion := "机动车发生交通事故造成人身伤亡、财产损失的，由保险公司在机动车第三者责任强制保险责任限额范围内予以赔偿；该第一层赔偿不以机动车一方有过错为前提。"
     scopeNote := "只核第76条第一款首句强制保险限额内的第一层赔偿；责任限额的具体数额、分项限额与交强险条款依国务院规定；超过限额的不足部分依同款第一项、第二项及下条模型判断，不在本模型内；未造成人身伤亡或者财产损失时不发生本条赔偿，返回未定情形由输入反映。"
     externalFacts := ["机动车发生交通事故是否造成人身伤亡或者财产损失"] },
   fun lossCausedByMotorAccident => lossCausedByMotorAccident⟩

theorem compulsoryInsuranceCompensation_status (a : FactStatus) :
    compulsoryInsuranceCompensation.expected a = a := by
  cases a <;> rfl

/-- 第76条第一款第一项：机动车之间发生交通事故的，由有过错的一方
承担赔偿责任；双方都有过错的，按照各自过错的比例分担责任。过错比例
的具体划分属事实认定，不在本模型内。 -/
@[legal_model] structure MotorBetweenResult where
  faultPartyLiability : FactStatus
  proportionalSharing : FactStatus

@[legal_model] def motorBetweenLiability :
    LegalModel (FactStatus → FactStatus → FactStatus → MotorBetweenResult) :=
  ⟨{ source := ⟨⟨.registered "cn_04_044", "2021-04-29", 76, "1"⟩,
        "机动车之间发生交通事故的，由有过错的一方承担赔偿责任"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_04_044", "2021-04-29", 76, "1"⟩,
       "双方都有过错的，按照各自过错的比例分担责任。"⟩,
       .relatedProvision, "同项后半句规定双方有过错时按比例分担，与单方过错全额责任分列。"⟩]
     conclusion := "机动车之间发生交通事故的，由有过错的一方承担赔偿责任；双方都有过错的，按照各自过错的比例分担责任。"
     scopeNote := "只核第76条第一款第一项机动车之间交通事故的过错责任与双方过错按比例分担；过错认定、过错比例划分、证明责任与赔偿数额依民法典、民事诉讼法及相关司法解释判断，不在本模型内；事故不发生在机动车之间时本项不适用，返回未定。"
     externalFacts := ["事故是否发生在机动车之间", "是否仅一方机动车有过错", "双方机动车是否都有过错", "双方各自过错的比例"] },
   fun betweenMotorVehicles onePartyFault bothPartiesFault =>
     match betweenMotorVehicles with
     | .established => ⟨onePartyFault, bothPartiesFault⟩
     | _ => ⟨.undetermined, .undetermined⟩⟩

theorem motorBetween_fault_party_iff (b c : FactStatus) :
    (motorBetweenLiability.expected .established b c).faultPartyLiability = .established ↔
      b = .established := by
  cases b <;> cases c <;> decide

theorem motorBetween_proportional_iff (b c : FactStatus) :
    (motorBetweenLiability.expected .established b c).proportionalSharing = .established ↔
      c = .established := by
  cases b <;> cases c <;> decide

theorem motorBetween_outside_scope :
    (motorBetweenLiability.expected .negated .established .negated).faultPartyLiability =
        .undetermined ∧
      (motorBetweenLiability.expected .undetermined .established .negated).proportionalSharing =
        .undetermined := by
  exact ⟨rfl, rfl⟩

/-- 第76条第一款第二项：机动车与非机动车驾驶人、行人之间发生交通事故，
非机动车驾驶人、行人没有过错的，由机动车一方承担赔偿责任；有证据证明
非机动车驾驶人、行人有过错的，根据过错程度适当减轻机动车一方的赔偿责任；
机动车一方没有过错的，承担不超过百分之十的赔偿责任。三档责任分列，
「适当减轻」与「不超过百分之十」的量化幅度不在本模型内。 -/
@[legal_model] structure MotorWeakResult where
  fullLiability : FactStatus
  reducedLiability : FactStatus
  noFaultCappedLiability : FactStatus

@[legal_model] def motorWeakLiability :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      MotorWeakResult) :=
  ⟨{ source := ⟨⟨.registered "cn_04_044", "2021-04-29", 76, "1"⟩,
        "机动车与非机动车驾驶人、行人之间发生交通事故，非机动车驾驶人、行人没有过错的，由机动车一方承担赔偿责任"⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_04_044", "2021-04-29", 76, "1"⟩,
        "有证据证明非机动车驾驶人、行人有过错的，根据过错程度适当减轻机动车一方的赔偿责任"⟩,
        .relatedProvision, "同项中句规定非机动车驾驶人、行人有过错时适当减轻，与无过错全责分列。"⟩,
       ⟨⟨⟨.registered "cn_04_044", "2021-04-29", 76, "1"⟩,
        "机动车一方没有过错的，承担不超过百分之十的赔偿责任。"⟩,
        .relatedProvision, "同项末句规定机动车一方无过错时不超过百分之十的限额责任。"⟩]
     conclusion := "机动车与非机动车驾驶人、行人之间发生交通事故，非机动车驾驶人、行人没有过错的，由机动车一方承担赔偿责任；有证据证明其有过错的，根据过错程度适当减轻机动车一方责任；机动车一方没有过错的，承担不超过百分之十的赔偿责任。"
     scopeNote := "只核第76条第一款第二项机动车与非机动车驾驶人、行人之间事故的三档责任：无过错全责、有过错适当减轻、机动车无过错不超过百分之十上限；「有证据证明」的证明标准、「适当减轻」幅度与百分之十以内具体比例依事实认定与司法解释，不在本模型内；事故不发生在机动车与非机动车驾驶人、行人之间时本项不适用，返回未定。"
     externalFacts := ["事故是否发生在机动车与非机动车驾驶人、行人之间", "非机动车驾驶人、行人是否没有过错", "是否有证据证明非机动车驾驶人、行人有过错", "机动车一方是否没有过错"] },
   fun betweenMotorAndWeak weakNoFault weakFault motorNoFault =>
     match betweenMotorAndWeak with
     | .established => ⟨weakNoFault, weakFault, motorNoFault⟩
     | _ => ⟨.undetermined, .undetermined, .undetermined⟩⟩

theorem motorWeak_full_liability_iff (b c d : FactStatus) :
    (motorWeakLiability.expected .established b c d).fullLiability = .established ↔
      b = .established := by
  cases b <;> cases c <;> cases d <;> decide

theorem motorWeak_reduced_liability_iff (b c d : FactStatus) :
    (motorWeakLiability.expected .established b c d).reducedLiability = .established ↔
      c = .established := by
  cases b <;> cases c <;> cases d <;> decide

theorem motorWeak_no_fault_cap_iff (b c d : FactStatus) :
    (motorWeakLiability.expected .established b c d).noFaultCappedLiability = .established ↔
      d = .established := by
  cases b <;> cases c <;> cases d <;> decide

theorem motorWeak_outside_scope (b c d : FactStatus) :
    (motorWeakLiability.expected .negated b c d).fullLiability = .undetermined ∧
      (motorWeakLiability.expected .undetermined b c d).reducedLiability = .undetermined := by
  cases b <;> cases c <;> cases d <;> decide

/-- 第76条第二款：交通事故的损失是由非机动车驾驶人、行人故意碰撞机动车
造成的，机动车一方不承担赔偿责任。该款为完全免责；故意碰撞被否定时免责
不成立，责任回归第一款判断，不因免责被否定而直接推定机动车一方有责。 -/
@[legal_model] def intentionalCollisionExemption :
    LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_044", "2021-04-29", 76, "2"⟩,
        "交通事故的损失是由非机动车驾驶人、行人故意碰撞机动车造成的，机动车一方不承担赔偿责任。"⟩
     methods := [.literal]
     conclusion := "交通事故损失由非机动车驾驶人、行人故意碰撞机动车造成的，机动车一方不承担赔偿责任；故意碰撞不成立时本款免责不适用，责任依第76条第一款判断。"
     scopeNote := "只核第76条第二款故意碰撞的完全免责；「故意碰撞」的认定属事实判断，且依本条仅指非机动车驾驶人、行人对机动车的故意碰撞，不扩及机动车一方故意；免责被否定不当然推定机动车一方承担责任，仍须依第一款分配，不在本模型内。"
     externalFacts := ["交通事故损失是否由非机动车驾驶人、行人故意碰撞机动车造成"] },
   fun intentionalCollision => intentionalCollision⟩

theorem intentionalCollisionExemption_established :
    intentionalCollisionExemption.expected .established = .established := by
  rfl

theorem intentionalCollisionExemption_not_negated :
    intentionalCollisionExemption.expected .negated = .negated ∧
      intentionalCollisionExemption.expected .undetermined = .undetermined := by
  exact ⟨rfl, rfl⟩

/-- 第77条：车辆在道路以外通行时发生的事故，公安机关交通管理部门接到
报案的，参照本法有关规定办理。仅适用于道路以外通行事故且接到报案；
属于道路交通事故的适用第70条以下规定，不在本模型内。 -/
@[legal_model] def offRoadAccidentReference :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_044", "2021-04-29", 77, "1"⟩,
        "车辆在道路以外通行时发生的事故，公安机关交通管理部门接到报案的，参照本法有关规定办理。"⟩
     methods := [.literal]
     conclusion := "车辆在道路以外通行时发生的事故，公安机关交通管理部门接到报案的，参照本法有关规定办理。"
     scopeNote := "只核第77条道路以外通行事故接到报案后参照本法办理；「道路」依第119条第一项界定；不属道路以外通行事故或者未接到报案的，本条不适用，返回未定；参照办理的具体范围与民事赔偿另依其他法律判断，不在本模型内。"
     externalFacts := ["事故是否为车辆在道路以外通行时发生", "公安机关交通管理部门是否接到报案"] },
   fun accidentOutsideRoad reportReceived =>
     match accidentOutsideRoad with
     | .established => reportReceived
     | _ => .undetermined⟩

theorem offRoadAccidentReference_follows_report (b : FactStatus) :
    offRoadAccidentReference.expected .established b = b := by
  cases b <;> rfl

theorem offRoadAccidentReference_outside_scope :
    offRoadAccidentReference.expected .negated .established = .undetermined ∧
      offRoadAccidentReference.expected .undetermined .established = .undetermined := by
  exact ⟨rfl, rfl⟩

end CnLaw.Semantics.Administrative.RoadTraffic.AccidentHandling
