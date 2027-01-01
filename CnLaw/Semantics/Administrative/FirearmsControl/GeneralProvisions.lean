import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国枪支管理法》第一条、第二条、第三条、第五条：总则与公务用枪配备

现行《中华人民共和国枪支管理法》（`cn_04_030`，2015-04-24 修正并施行）第一章总则相关条文：
- 第一条：立法目的（加强枪支管理、维护社会治安秩序、保障公共安全）；
- 第二条：适用范围及军队武警民兵装备枪支另有规定适用（两款）；
- 第三条：严格管制枪支、禁止违反法律规定持有制造买卖运输出租出借枪支；严厉惩处违法犯罪、检举义务、保护检举人及奖励（两款）；
- 第五条：人民警察、司法警察、检察人员、海关缉私人员及重要单位专职守护押运人员确有必要时可配备公务用枪；具体办法由国务院公安部门会同有关机关按严格控制原则制定并报国务院批准（三款）。

本模块不认定立法缺陷；枪支管理、违法犯罪、检举及配备必要性等具体认定，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.FirearmsControl.GeneralProvisions

open CnLaw CnLaw.Organization

@[legal_model] structure Art1Facts where
  strengthensFirearmsManagement : FactStatus
  maintainsSocialPublicSecurityOrder : FactStatus
  safeguardsPublicSafety : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1 :
    LegalModel (Art1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_030", "2015-04-24"⟩ 1 "1"
       "为了加强枪支管理，维护社会治安秩序，保障公共安全，制定本法。"
     methods := [.literal]
     conclusion := "第1条三项立法目的全部成立的，第1条要求成立；任一项不成立的不成立。"
     scopeNote := "只核第1条立法目的：具体认定由外部事实或有权解释核定；本条规定立法目的，不直接设定具体权利义务。"
     externalFacts := ["是否加强枪支管理", "是否维护社会治安秩序", "是否保障公共安全"] },
   fun f =>
     (f.strengthensFirearmsManagement.and
        f.maintainsSocialPublicSecurityOrder).and
        f.safeguardsPublicSafety⟩

theorem art1_iff (f : Art1Facts) :
    art1.expected f = .established ↔
      (f.strengthensFirearmsManagement = .established ∧
        f.maintainsSocialPublicSecurityOrder = .established ∧
        f.safeguardsPublicSafety = .established) := by
  unfold art1
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art1_negated_iff (f : Art1Facts) :
    art1.expected f = .negated ↔
      (f.strengthensFirearmsManagement = .negated ∨
        f.maintainsSocialPublicSecurityOrder = .negated ∨
        f.safeguardsPublicSafety = .negated) := by
  unfold art1
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art1_edges :
    art1.expected ⟨.established, .established, .established⟩ = .established ∧
    art1.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art1.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art1.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art1.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art2Paragraph1Facts where
  appliesWithinTerritoryOfPRC : FactStatus
  appliesToFirearmsManagement : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2Paragraph1 :
    LegalModel (Art2Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_030", "2015-04-24"⟩ 2 "1"
       "中华人民共和国境内的枪支管理，适用本法。"
     methods := [.literal]
     conclusion := "在中华人民共和国境内 ∧ 对枪支管理适用本法 → 第2条第1款要求成立。"
     scopeNote := "只核第2条第1款适用范围：中华人民共和国境内及枪支管理范围由外部事实或有权解释核定。"
     externalFacts := ["是否在中华人民共和国境内", "是否属于枪支管理"] },
   fun f =>
     f.appliesWithinTerritoryOfPRC.and
       f.appliesToFirearmsManagement⟩

theorem art2_paragraph1_iff (f : Art2Paragraph1Facts) :
    art2Paragraph1.expected f = .established ↔
      (f.appliesWithinTerritoryOfPRC = .established ∧
        f.appliesToFirearmsManagement = .established) := by
  unfold art2Paragraph1
  simp only [FactStatus.and_eq_established_iff]

theorem art2_paragraph1_negated_iff (f : Art2Paragraph1Facts) :
    art2Paragraph1.expected f = .negated ↔
      (f.appliesWithinTerritoryOfPRC = .negated ∨
        f.appliesToFirearmsManagement = .negated) := by
  unfold art2Paragraph1
  simp only [FactStatus.and_eq_negated_iff]

theorem art2_paragraph1_edges :
    art2Paragraph1.expected ⟨.established, .established⟩ = .established ∧
    art2Paragraph1.expected ⟨.negated, .established⟩ = .negated ∧
    art2Paragraph1.expected ⟨.established, .negated⟩ = .negated ∧
    art2Paragraph1.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art2Paragraph2Facts where
  stateCouncilAndCentralMilitaryCommissionHaveSeparateProvisions : FactStatus
  separateProvisionsApplyToPLAArmedPoliceAndMilitiaFirearms : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2Paragraph2 :
    LegalModel (Art2Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_030", "2015-04-24"⟩ 2 "2"
       "对中国人民解放军、中国人民武装警察部队和民兵装备枪支的管理，国务院、中央军事委员会另有规定的，适用有关规定。"
     methods := [.literal]
     conclusion := "国务院、中央军委对军队武警民兵装备枪支另有规定 ∧ 适用有关规定 → 第2条第2款要求成立。"
     scopeNote := "只核第2条第2款军队武警民兵装备枪支特别规定适用：主体范围及另有规定的认定由外部事实或有权解释核定。"
     externalFacts := ["国务院、中央军事委员会是否另有规定", "解放军、武警部队和民兵装备枪支管理是否适用有关规定"] },
   fun f =>
     f.stateCouncilAndCentralMilitaryCommissionHaveSeparateProvisions.and
       f.separateProvisionsApplyToPLAArmedPoliceAndMilitiaFirearms⟩

theorem art2_paragraph2_iff (f : Art2Paragraph2Facts) :
    art2Paragraph2.expected f = .established ↔
      (f.stateCouncilAndCentralMilitaryCommissionHaveSeparateProvisions = .established ∧
        f.separateProvisionsApplyToPLAArmedPoliceAndMilitiaFirearms = .established) := by
  unfold art2Paragraph2
  simp only [FactStatus.and_eq_established_iff]

theorem art2_paragraph2_negated_iff (f : Art2Paragraph2Facts) :
    art2Paragraph2.expected f = .negated ↔
      (f.stateCouncilAndCentralMilitaryCommissionHaveSeparateProvisions = .negated ∨
        f.separateProvisionsApplyToPLAArmedPoliceAndMilitiaFirearms = .negated) := by
  unfold art2Paragraph2
  simp only [FactStatus.and_eq_negated_iff]

theorem art2_paragraph2_edges :
    art2Paragraph2.expected ⟨.established, .established⟩ = .established ∧
    art2Paragraph2.expected ⟨.negated, .established⟩ = .negated ∧
    art2Paragraph2.expected ⟨.established, .negated⟩ = .negated ∧
    art2Paragraph2.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art3Paragraph1Facts where
  stateStrictlyControlsFirearms : FactStatus
  prohibitsViolatingLawToHoldManufactureTradeTransportLeaseOrLendFirearms : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art3Paragraph1 :
    LegalModel (Art3Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_030", "2015-04-24"⟩ 3 "1"
       "国家严格管制枪支。禁止任何单位或者个人违反法律规定持有、制造（包括变造、装配）、买卖、运输、出租、出借枪支。"
     methods := [.literal]
     conclusion := "国家严格管制枪支 ∧ 禁止违法持有制造买卖运输出租出借枪支 两项均成立 → 第3条第1款要求成立。"
     scopeNote := "只核第3条第1款严格管制与禁止行为：持有、制造（变造装配）、买卖、运输、出租、出借等行为及违法性认定由外部事实或有权解释核定。"
     externalFacts := ["国家是否严格管制枪支", "是否禁止任何单位或个人违反法律规定持有、制造、买卖、运输、出租、出借枪支"] },
   fun f =>
     f.stateStrictlyControlsFirearms.and
       f.prohibitsViolatingLawToHoldManufactureTradeTransportLeaseOrLendFirearms⟩

theorem art3_paragraph1_iff (f : Art3Paragraph1Facts) :
    art3Paragraph1.expected f = .established ↔
      (f.stateStrictlyControlsFirearms = .established ∧
        f.prohibitsViolatingLawToHoldManufactureTradeTransportLeaseOrLendFirearms = .established) := by
  unfold art3Paragraph1
  simp only [FactStatus.and_eq_established_iff]

theorem art3_paragraph1_negated_iff (f : Art3Paragraph1Facts) :
    art3Paragraph1.expected f = .negated ↔
      (f.stateStrictlyControlsFirearms = .negated ∨
        f.prohibitsViolatingLawToHoldManufactureTradeTransportLeaseOrLendFirearms = .negated) := by
  unfold art3Paragraph1
  simp only [FactStatus.and_eq_negated_iff]

theorem art3_paragraph1_edges :
    art3Paragraph1.expected ⟨.established, .established⟩ = .established ∧
    art3Paragraph1.expected ⟨.negated, .established⟩ = .negated ∧
    art3Paragraph1.expected ⟨.established, .negated⟩ = .negated ∧
    art3Paragraph1.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art3Paragraph2Facts where
  stateSeverelyPunishesIllegalCriminalActsViolatingFirearmsManagement : FactStatus
  anyUnitOrIndividualHasDutyToReportFirearmsViolations : FactStatus
  stateProtectsInformantsAndRewardsMeritoriousReporters : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art3Paragraph2 :
    LegalModel (Art3Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_030", "2015-04-24"⟩ 3 "2"
       "国家严厉惩处违反枪支管理的违法犯罪行为。任何单位和个人对违反枪支管理的行为有检举的义务。国家对检举人给予保护，对检举违反枪支管理犯罪活动有功的人员，给予奖励。"
     methods := [.literal]
     conclusion := "第3条第2款三项要求全部成立的，第2款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第3条第2款惩处、检举义务及保护奖励：违法犯罪行为、检举义务及有功认定由外部事实或有权解释核定。"
     externalFacts := ["国家是否严厉惩处违反枪支管理的违法犯罪行为", "任何单位和个人是否对违反枪支管理行为有检举义务", "国家对检举人是否给予保护、对有功劳人员是否给予奖励"] },
   fun f =>
     (f.stateSeverelyPunishesIllegalCriminalActsViolatingFirearmsManagement.and
        f.anyUnitOrIndividualHasDutyToReportFirearmsViolations).and
        f.stateProtectsInformantsAndRewardsMeritoriousReporters⟩

theorem art3_paragraph2_iff (f : Art3Paragraph2Facts) :
    art3Paragraph2.expected f = .established ↔
      (f.stateSeverelyPunishesIllegalCriminalActsViolatingFirearmsManagement = .established ∧
        f.anyUnitOrIndividualHasDutyToReportFirearmsViolations = .established ∧
        f.stateProtectsInformantsAndRewardsMeritoriousReporters = .established) := by
  unfold art3Paragraph2
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art3_paragraph2_negated_iff (f : Art3Paragraph2Facts) :
    art3Paragraph2.expected f = .negated ↔
      (f.stateSeverelyPunishesIllegalCriminalActsViolatingFirearmsManagement = .negated ∨
        f.anyUnitOrIndividualHasDutyToReportFirearmsViolations = .negated ∨
        f.stateProtectsInformantsAndRewardsMeritoriousReporters = .negated) := by
  unfold art3Paragraph2
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art3_paragraph2_edges :
    art3Paragraph2.expected ⟨.established, .established, .established⟩ = .established ∧
    art3Paragraph2.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art3Paragraph2.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art3Paragraph2.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art3Paragraph2.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art5Paragraph1Facts where
  isCoveredLawEnforcementPersonnel : FactStatus
  necessaryToUseFirearmsWhenPerformingDutiesAccordingToLaw : FactStatus
  mayBeEquippedWithOfficialFirearms : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art5Paragraph1 :
    LegalModel (Art5Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_030", "2015-04-24"⟩ 5 "1"
       "公安机关、国家安全机关、监狱、劳动教养机关的人民警察，人民法院的司法警察，人民检察院的司法警察和担负案件侦查任务的检察人员，海关的缉私人员，在依法履行职责时确有必要使用枪支的，可以配备公务用枪。"
     methods := [.literal]
     conclusion := "属于列举执法司法人员且在依法履行职责时确有必要使用枪支的，可以配备公务用枪；任一前提不成立视为未触发。"
     scopeNote := "只核第5条第1款政法委机关等工作人员公务用枪配备：“劳动教养机关”等主体及依法履职确有必要认定由外部事实或有权解释核定；“可以”为授权性规范。"
     externalFacts := ["是否属于列举的执法司法人员", "在依法履行职责时是否确有必要使用枪支", "是否可以配备公务用枪"] },
   fun f =>
     (f.isCoveredLawEnforcementPersonnel.and
        f.necessaryToUseFirearmsWhenPerformingDutiesAccordingToLaw).not.or
        f.mayBeEquippedWithOfficialFirearms⟩

theorem art5_paragraph1_iff (f : Art5Paragraph1Facts) :
    art5Paragraph1.expected f = .established ↔
      (f.isCoveredLawEnforcementPersonnel = .negated ∨
        f.necessaryToUseFirearmsWhenPerformingDutiesAccordingToLaw = .negated ∨
        f.mayBeEquippedWithOfficialFirearms = .established) := by
  unfold art5Paragraph1
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]
  grind

theorem art5_paragraph1_negated_iff (f : Art5Paragraph1Facts) :
    art5Paragraph1.expected f = .negated ↔
      (f.isCoveredLawEnforcementPersonnel = .established ∧
        f.necessaryToUseFirearmsWhenPerformingDutiesAccordingToLaw = .established ∧
        f.mayBeEquippedWithOfficialFirearms = .negated) := by
  unfold art5Paragraph1
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]
  grind

theorem art5_paragraph1_edges :
    art5Paragraph1.expected ⟨.negated, .negated, .negated⟩ = .established ∧
    art5Paragraph1.expected ⟨.established, .established, .established⟩ = .established ∧
    art5Paragraph1.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art5Paragraph1.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art5Paragraph1.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art5Paragraph1.expected ⟨.undetermined, .established, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Art5Paragraph2Facts where
  isDedicatedGuardOrEscortOfImportantUnit : FactStatus
  necessaryToUseFirearmsWhenPerformingGuardOrEscortTasks : FactStatus
  mayBeEquippedWithOfficialFirearms : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art5Paragraph2 :
    LegalModel (Art5Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_030", "2015-04-24"⟩ 5 "2"
       "国家重要的军工、金融、仓储、科研等单位的专职守护、押运人员在执行守护、押运任务时确有必要使用枪支的，可以配备公务用枪。"
     methods := [.literal]
     conclusion := "重要单位专职守护押运人员且执行任务确有必要使用枪支的，可以配备公务用枪；任一前提不成立视为未触发。"
     scopeNote := "只核第5条第2款重要单位专职守护押运人员公务用枪配备：重要单位范围、专职人员及确有必要认定由外部事实或有权解释核定；“可以”为授权性规范。"
     externalFacts := ["是否属于国家重要军工、金融、仓储、科研等单位专职守护押运人员", "在执行任务时是否确有必要使用枪支", "是否可以配备公务用枪"] },
   fun f =>
     (f.isDedicatedGuardOrEscortOfImportantUnit.and
        f.necessaryToUseFirearmsWhenPerformingGuardOrEscortTasks).not.or
        f.mayBeEquippedWithOfficialFirearms⟩

theorem art5_paragraph2_iff (f : Art5Paragraph2Facts) :
    art5Paragraph2.expected f = .established ↔
      (f.isDedicatedGuardOrEscortOfImportantUnit = .negated ∨
        f.necessaryToUseFirearmsWhenPerformingGuardOrEscortTasks = .negated ∨
        f.mayBeEquippedWithOfficialFirearms = .established) := by
  unfold art5Paragraph2
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]
  grind

theorem art5_paragraph2_negated_iff (f : Art5Paragraph2Facts) :
    art5Paragraph2.expected f = .negated ↔
      (f.isDedicatedGuardOrEscortOfImportantUnit = .established ∧
        f.necessaryToUseFirearmsWhenPerformingGuardOrEscortTasks = .established ∧
        f.mayBeEquippedWithOfficialFirearms = .negated) := by
  unfold art5Paragraph2
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]
  grind

theorem art5_paragraph2_edges :
    art5Paragraph2.expected ⟨.negated, .negated, .negated⟩ = .established ∧
    art5Paragraph2.expected ⟨.established, .established, .established⟩ = .established ∧
    art5Paragraph2.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art5Paragraph2.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art5Paragraph2.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art5Paragraph2.expected ⟨.undetermined, .established, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Art5Paragraph3Facts where
  stateCouncilPublicSecurityDepartmentTogetherWithOtherStateOrgansFormulatesMeasures : FactStatus
  followsPrincipleOfStrictControl : FactStatus
  reportedToStateCouncilForApprovalBeforeImplementation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art5Paragraph3 :
    LegalModel (Art5Paragraph3Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_030", "2015-04-24"⟩ 5 "3"
       "配备公务用枪的具体办法，由国务院公安部门会同其他有关国家机关按照严格控制的原则制定，报国务院批准后施行。"
     methods := [.literal]
     conclusion := "国务院公安部门会同有关机关按严格控制原则制定 ∧ 报国务院批准后施行 → 第5条第3款要求成立。"
     scopeNote := "只核第5条第3款公务用枪配备具体办法制定程序：具体办法内容及有关规定由外部事实或有权解释核定。"
     externalFacts := ["具体办法是否由国务院公安部门会同其他有关国家机关制定", "是否按照严格控制的原则", "是否报国务院批准后施行"] },
   fun f =>
     (f.stateCouncilPublicSecurityDepartmentTogetherWithOtherStateOrgansFormulatesMeasures.and
        f.followsPrincipleOfStrictControl).and
        f.reportedToStateCouncilForApprovalBeforeImplementation⟩

theorem art5_paragraph3_iff (f : Art5Paragraph3Facts) :
    art5Paragraph3.expected f = .established ↔
      (f.stateCouncilPublicSecurityDepartmentTogetherWithOtherStateOrgansFormulatesMeasures = .established ∧
        f.followsPrincipleOfStrictControl = .established ∧
        f.reportedToStateCouncilForApprovalBeforeImplementation = .established) := by
  unfold art5Paragraph3
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art5_paragraph3_negated_iff (f : Art5Paragraph3Facts) :
    art5Paragraph3.expected f = .negated ↔
      (f.stateCouncilPublicSecurityDepartmentTogetherWithOtherStateOrgansFormulatesMeasures = .negated ∨
        f.followsPrincipleOfStrictControl = .negated ∨
        f.reportedToStateCouncilForApprovalBeforeImplementation = .negated) := by
  unfold art5Paragraph3
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art5_paragraph3_edges :
    art5Paragraph3.expected ⟨.established, .established, .established⟩ = .established ∧
    art5Paragraph3.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art5Paragraph3.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art5Paragraph3.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art5Paragraph3.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art1.reading.source.provision.article.base, art1.reading.source.provision.paragraph),
     (art2Paragraph1.reading.source.provision.article.base, art2Paragraph1.reading.source.provision.paragraph),
     (art2Paragraph2.reading.source.provision.article.base, art2Paragraph2.reading.source.provision.paragraph),
     (art3Paragraph1.reading.source.provision.article.base, art3Paragraph1.reading.source.provision.paragraph),
     (art3Paragraph2.reading.source.provision.article.base, art3Paragraph2.reading.source.provision.paragraph),
     (art5Paragraph1.reading.source.provision.article.base, art5Paragraph1.reading.source.provision.paragraph),
     (art5Paragraph2.reading.source.provision.article.base, art5Paragraph2.reading.source.provision.paragraph),
     (art5Paragraph3.reading.source.provision.article.base, art5Paragraph3.reading.source.provision.paragraph)] =
      [(1, "1"), (2, "1"), (2, "2"), (3, "1"), (3, "2"), (5, "1"), (5, "2"), (5, "3")] := rfl

end CnLaw.Semantics.Administrative.FirearmsControl.GeneralProvisions
