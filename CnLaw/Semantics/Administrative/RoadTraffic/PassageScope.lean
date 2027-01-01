import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders

/-! # 道路交通安全法道路通行与设施条款的适用范围（2021-04-29）
来源 https://jtgl.beijing.gov.cn/jgj/jgxx/flfg/fl/205308/index.html
-/

namespace CnLaw.Semantics.Administrative.RoadTraffic.PassageScope
open CnLaw

/-! ### 逐款核对问题
枚举值表示应当审查的法律问题。每个问题保留相应条件，列入清单不表示该条件已经满足。
分号或句号后的分支仍受原款共同前提约束。数值计算与事实待核由专题函数分别处理。 -/

@[legal_model, legal_non_action] inductive PassageIssue where
  | threeColours | redStop | greenPass | yellowWarning
  | railCrossingSafeguard | unattendedAdvanceSign
  | damageOrLoss | maintenanceWarning | timelyRepair
  | discoveredDangerWithoutWarning | safetyMeasures | trafficGuidance | notifyMaintainer
  | priorRoadConsent | extraTrafficConsent
  | authorizedWorkSiteAndTime | approachWarning | protection | promptClearance | dualAcceptance | trafficReadiness
  | uninterruptedWorkSupervision
  | parkingProvision | insufficientSpacesExpansion | noUnauthorizedClosureOrConversion
  | urbanParkingWithoutObstruction
  | separatedUsers | undividedMotorCentre | undividedOthersSides
  | obeySignals | onSiteDirectionPriority | unsignalledSafetyAndFlow
  | flowGuidance | restrictionOrBan | advancePublicAnnouncement
  | postedSpeedCeiling | safeUnpostedSpeed
  | nightHazardOrWeatherReduction
  | emergencyBrakingGap | anyPassingBanTrigger
  | precedingLeftTurnTurnaroundOrOvertake
  | possibleOncomingEncounter
  | emergencyVehicleAhead
  | noPassingConditions
  | queuedOrSlow | noBorrowingToOvertake | noOppositeLane | noCuttingIn
  | laneReductionOrUncontrolledJunction | zipperMerge
  | crosswalkSlow | stopForCrossingPedestrians
  | unsignalledPedestrianYield
  | payloadLimit | loadDimensions | preventSpills
  | indivisibleSafetyImpact | specifiedTravelAndMark | highwayLawAlsoApplies
  | dangerousGoodsApproval | specifiedTravelWarningAndProtection
  | seatBelts | motorcycleHelmets
  | breakdownStop | flashersAndMoveClear | immobileContinuedWarning | necessaryPromptReport
  | maintenanceRouteAndDirection | passingUsersAvoid
  | safeOperation | laneExemption | noReverseTravel
  | prescribedMotorParking | sidewalkParkingBan | markedSpaceException
  | temporaryStopNoObstruction
  | nonMotorSafety | useCycleLane | keepRightAbsentLane
  | wheelchairAndElectricBicycleLaneLimit
  | sidewalkOrRoadside
  | pedestrianCrossingFacility | obeyCrosswalkLights | confirmBeforeUnprotectedCrossing
  | noBarrierCrossingOrSitting | noClingingOrForcedStop | noOtherEndangerment
  | prescribedEscort
  | blindGuidance | yieldToBlind
  | barredHighwayUsers | designSpeedBelowSeventy | postedLimitAtMostOneTwenty
  deriving DecidableEq, Repr

@[legal_model] def art26_1 : LegalModel (List PassageIssue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 26) "1"
    "交通信号灯由红灯、绿灯、黄灯组成。红灯表示禁止通行，绿灯表示准许通行，黄灯表示警示。").literalModel
    "信号灯三色中红禁绿准，黄色警示。"
    "第26条 1，仅列本处核对事项。适用与否须结合具体事实及相关例外。"
    [.threeColours, .redStop, .greenPass, .yellowWarning]

@[legal_model] def art26_1Terms : LegalModel.EnumerationMapping art26_1 :=
  art26_1.mapEntries
    [("交通信号灯由红灯、绿灯、黄灯组成。", [.threeColours]),
     ("红灯表示禁止通行，绿灯表示准许通行，黄灯表示警示。", [.redStop, .greenPass, .yellowWarning])]

@[legal_model] def art27_1 : LegalModel (List PassageIssue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 27) "1"
    "铁路与道路平面交叉的道口，应当设置警示灯、警示标志或者安全防护设施。无人看守的铁路道口，应当在距道口一定距离处设置警示标志。").literalModel
    "平交道口设警示灯、标志或防护设施，无人看守时另需在一定距离处警示。"
    "第27条 1，仅列本处核对事项。适用与否须结合具体事实及相关例外。"
    [.railCrossingSafeguard, .unattendedAdvanceSign]

@[legal_model] def art27_1Terms : LegalModel.EnumerationMapping art27_1 :=
  art27_1.mapEntries
    [("铁路与道路平面交叉的道口，应当设置警示灯、警示标志或者安全防护设施。", [.railCrossingSafeguard]),
     ("无人看守的铁路道口，应当在距道口一定距离处设置警示标志。", [.unattendedAdvanceSign])]

@[legal_model] def art30_1 : LegalModel (List PassageIssue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 30) "1"
    "道路出现坍塌、坑漕、水毁、隆起等损毁或者交通信号灯、交通标志、交通标线等交通设施损毁、灭失的，道路、交通设施的养护部门或者管理部门应当设置警示标志并及时修复。").literalModel
    "道路损毁或交通设施损毁、灭失时养护或管理部门须设置警示并及时修复。"
    "第30条 1，仅列本处核对事项。适用与否须结合具体事实及相关例外。"
    [.damageOrLoss, .maintenanceWarning, .timelyRepair]

@[legal_model] def art30_1Terms : LegalModel.EnumerationMapping art30_1 :=
  art30_1.mapSingle
    "道路出现坍塌、坑漕、水毁、隆起等损毁或者交通信号灯、交通标志、交通标线等交通设施损毁、灭失的，道路、交通设施的养护部门或者管理部门应当设置警示标志并及时修复。"

@[legal_model] def art30_2 : LegalModel (List PassageIssue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 30) "2"
    "公安机关交通管理部门发现前款情形，危及交通安全，尚未设置警示标志的，应当及时采取安全措施，疏导交通，并通知道路、交通设施的养护部门或者管理部门。").literalModel
    "交管部门发现前款危险且尚无警示时及时处置、疏导并通知。"
    "第30条 2，仅列本处核对事项。适用与否须结合具体事实及相关例外。"
    [.discoveredDangerWithoutWarning, .safetyMeasures, .trafficGuidance, .notifyMaintainer]

@[legal_model] def art30_2Terms : LegalModel.EnumerationMapping art30_2 :=
  art30_2.mapSingle
    "公安机关交通管理部门发现前款情形，危及交通安全，尚未设置警示标志的，应当及时采取安全措施，疏导交通，并通知道路、交通设施的养护部门或者管理部门。"

@[legal_model] def art32_1 : LegalModel (List PassageIssue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 32) "1"
    "因工程建设需要占用、挖掘道路，或者跨越、穿越道路架设、增设管线设施，应当事先征得道路主管部门的同意；影响交通安全的，还应当征得公安机关交通管理部门的同意。").literalModel
    "工程占挖或跨穿道路设管线须先得道路主管部门同意，影响安全另需交管同意。"
    "第32条 1，仅列本处核对事项。适用与否须结合具体事实及相关例外。"
    [.priorRoadConsent, .extraTrafficConsent]

@[legal_model] def art32_1Terms : LegalModel.EnumerationMapping art32_1 :=
  art32_1.mapEntries
    [("因工程建设需要占用、挖掘道路，或者跨越、穿越道路架设、增设管线设施，应当事先征得道路主管部门的同意；", [.priorRoadConsent]),
     ("影响交通安全的，还应当征得公安机关交通管理部门的同意。", [.extraTrafficConsent])]

@[legal_model] def art32_2 : LegalModel (List PassageIssue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 32) "2"
    "施工作业单位应当在经批准的路段和时间内施工作业，并在距离施工作业地点来车方向安全距离处设置明显的安全警示标志，采取防护措施；施工作业完毕，应当迅速清除道路上的障碍物，消除安全隐患，经道路主管部门和公安机关交通管理部门验收合格，符合通行要求后，方可恢复通行。").literalModel
    "作业限定获批路段时段，来车方向警示并防护。完工清障消险，两部门验收合格且符合通行要求后方可恢复。"
    "第32条 2，仅列本处核对事项。适用与否须结合具体事实及相关例外。"
    [.authorizedWorkSiteAndTime, .approachWarning, .protection, .promptClearance, .dualAcceptance, .trafficReadiness]

@[legal_model] def art32_2Terms : LegalModel.EnumerationMapping art32_2 :=
  art32_2.mapEntries
    [("施工作业单位应当在经批准的路段和时间内施工作业，并在距离施工作业地点来车方向安全距离处设置明显的安全警示标志，采取防护措施；", [.authorizedWorkSiteAndTime, .approachWarning, .protection]),
     ("施工作业完毕，应当迅速清除道路上的障碍物，消除安全隐患，经道路主管部门和公安机关交通管理部门验收合格，符合通行要求后，方可恢复通行。", [.promptClearance, .dualAcceptance, .trafficReadiness])]

@[legal_model] def art32_3 : LegalModel (List PassageIssue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 32) "3"
    "对未中断交通的施工作业道路，公安机关交通管理部门应当加强交通安全监督检查，维护道路交通秩序。").literalModel
    "作业未断交时交管部门须加强检查、维持秩序。"
    "第32条 3，仅列本处核对事项。适用与否须结合具体事实及相关例外。"
    [.uninterruptedWorkSupervision]

@[legal_model] def art32_3Terms : LegalModel.EnumerationMapping art32_3 :=
  art32_3.mapSingle
    "对未中断交通的施工作业道路，公安机关交通管理部门应当加强交通安全监督检查，维护道路交通秩序。"

@[legal_model] def art33_1 : LegalModel (List PassageIssue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 33) "1"
    "新建、改建、扩建的公共建筑、商业街区、居住区、大（中）型建筑等，应当配建、增建停车场；停车泊位不足的，应当及时改建或者扩建；投入使用的停车场不得擅自停止使用或者改作他用。").literalModel
    "法定建设项目须配建增建，泊位不足及时改扩建，已用停车场不得擅停或改用。"
    "第33条 1，仅列本处核对事项。适用与否须结合具体事实及相关例外。"
    [.parkingProvision, .insufficientSpacesExpansion, .noUnauthorizedClosureOrConversion]

@[legal_model] def art33_1Terms : LegalModel.EnumerationMapping art33_1 :=
  art33_1.mapEntries
    [("新建、改建、扩建的公共建筑、商业街区、居住区、大（中）型建筑等，应当配建、增建停车场；", [.parkingProvision]),
     ("停车泊位不足的，应当及时改建或者扩建；", [.insufficientSpacesExpansion]),
     ("投入使用的停车场不得擅自停止使用或者改作他用。", [.noUnauthorizedClosureOrConversion])]

@[legal_model] def art33_2 : LegalModel (List PassageIssue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 33) "2"
    "在城市道路范围内，在不影响行人、车辆通行的情况下，政府有关部门可以施划停车泊位。").literalModel
    "城市道路不影响行人和车辆通行时有关政府部门可施划泊位。"
    "第33条 2，仅列本处核对事项。适用与否须结合具体事实及相关例外。"
    [.urbanParkingWithoutObstruction]

@[legal_model] def art33_2Terms : LegalModel.EnumerationMapping art33_2 :=
  art33_2.mapSingle
    "在城市道路范围内，在不影响行人、车辆通行的情况下，政府有关部门可以施划停车泊位。"

@[legal_model] def art36_1 : LegalModel (List PassageIssue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 36) "1"
    "根据道路条件和通行需要，道路划分为机动车道、非机动车道和人行道的，机动车、非机动车、行人实行分道通行。没有划分机动车道、非机动车道和人行道的，机动车在道路中间通行，非机动车和行人在道路两侧通行。").literalModel
    "已划分时各行其道，未划分时机动车居中，非机动车与行人在两侧。"
    "第36条 1，仅列本处核对事项。适用与否须结合具体事实及相关例外。"
    [.separatedUsers, .undividedMotorCentre, .undividedOthersSides]

@[legal_model] def art36_1Terms : LegalModel.EnumerationMapping art36_1 :=
  art36_1.mapEntries
    [("根据道路条件和通行需要，道路划分为机动车道、非机动车道和人行道的，机动车、非机动车、行人实行分道通行。", [.separatedUsers]),
     ("没有划分机动车道、非机动车道和人行道的，机动车在道路中间通行，非机动车和行人在道路两侧通行。", [.undividedMotorCentre, .undividedOthersSides])]

@[legal_model] def art38_1 : LegalModel (List PassageIssue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 38) "1"
    "车辆、行人应当按照交通信号通行；遇有交通警察现场指挥时，应当按照交通警察的指挥通行；在没有交通信号的道路上，应当在确保安全、畅通的原则下通行。").literalModel
    "车辆和行人遵守信号，现场指挥优先，无信号时确保安全畅通。"
    "第38条 1，仅列本处核对事项。适用与否须结合具体事实及相关例外。"
    [.obeySignals, .onSiteDirectionPriority, .unsignalledSafetyAndFlow]

@[legal_model] def art38_1Terms : LegalModel.EnumerationMapping art38_1 :=
  art38_1.mapEntries
    [("车辆、行人应当按照交通信号通行；", [.obeySignals]),
     ("遇有交通警察现场指挥时，应当按照交通警察的指挥通行；", [.onSiteDirectionPriority]),
     ("在没有交通信号的道路上，应当在确保安全、畅通的原则下通行。", [.unsignalledSafetyAndFlow])]

@[legal_model] def art39_1 : LegalModel (List PassageIssue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 39) "1"
    "公安机关交通管理部门根据道路和交通流量的具体情况，可以对机动车、非机动车、行人采取疏导、限制通行、禁止通行等措施。遇有大型群众性活动、大范围施工等情况，需要采取限制交通的措施，或者作出与公众的道路交通活动直接有关的决定，应当提前向社会公告。").literalModel
    "交管部门按道路和流量可疏导限行或禁行，特定限制或与公众交通直接相关的决定须提前公告。"
    "第39条 1，仅列本处核对事项。适用与否须结合具体事实及相关例外。"
    [.flowGuidance, .restrictionOrBan, .advancePublicAnnouncement]

@[legal_model] def art39_1Terms : LegalModel.EnumerationMapping art39_1 :=
  art39_1.mapEntries
    [("公安机关交通管理部门根据道路和交通流量的具体情况，可以对机动车、非机动车、行人采取疏导、限制通行、禁止通行等措施。", [.flowGuidance, .restrictionOrBan]),
     ("遇有大型群众性活动、大范围施工等情况，需要采取限制交通的措施，或者作出与公众的道路交通活动直接有关的决定，应当提前向社会公告。", [.advancePublicAnnouncement])]

@[legal_model] def art42_1 : LegalModel (List PassageIssue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 42) "1"
    "机动车上道路行驶，不得超过限速标志标明的最高时速。在没有限速标志的路段，应当保持安全车速。").literalModel
    "有标志遵守最高时速，无标志保持安全车速。"
    "第42条 1，仅列本处核对事项。适用与否须结合具体事实及相关例外。"
    [.postedSpeedCeiling, .safeUnpostedSpeed]

@[legal_model] def art42_1Terms : LegalModel.EnumerationMapping art42_1 :=
  art42_1.mapEntries
    [("机动车上道路行驶，不得超过限速标志标明的最高时速。", [.postedSpeedCeiling]),
     ("在没有限速标志的路段，应当保持安全车速。", [.safeUnpostedSpeed])]

@[legal_model] def art42_2 : LegalModel (List PassageIssue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 42) "2"
    "夜间行驶或者在容易发生危险的路段行驶，以及遇有沙尘、冰雹、雨、雪、雾、结冰等气象条件时，应当降低行驶速度。").literalModel
    "夜间、危险路段或所列恶劣气象等情形须减速。"
    "第42条 2，仅列本处核对事项。适用与否须结合具体事实及相关例外。"
    [.nightHazardOrWeatherReduction]

@[legal_model] def art42_2Terms : LegalModel.EnumerationMapping art42_2 :=
  art42_2.mapSingle
    "夜间行驶或者在容易发生危险的路段行驶，以及遇有沙尘、冰雹、雨、雪、雾、结冰等气象条件时，应当降低行驶速度。"

@[legal_model] def art43_1 : LegalModel (List PassageIssue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 43) "1"
    "同车道行驶的机动车，后车应当与前车保持足以采取紧急制动措施的安全距离。有下列情形之一的，不得超车：").literalModel
    "同车道后车须留足制动距离，列举情形任一成立即禁止超车。"
    "第43条 1，仅列本处核对事项。适用与否须结合具体事实及相关例外。"
    [.emergencyBrakingGap, .anyPassingBanTrigger]

@[legal_model] def art43_1Terms : LegalModel.EnumerationMapping art43_1 :=
  art43_1.mapEntries
    [("同车道行驶的机动车，后车应当与前车保持足以采取紧急制动措施的安全距离。", [.emergencyBrakingGap]),
     ("有下列情形之一的，不得超车：", [.anyPassingBanTrigger])]

@[legal_model] def art43_1_1 : LegalModel (List PassageIssue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 43) "1.1"
    "（一）前车正在左转弯、掉头、超车的；").literalModel
    "前车左转、掉头或超车中禁超。"
    "第43条 1.1，仅列本处核对事项。适用与否须结合具体事实及相关例外。"
    [.precedingLeftTurnTurnaroundOrOvertake]

@[legal_model] def art43_1_1Terms : LegalModel.EnumerationMapping art43_1_1 :=
  art43_1_1.mapSingle
    "（一）前车正在左转弯、掉头、超车的；"

@[legal_model] def art43_1_2 : LegalModel (List PassageIssue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 43) "1.2"
    "（二）与对面来车有会车可能的；").literalModel
    "可能与对向来车会车时禁超。"
    "第43条 1.2，仅列本处核对事项。适用与否须结合具体事实及相关例外。"
    [.possibleOncomingEncounter]

@[legal_model] def art43_1_2Terms : LegalModel.EnumerationMapping art43_1_2 :=
  art43_1_2.mapSingle
    "（二）与对面来车有会车可能的；"

@[legal_model] def art43_1_3 : LegalModel (List PassageIssue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 43) "1.3"
    "（三）前车为执行紧急任务的警车、消防车、救护车、工程救险车的；").literalModel
    "特定前车正在执行紧急任务时禁超。"
    "第43条 1.3，仅列本处核对事项。适用与否须结合具体事实及相关例外。"
    [.emergencyVehicleAhead]

@[legal_model] def art43_1_3Terms : LegalModel.EnumerationMapping art43_1_3 :=
  art43_1_3.mapSingle
    "（三）前车为执行紧急任务的警车、消防车、救护车、工程救险车的；"

@[legal_model] def art43_1_4 : LegalModel (List PassageIssue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 43) "1.4"
    "（四）行经铁路道口、交叉路口、窄桥、弯道、陡坡、隧道、人行横道、市区交通流量大的路段等没有超车条件的。").literalModel
    "道口、路口、窄桥等不具备超车条件时禁超。"
    "第43条 1.4，仅列本处核对事项。适用与否须结合具体事实及相关例外。"
    [.noPassingConditions]

@[legal_model] def art43_1_4Terms : LegalModel.EnumerationMapping art43_1_4 :=
  art43_1_4.mapSingle
    "（四）行经铁路道口、交叉路口、窄桥、弯道、陡坡、隧道、人行横道、市区交通流量大的路段等没有超车条件的。"

@[legal_model] def art45_1 : LegalModel (List PassageIssue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 45) "1"
    "机动车遇有前方车辆停车排队等候或者缓慢行驶时，不得借道超车或者占用对面车道，不得穿插等候的车辆。").literalModel
    "前车排队或缓行时禁借道超车、占对向车道及穿插。"
    "第45条 1，仅列本处核对事项。适用与否须结合具体事实及相关例外。"
    [.queuedOrSlow, .noBorrowingToOvertake, .noOppositeLane, .noCuttingIn]

@[legal_model] def art45_1Terms : LegalModel.EnumerationMapping art45_1 :=
  art45_1.mapSingle
    "机动车遇有前方车辆停车排队等候或者缓慢行驶时，不得借道超车或者占用对面车道，不得穿插等候的车辆。"

@[legal_model] def art45_2 : LegalModel (List PassageIssue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 45) "2"
    "在车道减少的路段、路口，或者在没有交通信号灯、交通标志、交通标线或者交通警察指挥的交叉路口遇到停车排队等候或者缓慢行驶时，机动车应当依次交替通行。").literalModel
    "在车道减少或无控制路口等条文情形遇排队缓行时依次交替。"
    "第45条 2，仅列本处核对事项。适用与否须结合具体事实及相关例外。"
    [.laneReductionOrUncontrolledJunction, .zipperMerge]

@[legal_model] def art45_2Terms : LegalModel.EnumerationMapping art45_2 :=
  art45_2.mapSingle
    "在车道减少的路段、路口，或者在没有交通信号灯、交通标志、交通标线或者交通警察指挥的交叉路口遇到停车排队等候或者缓慢行驶时，机动车应当依次交替通行。"

@[legal_model] def art47_1 : LegalModel (List PassageIssue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 47) "1"
    "机动车行经人行横道时，应当减速行驶；遇行人正在通过人行横道，应当停车让行。").literalModel
    "行经人行横道减速，有行人正在通过则停车让行。"
    "第47条 1，仅列本处核对事项。适用与否须结合具体事实及相关例外。"
    [.crosswalkSlow, .stopForCrossingPedestrians]

@[legal_model] def art47_1Terms : LegalModel.EnumerationMapping art47_1 :=
  art47_1.mapEntries
    [("机动车行经人行横道时，应当减速行驶；", [.crosswalkSlow]),
     ("遇行人正在通过人行横道，应当停车让行。", [.stopForCrossingPedestrians])]

@[legal_model] def art47_2 : LegalModel (List PassageIssue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 47) "2"
    "机动车行经没有交通信号的道路时，遇行人横过道路，应当避让。").literalModel
    "无信号道路遇行人横过须避让。"
    "第47条 2，仅列本处核对事项。适用与否须结合具体事实及相关例外。"
    [.unsignalledPedestrianYield]

@[legal_model] def art47_2Terms : LegalModel.EnumerationMapping art47_2 :=
  art47_2.mapSingle
    "机动车行经没有交通信号的道路时，遇行人横过道路，应当避让。"

@[legal_model] def art48_1 : LegalModel (List PassageIssue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 48) "1"
    "机动车载物应当符合核定的载质量，严禁超载；载物的长、宽、高不得违反装载要求，不得遗洒、飘散载运物。").literalModel
    "载物须遵守核定载质量和尺寸要求，不得遗洒飘散。"
    "第48条 1，仅列本处核对事项。适用与否须结合具体事实及相关例外。"
    [.payloadLimit, .loadDimensions, .preventSpills]

@[legal_model] def art48_1Terms : LegalModel.EnumerationMapping art48_1 :=
  art48_1.mapEntries
    [("机动车载物应当符合核定的载质量，严禁超载；", [.payloadLimit]),
     ("载物的长、宽、高不得违反装载要求，不得遗洒、飘散载运物。", [.loadDimensions, .preventSpills])]

@[legal_model] def art48_2 : LegalModel (List PassageIssue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 48) "2"
    "机动车运载超限的不可解体的物品，影响交通安全的，应当按照公安机关交通管理部门指定的时间、路线、速度行驶，悬挂明显标志。在公路上运载超限的不可解体的物品，并应当依照公路法的规定执行。").literalModel
    "超限不可解体物品影响安全时按指定时间路线速度并挂明显标志，走公路另查公路法。"
    "第48条 2，仅列本处核对事项。适用与否须结合具体事实及相关例外。"
    [.indivisibleSafetyImpact, .specifiedTravelAndMark, .highwayLawAlsoApplies]

@[legal_model] def art48_2Terms : LegalModel.EnumerationMapping art48_2 :=
  art48_2.mapEntries
    [("机动车运载超限的不可解体的物品，影响交通安全的，应当按照公安机关交通管理部门指定的时间、路线、速度行驶，悬挂明显标志。", [.indivisibleSafetyImpact, .specifiedTravelAndMark]),
     ("在公路上运载超限的不可解体的物品，并应当依照公路法的规定执行。", [.highwayLawAlsoApplies])]

@[legal_model] def art48_3 : LegalModel (List PassageIssue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 48) "3"
    "机动车载运爆炸物品、易燃易爆化学物品以及剧毒、放射性等危险物品，应当经公安机关批准后，按指定的时间、路线、速度行驶，悬挂警示标志并采取必要的安全措施。").literalModel
    "危险品须经公安批准并按指定时间路线速度，挂警示标志并采取必要防护。"
    "第48条 3，仅列本处核对事项。适用与否须结合具体事实及相关例外。"
    [.dangerousGoodsApproval, .specifiedTravelWarningAndProtection]

@[legal_model] def art48_3Terms : LegalModel.EnumerationMapping art48_3 :=
  art48_3.mapSingle
    "机动车载运爆炸物品、易燃易爆化学物品以及剧毒、放射性等危险物品，应当经公安机关批准后，按指定的时间、路线、速度行驶，悬挂警示标志并采取必要的安全措施。"

@[legal_model] def art51_1 : LegalModel (List PassageIssue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 51) "1"
    "机动车行驶时，驾驶人、乘坐人员应当按规定使用安全带，摩托车驾驶人及乘坐人员应当按规定戴安全头盔。").literalModel
    "机动车行驶时驾乘按规定使用安全带，摩托车驾乘按规定戴安全头盔。"
    "第51条 1，仅列本处核对事项。适用与否须结合具体事实及相关例外。"
    [.seatBelts, .motorcycleHelmets]

@[legal_model] def art51_1Terms : LegalModel.EnumerationMapping art51_1 :=
  art51_1.mapSingle
    "机动车行驶时，驾驶人、乘坐人员应当按规定使用安全带，摩托车驾驶人及乘坐人员应当按规定戴安全头盔。"

@[legal_model] def art52_1 : LegalModel (List PassageIssue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 52) "1"
    "机动车在道路上发生故障，需要停车排除故障时，驾驶人应当立即开启危险报警闪光灯，将机动车移至不妨碍交通的地方停放；难以移动的，应当持续开启危险报警闪光灯，并在来车方向设置警告标志等措施扩大示警距离，必要时迅速报警。").literalModel
    "道路故障需停车排除时立即示警并移至不碍交通处，难移动时持续示警、扩大警示距离，必要时迅速报警。"
    "第52条 1，仅列本处核对事项。适用与否须结合具体事实及相关例外。"
    [.breakdownStop, .flashersAndMoveClear, .immobileContinuedWarning, .necessaryPromptReport]

@[legal_model] def art52_1Terms : LegalModel.EnumerationMapping art52_1 :=
  art52_1.mapEntries
    [("机动车在道路上发生故障，需要停车排除故障时，驾驶人应当立即开启危险报警闪光灯，将机动车移至不妨碍交通的地方停放；", [.breakdownStop, .flashersAndMoveClear]),
     ("难以移动的，应当持续开启危险报警闪光灯，并在来车方向设置警告标志等措施扩大示警距离，必要时迅速报警。", [.immobileContinuedWarning, .necessaryPromptReport])]

@[legal_model] def art54_1 : LegalModel (List PassageIssue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 54) "1"
    "道路养护车辆、工程作业车进行作业时，在不影响过往车辆通行的前提下，其行驶路线和方向不受交通标志、标线限制，过往车辆和人员应当注意避让。").literalModel
    "养护工程车作业不影响过往车辆时路线方向享有限定豁免，过往车辆人员应避让。"
    "第54条 1，仅列本处核对事项。适用与否须结合具体事实及相关例外。"
    [.maintenanceRouteAndDirection, .passingUsersAvoid]

@[legal_model] def art54_1Terms : LegalModel.EnumerationMapping art54_1 :=
  art54_1.mapSingle
    "道路养护车辆、工程作业车进行作业时，在不影响过往车辆通行的前提下，其行驶路线和方向不受交通标志、标线限制，过往车辆和人员应当注意避让。"

@[legal_model] def art54_2 : LegalModel (List PassageIssue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 54) "2"
    "洒水车、清扫车等机动车应当按照安全作业标准作业；在不影响其他车辆通行的情况下，可以不受车辆分道行驶的限制，但是不得逆向行驶。").literalModel
    "洒水清扫等作业遵守标准，不影响他车时可不分道，仍禁逆向。"
    "第54条 2，仅列本处核对事项。适用与否须结合具体事实及相关例外。"
    [.safeOperation, .laneExemption, .noReverseTravel]

@[legal_model] def art54_2Terms : LegalModel.EnumerationMapping art54_2 :=
  art54_2.mapEntries
    [("洒水车、清扫车等机动车应当按照安全作业标准作业；", [.safeOperation]),
     ("在不影响其他车辆通行的情况下，可以不受车辆分道行驶的限制，但是不得逆向行驶。", [.laneExemption, .noReverseTravel])]

@[legal_model] def art56_1 : LegalModel (List PassageIssue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 56) "1"
    "机动车应当在规定地点停放。禁止在人行道上停放机动车；但是，依照本法第三十三条规定施划的停车泊位除外。").literalModel
    "机动车按规定地点停放，人行道禁停但依法施划的泊位除外。"
    "第56条 1，仅列本处核对事项。适用与否须结合具体事实及相关例外。"
    [.prescribedMotorParking, .sidewalkParkingBan, .markedSpaceException]

@[legal_model] def art56_1Terms : LegalModel.EnumerationMapping art56_1 :=
  art56_1.mapEntries
    [("机动车应当在规定地点停放。", [.prescribedMotorParking]),
     ("禁止在人行道上停放机动车；", [.sidewalkParkingBan]),
     ("但是，依照本法第三十三条规定施划的停车泊位除外。", [.markedSpaceException])]

@[legal_model] def art56_2 : LegalModel (List PassageIssue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 56) "2"
    "在道路上临时停车的，不得妨碍其他车辆和行人通行。").literalModel
    "道路临停不得妨碍其他车辆和行人。"
    "第56条 2，仅列本处核对事项。适用与否须结合具体事实及相关例外。"
    [.temporaryStopNoObstruction]

@[legal_model] def art56_2Terms : LegalModel.EnumerationMapping art56_2 :=
  art56_2.mapSingle
    "在道路上临时停车的，不得妨碍其他车辆和行人通行。"

@[legal_model] def art57_1 : LegalModel (List PassageIssue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 57) "1"
    "驾驶非机动车在道路上行驶应当遵守有关交通安全的规定。非机动车应当在非机动车道内行驶；在没有非机动车道的道路上，应当靠车行道的右侧行驶。").literalModel
    "非机动车遵守安全规定，有非机动车道走该道，无则靠车行道右侧。"
    "第57条 1，仅列本处核对事项。适用与否须结合具体事实及相关例外。"
    [.nonMotorSafety, .useCycleLane, .keepRightAbsentLane]

@[legal_model] def art57_1Terms : LegalModel.EnumerationMapping art57_1 :=
  art57_1.mapEntries
    [("驾驶非机动车在道路上行驶应当遵守有关交通安全的规定。", [.nonMotorSafety]),
     ("非机动车应当在非机动车道内行驶；", [.useCycleLane]),
     ("在没有非机动车道的道路上，应当靠车行道的右侧行驶。", [.keepRightAbsentLane])]

@[legal_model] def art58_1 : LegalModel (List PassageIssue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 58) "1"
    "残疾人机动轮椅车、电动自行车在非机动车道内行驶时，最高时速不得超过十五公里。").literalModel
    "残疾人机动轮椅车及电动自行车在非机动车道内限速每小时十五公里。"
    "第58条 1，仅列本处核对事项。适用与否须结合具体事实及相关例外。"
    [.wheelchairAndElectricBicycleLaneLimit]

@[legal_model] def art58_1Terms : LegalModel.EnumerationMapping art58_1 :=
  art58_1.mapSingle
    "残疾人机动轮椅车、电动自行车在非机动车道内行驶时，最高时速不得超过十五公里。"

@[legal_model] def art61_1 : LegalModel (List PassageIssue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 61) "1"
    "行人应当在人行道内行走，没有人行道的靠路边行走。").literalModel
    "行人走人行道，无人行道靠路边。"
    "第61条 1，仅列本处核对事项。适用与否须结合具体事实及相关例外。"
    [.sidewalkOrRoadside]

@[legal_model] def art61_1Terms : LegalModel.EnumerationMapping art61_1 :=
  art61_1.mapSingle
    "行人应当在人行道内行走，没有人行道的靠路边行走。"

@[legal_model] def art62_1 : LegalModel (List PassageIssue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 62) "1"
    "行人通过路口或者横过道路，应当走人行横道或者过街设施；通过有交通信号灯的人行横道，应当按照交通信号灯指示通行；通过没有交通信号灯、人行横道的路口，或者在没有过街设施的路段横过道路，应当在确认安全后通过。").literalModel
    "路口横过等用横道或过街设施，有灯横道依灯，缺少规定保护时确认安全。"
    "第62条 1，仅列本处核对事项。适用与否须结合具体事实及相关例外。"
    [.pedestrianCrossingFacility, .obeyCrosswalkLights, .confirmBeforeUnprotectedCrossing]

@[legal_model] def art62_1Terms : LegalModel.EnumerationMapping art62_1 :=
  art62_1.mapEntries
    [("行人通过路口或者横过道路，应当走人行横道或者过街设施；", [.pedestrianCrossingFacility]),
     ("通过有交通信号灯的人行横道，应当按照交通信号灯指示通行；", [.obeyCrosswalkLights]),
     ("通过没有交通信号灯、人行横道的路口，或者在没有过街设施的路段横过道路，应当在确认安全后通过。", [.confirmBeforeUnprotectedCrossing])]

@[legal_model] def art63_1 : LegalModel (List PassageIssue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 63) "1"
    "行人不得跨越、倚坐道路隔离设施，不得扒车、强行拦车或者实施妨碍道路交通安全的其他行为。").literalModel
    "行人不得跨倚隔离设施、扒车、强拦车辆或实施其他妨碍安全行为。"
    "第63条 1，仅列本处核对事项。适用与否须结合具体事实及相关例外。"
    [.noBarrierCrossingOrSitting, .noClingingOrForcedStop, .noOtherEndangerment]

@[legal_model] def art63_1Terms : LegalModel.EnumerationMapping art63_1 :=
  art63_1.mapSingle
    "行人不得跨越、倚坐道路隔离设施，不得扒车、强行拦车或者实施妨碍道路交通安全的其他行为。"

@[legal_model] def art64_1 : LegalModel (List PassageIssue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 64) "1"
    "学龄前儿童以及不能辨认或者不能控制自己行为的精神疾病患者、智力障碍者在道路上通行，应当由其监护人、监护人委托的人或者对其负有管理、保护职责的人带领。").literalModel
    "学龄前儿童及法定辨认控制能力受限人群须由规定人员带领。"
    "第64条 1，仅列本处核对事项。适用与否须结合具体事实及相关例外。"
    [.prescribedEscort]

@[legal_model] def art64_1Terms : LegalModel.EnumerationMapping art64_1 :=
  art64_1.mapSingle
    "学龄前儿童以及不能辨认或者不能控制自己行为的精神疾病患者、智力障碍者在道路上通行，应当由其监护人、监护人委托的人或者对其负有管理、保护职责的人带领。"

@[legal_model] def art64_2 : LegalModel (List PassageIssue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 64) "2"
    "盲人在道路上通行，应当使用盲杖或者采取其他导盲手段，车辆应当避让盲人。").literalModel
    "盲人用盲杖或其他导盲手段，车辆须避让。"
    "第64条 2，仅列本处核对事项。适用与否须结合具体事实及相关例外。"
    [.blindGuidance, .yieldToBlind]

@[legal_model] def art64_2Terms : LegalModel.EnumerationMapping art64_2 :=
  art64_2.mapSingle
    "盲人在道路上通行，应当使用盲杖或者采取其他导盲手段，车辆应当避让盲人。"

@[legal_model] def art67_1 : LegalModel (List PassageIssue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 67) "1"
    "行人、非机动车、拖拉机、轮式专用机械车、铰接式客车、全挂拖斗车以及其他设计最高时速低于七十公里的机动车，不得进入高速公路。高速公路限速标志标明的最高时速不得超过一百二十公里。").literalModel
    "列举主体及其他设计最高时速低于七十公里的机动车禁入高速，标志最高时速不超一百二十公里。"
    "第67条 1，仅列本处核对事项。适用与否须结合具体事实及相关例外。"
    [.barredHighwayUsers, .designSpeedBelowSeventy, .postedLimitAtMostOneTwenty]

@[legal_model] def art67_1Terms : LegalModel.EnumerationMapping art67_1 :=
  art67_1.mapEntries
    [("行人、非机动车、拖拉机、轮式专用机械车、铰接式客车、全挂拖斗车以及其他设计最高时速低于七十公里的机动车，不得进入高速公路。", [.barredHighwayUsers, .designSpeedBelowSeventy]),
     ("高速公路限速标志标明的最高时速不得超过一百二十公里。", [.postedLimitAtMostOneTwenty])]

end CnLaw.Semantics.Administrative.RoadTraffic.PassageScope
