import CnLaw.Semantics.Administrative.RoadTraffic.Expressway
import CnLaw.Kernel.LegalModel.Attributes

/-! Law Arts. 67 and 69 and Regulations Arts. 82–85. Article 85 applies
its Regulations section by reference to urban expressways. The Law's
expressway-only rules are assessed on their own terms. -/

namespace CnLaw.Semantics.RoadTrafficExpresswayAccess

open RoadTrafficBorrowing (Fact)

@[legal_model, legal_non_action] inductive Road where
  | expressway
  | urbanExpressway
  | other
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "非高速与非城市快速路用于排除本节适用"] Road.other
attribute [legal_auxiliary "道路类型未知时的三值认识边界"] Road.unknown

@[legal_model] def Road.expresswayScope : Road → Fact
  | .expressway => .yes
  | .unknown => .unknown
  | _ => .no

@[legal_model] def regulationsSectionScope : Road → Fact
  | .expressway | .urbanExpressway => .yes
  | .other => .no
  | .unknown => .unknown

@[legal_auxiliary "道交法第67条高速公路进入主体输入类型"] inductive Entrant where
  | pedestrian
  | nonMotorVehicle
  | tractor
  | wheeledSpecialMachinery
  | articulatedBus
  | fullTrailerVehicle
  | otherMotorVehicle (designSpeedMetresPerHour : Option Nat)
  | unknown
  deriving DecidableEq, Repr

@[legal_model] def entryForbidden (road : Road) (entrant : Entrant) : Fact :=
  road.expresswayScope.both <|
    match entrant with
    | .pedestrian | .nonMotorVehicle | .tractor | .wheeledSpecialMachinery |
      .articulatedBus | .fullTrailerVehicle => .yes
    | .otherMotorVehicle (some speed) => if speed < 70000 then .yes else .no
    | .otherMotorVehicle none | .unknown => .unknown

/-- Art. 67 limits the posted upper value, rather than assessing the speed of a driver. -/
@[legal_model] def excessivePostedCeiling (road : Road) (postedMaxKmh : Option Nat) : Fact :=
  road.expresswayScope.both <|
    match postedMaxKmh with
    | some cap => if 120 < cap then .yes else .no
    | none => .unknown

@[legal_model] def inspectionForbidden (road : Road) (interceptsMovingVehicle police lawfulEmergencyDuty : Fact) :
    Fact :=
  road.expresswayScope.both
    (interceptsMovingVehicle.both ((police.both lawfulEmergencyDuty).negate))

@[legal_auxiliary "实施条例第82条高速公路禁止行为输入类型"] inductive Conduct where
  | reverse
  | driveAgainstTraffic
  | uTurnAcrossMedian
  | stopInTravelLane
  | overtakeOnRamp
  | overtakeInAccelerationLane
  | overtakeInDecelerationLane
  | straddleOrRideOnLaneBoundary
  | driveOnShoulder
  | driveInEmergencyLane (emergency : Fact)
  | stopInEmergencyLane (emergency : Fact)
  | testDrive
  | learnToDrive
  deriving DecidableEq, Repr

/-- Art. 82 concerns the specified conduct, including stopping in a traffic
lane. Being immobilized by a breakdown is a separate fact under Law Art. 68. -/
@[legal_model] def conductForbidden (road : Road) (action : Conduct) : Fact :=
  (regulationsSectionScope road).both <|
    match action with
    | .driveInEmergencyLane emergency | .stopInEmergencyLane emergency => emergency.negate
    | _ => .yes

@[legal_auxiliary "实施条例第82条项号映射辅助函数"] def Conduct.itemPath : Conduct → List Nat
  | .reverse | .driveAgainstTraffic | .uTurnAcrossMedian | .stopInTravelLane => [1, 1]
  | .overtakeOnRamp | .overtakeInAccelerationLane | .overtakeInDecelerationLane => [1, 2]
  | .straddleOrRideOnLaneBoundary | .driveOnShoulder => [1, 3]
  | .driveInEmergencyLane _ | .stopInEmergencyLane _ => [1, 4]
  | .testDrive | .learnToDrive => [1, 5]

@[legal_auxiliary "实施条例第82条条文定位辅助函数"] def Conduct.citation (action : Conduct) : Option TextPosition :=
  TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLawImpl.sec_82 action.itemPath

/-- Each input concerns carrying a person in the listed place or vehicle. -/
@[legal_model] def passengerForbidden (road : Road) (inTruckCargoBody onTwoWheeledMotorcycle : Fact) : Fact :=
  (regulationsSectionScope road).both (inTruckCargoBody.either onTwoWheeledMotorcycle)

@[legal_auxiliary "实施条例第84条施工路段通行义务分派标签"] inductive WorkZoneDuty where
  | heedWarningSigns
  | slowDown
  deriving DecidableEq, Repr

@[legal_model] def workZoneDutyTrigger (road : Road) (passingWorkZone : Fact) (_duty : WorkZoneDuty) : Fact :=
  (regulationsSectionScope road).both passingWorkZone

/-- Art. 85(2) gives a designation power. This is not evidence that a
designation has taken place. -/
@[legal_model] def mayDesignateTrafficAuthority (road : Road) (provincialTrafficAuthority
    municipalWithDistrictsOrEquivalent : Fact) : Fact :=
  (regulationsSectionScope road).both
    (provincialTrafficAuthority.both municipalWithDistrictsOrEquivalent)

@[legal_auxiliary "验证高速公路准入与管理条文定位路径可解析"] theorem access_citations_resolve :
    (TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLaw.sec_67 [1]).isSome = true ∧
    (TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLaw.sec_69 [1]).isSome = true ∧
    (TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLawImpl.sec_83 [1]).isSome = true ∧
    (TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLawImpl.sec_84 [1]).isSome = true ∧
    (TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLawImpl.sec_85 [1]).isSome = true ∧
    (TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLawImpl.sec_85 [2]).isSome = true :=
  by decide

@[legal_auxiliary "验证实施条例第82条各项定位路径可解析"] theorem conduct_citation_resolves (action : Conduct) : action.citation.isSome = true := by
  cases action with
  | driveInEmergencyLane emergency | stopInEmergencyLane emergency => cases emergency <;> decide
  | _ => decide

theorem design_speed_prohibition_iff (speed : Nat) :
    entryForbidden .expressway (.otherMotorVehicle (some speed)) = .yes ↔ speed < 70000 := by
  by_cases below : speed < 70000 <;> simp [entryForbidden, Road.expresswayScope, Fact.both, below]

theorem posted_ceiling_prohibition_iff (limit : Nat) :
    excessivePostedCeiling .expressway (some limit) = .yes ↔ 120 < limit := by
  by_cases above : 120 < limit <;> simp [excessivePostedCeiling, Road.expresswayScope, Fact.both, above]

theorem emergency_lane_use_depends_on_emergency (emergency : Fact) :
    conductForbidden .expressway (.driveInEmergencyLane emergency) = emergency.negate ∧
    conductForbidden .expressway (.stopInEmergencyLane emergency) = emergency.negate := by
  cases emergency <;> decide

example : entryForbidden .expressway .pedestrian = .yes ∧
    entryForbidden .expressway .nonMotorVehicle = .yes ∧
    entryForbidden .expressway .tractor = .yes ∧
    entryForbidden .expressway .wheeledSpecialMachinery = .yes ∧
    entryForbidden .expressway .articulatedBus = .yes ∧
    entryForbidden .expressway .fullTrailerVehicle = .yes ∧
    entryForbidden .expressway (.otherMotorVehicle (some 69999)) = .yes ∧
    entryForbidden .expressway (.otherMotorVehicle (some 70000)) = .no ∧
    entryForbidden .expressway (.otherMotorVehicle (some 70001)) = .no ∧
    entryForbidden .expressway (.otherMotorVehicle none) = .unknown := by decide

example : inspectionForbidden .expressway .yes .yes .yes = .no ∧
    inspectionForbidden .expressway .yes .yes .no = .yes ∧
    inspectionForbidden .expressway .yes .no .yes = .yes ∧
    inspectionForbidden .expressway .yes .yes .unknown = .unknown := by decide

example : conductForbidden .expressway .reverse = .yes ∧
    conductForbidden .expressway .driveAgainstTraffic = .yes ∧
    conductForbidden .expressway .uTurnAcrossMedian = .yes ∧
    conductForbidden .expressway .stopInTravelLane = .yes ∧
    conductForbidden .expressway .overtakeOnRamp = .yes ∧
    conductForbidden .expressway .overtakeInAccelerationLane = .yes ∧
    conductForbidden .expressway .overtakeInDecelerationLane = .yes ∧
    conductForbidden .expressway .straddleOrRideOnLaneBoundary = .yes ∧
    conductForbidden .expressway .driveOnShoulder = .yes ∧
    conductForbidden .expressway .testDrive = .yes ∧
    conductForbidden .expressway .learnToDrive = .yes := by decide

example : regulationsSectionScope .urbanExpressway = .yes ∧
    conductForbidden .urbanExpressway (.stopInEmergencyLane .no) = .yes ∧
    conductForbidden .other (.stopInEmergencyLane .no) = .no ∧
    passengerForbidden .expressway .yes .no = .yes ∧
    passengerForbidden .expressway .no .yes = .yes ∧
    workZoneDutyTrigger .urbanExpressway .yes .heedWarningSigns = .yes ∧
    workZoneDutyTrigger .expressway .yes .slowDown = .yes ∧
    mayDesignateTrafficAuthority .urbanExpressway .yes .yes = .yes ∧
    mayDesignateTrafficAuthority .expressway .no .yes = .no ∧
    mayDesignateTrafficAuthority .expressway .yes .no = .no := by decide

@[legal_source] def sourceLaw67 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 67, "1"⟩
  quotation := "行人、非机动车、拖拉机、轮式专用机械车、铰接式客车、全挂拖斗车以及其他设计最高时速低于七十公里的机动车，不得进入高速公路。高速公路限速标志标明的最高时速不得超过一百二十公里。"

@[legal_source] def sourceLaw69 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 69, "1"⟩
  quotation := "任何单位、个人不得在高速公路上拦截检查行驶的车辆，公安机关的人民警察依法执行紧急公务除外。"

@[legal_source] def sourceReg82 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 82, "1"⟩
  quotation := "机动车在高速公路上行驶，不得有下列行为：(一)倒车、逆行、穿越中央分隔带掉头或者在车道内停车；(二)在匝道、加速车道或者减速车道上超车；(三)骑、轧车行道分界线或者在路肩上行驶；(四)非紧急情况时在应急车道行驶或者停车；(五)试车或者学习驾驶机动车。"

@[legal_source] def sourceReg83 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 83, "1"⟩
  quotation := "在高速公路上行驶的载货汽车车厢不得载人。两轮摩托车在高速公路行驶时不得载人。"

@[legal_source] def sourceReg84 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 84, "1"⟩
  quotation := "机动车通过施工作业路段时，应当注意警示标志，减速行驶。"

@[legal_source] def sourceReg85 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 85, "1-2"⟩
  quotation := "城市快速路的道路交通安全管理，参照本节的规定执行。高速公路、城市快速路的道路交通安全管理工作，省、自治区、直辖市人民政府公安机关交通管理部门可以指定设区的市人民政府公安机关交通管理部门或者相当于同级的公安机关交通管理部门承担。"

@[legal_model] def lawExpresswayAccessBinding :
    LegalModel ((Road → Fact) × (Road → Entrant → Fact) × (Road → Option Nat → Fact) ×
      (Road → Fact → Fact → Fact → Fact)) :=
  ⟨{ source := sourceLaw67
     supporting := [⟨sourceLaw69, .relatedProvision, "高速公路禁止拦截检查及紧急公务例外"⟩]
     methods := [.literal]
     conclusion := "道交法第67、69条规定高速公路禁入主体、设计最高时速低于70公里禁入、120公里限速标志上限及禁止拦截检查规则。"
     scopeNote := "法律本身的高速公路条款仅在高速公路范围内触发，不自动扩及城市快速路。"
     externalFacts := ["道路类型、进入主体及设计最高时速、标志上限及拦截检查紧急公务事实。"] },
   (Road.expresswayScope, entryForbidden, excessivePostedCeiling, inspectionForbidden)⟩

@[legal_model] def regExpresswayAccessBinding :
    LegalModel ((Road → Fact) × (Road → Conduct → Fact) × (Road → Fact → Fact → Fact) ×
      (Road → Fact → WorkZoneDuty → Fact) × (Road → Fact → Fact → Fact)) :=
  ⟨{ source := sourceReg85
     supporting :=
       [⟨sourceReg82, .relatedProvision, "高速公路五项禁止行为与应急车道紧急情况例外"⟩,
        ⟨sourceReg83, .relatedProvision, "货车车厢与两轮摩托车禁止载人"⟩,
        ⟨sourceReg84, .relatedProvision, "通过施工作业路段注意警示标志并减速"⟩]
     methods := [.literal]
     conclusion := "实施条例第82至85条规定高速禁止行为、禁载人、施工减速及城市快速路参照适用与管理权限指定。"
     scopeNote := "第85条第2款仅为省级指定授权，不代表已完成指定。"
     externalFacts := ["道路类型、具体行为与紧急情况、载人事实、施工路段及指定机关主体。"] },
   (regulationsSectionScope, conductForbidden, passengerForbidden, workZoneDutyTrigger,
    mayDesignateTrafficAuthority)⟩

@[legal_model] def roadScope : LegalModel (List Road) :=
  ⟨regExpresswayAccessBinding.reading, [.expressway, .urbanExpressway]⟩

@[legal_model] def roadMapping : LegalModel.EnumerationMapping roadScope :=
  { entries :=
      [("高速公路", [.expressway]),
       ("城市快速路", [.urbanExpressway])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

end CnLaw.Semantics.RoadTrafficExpresswayAccess
