import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国生态环境法典》· 水土保持核心规则

法源与版本：采用《中华人民共和国生态环境法典》（`cn_07_001`，2026-08-15 施行）
固定镜像 `lexifina/china-law@8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f`
所载第888–905条文本。全国骨架见 `CnLawNational.S.Ecology.S001` 与
`CnLawNational.N.Ecology.S001`。本模块只形式化第895条至第898条、第903条的
可判定禁令与义务，不重复第102、106、107条，也不形式化已废止的水土保持法。

建模口径：
- 事实状态沿用 `FactStatus`，未查明保留 `undetermined`，不推定成立也不推定违法；
- “二十五度以上”以精确有理数角度核验并含二十五度本数，角度未测定保留未定；
- “限制或者禁止”保留措施授权性质，不一律建模为绝对禁止；
- “等”开放列举以外部核定残项保留，不由模型封闭列举；
- 本模块按首句主语统领等解释作显性说明，尚未经独立法学复核。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.SoilWaterConservation
open CnLaw CnLaw.Organization

/-! ## 第895条第2款：崩塌滑坡危险区、泥石流易发区取土挖砂采石等禁止 -/

@[legal_model] structure Art895P2Facts where
  /-- 位于崩塌危险区。 -/
  collapseDangerZone : FactStatus
  /-- 位于滑坡危险区。 -/
  landslideDangerZone : FactStatus
  /-- 位于泥石流易发区。 -/
  debrisFlowProneZone : FactStatus
  /-- 实施取土活动。 -/
  takeSoil : FactStatus
  /-- 实施挖砂活动。 -/
  digSand : FactStatus
  /-- 实施采石活动。 -/
  quarry : FactStatus
  /-- 实施经外部核定属于“等”内其他可能造成水土流失的活动。 -/
  otherPossibleErosionActivity : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art895P2Prohibited (f : Art895P2Facts) : FactStatus :=
  ((f.collapseDangerZone.or f.landslideDangerZone).or f.debrisFlowProneZone).and
    (((f.takeSoil.or f.digSand).or f.quarry).or f.otherPossibleErosionActivity)

@[legal_model] def art895P2Model : LegalModel (Art895P2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 895 "2"
        "禁止在崩塌、滑坡危险区和泥石流易发区从事取土、挖砂、采石等可能造成水土流失的活动。"
     methods := [.literal]
     conclusion := "在崩塌、滑坡危险区或者泥石流易发区从事取土、挖砂、采石或者经核定的其他可能造成水土流失活动，成立本款禁止；区域或行为任一未确定且无确定否定者保留未定。"
     scopeNote := "不要求实际已发生水土流失；不把禁止扩张到所列危险区外，也不把非可能造成水土流失的活动纳入禁止。"
     assumptions := ["明列的取土、挖砂、采石达到行为要件即属可能造成水土流失的活动，不另设程度门槛。",
       "“等”保留开放列举；未明列活动是否可能造成水土流失由有权机关核定，不由模型自行补足类型。"]
     externalFacts := ["是否位于崩塌危险区、滑坡危险区或泥石流易发区；是否实施取土、挖砂、采石；未明列活动是否属于可能造成水土流失的活动。"] },
   art895P2Prohibited⟩

theorem danger_zone_prohibition_iff (f : Art895P2Facts) :
    art895P2Prohibited f = .established ↔
      (f.collapseDangerZone = .established ∨ f.landslideDangerZone = .established ∨
        f.debrisFlowProneZone = .established) ∧
      (f.takeSoil = .established ∨ f.digSand = .established ∨ f.quarry = .established ∨
        f.otherPossibleErosionActivity = .established) := by
  have hor : ∀ a b : FactStatus,
      a.or b = .established ↔ a = .established ∨ b = .established := by
    intro a b; cases a <;> cases b <;> decide
  simp [art895P2Prohibited, FactStatus.and_eq_established_iff, hor, or_assoc]

/-! ## 第895条第3款：严重/脆弱区域的限制或者禁止与例外路径 -/

@[legal_model] structure Art895P3Facts where
  /-- 位于水土流失严重区域。 -/
  severeErosionArea : FactStatus
  /-- 位于生态脆弱区域。 -/
  ecologicallyFragileArea : FactStatus
  /-- 开展可能造成水土流失的生产建设活动。 -/
  possibleErosionProductionActivity : FactStatus
  /-- 建设确因国家发展战略需要。 -/
  nationalStrategyNeed : FactStatus
  /-- 建设确因国计民生需要。 -/
  livelihoodNeed : FactStatus
  /-- 已进行科学论证。 -/
  scientificDemonstration : FactStatus
  /-- 已依照《中华人民共和国水土保持法》办理审批手续（仅作事实要件，不核定实体准否）。 -/
  approvalProceduresUnderWaterLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art895P3RestrictionScope (f : Art895P3Facts) : FactStatus :=
  (f.severeErosionArea.or f.ecologicallyFragileArea).and
    f.possibleErosionProductionActivity

@[legal_model] def art895P3ExceptionRoute (f : Art895P3Facts) : FactStatus :=
  (f.nationalStrategyNeed.or f.livelihoodNeed).and
    (f.scientificDemonstration.and f.approvalProceduresUnderWaterLaw)

@[legal_model] def art895P3Model :
    LegalModel (Art895P3Facts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 895 "3"
        "限制或者禁止在水土流失严重、生态脆弱区域开展可能造成水土流失的生产建设活动。确因国家发展战略和国计民生需要建设的，应当进行科学论证，并依照《中华人民共和国水土保持法》的规定办理审批手续。"
     methods := [.literal, .systematic]
     conclusion := "严重水土流失或生态脆弱区域与可能造成水土流失的生产建设活动并存时，本款设定限制或者禁止的适用领域，并非直接设定绝对禁止。因国家发展战略、国计民生需要建设的，须同时具备需要事由、科学论证并依照水土保持法办理审批手续。"
     scopeNote := "仅核限制或者禁止的适用领域与例外路径要件；不判断具体限制或禁止措施的形式、范围、期限，不判断审批机关权限或实体准否，转致水土保持法的审批实体留由该法及有权机关核定。"
     assumptions := ["“限制或者禁止”保留区分与措施选择空间，不一律等同于禁止。",
       "例外路径中的审批手续是否办理完毕以外部核定为准，本模型不核定其实体合法性。"]
     externalFacts := ["是否位于水土流失严重区域或生态脆弱区域；是否从事可能造成水土流失的生产建设活动；是否符合国家发展战略或国计民生需要；是否科学论证；是否依照水土保持法办理审批手续。"] },
   fun f => (art895P3RestrictionScope f, art895P3ExceptionRoute f)⟩

theorem restriction_and_exception_iff (f : Art895P3Facts) :
    (art895P3RestrictionScope f = .established ↔
      (f.severeErosionArea = .established ∨ f.ecologicallyFragileArea = .established) ∧
        f.possibleErosionProductionActivity = .established) ∧
    (art895P3ExceptionRoute f = .established ↔
      (f.nationalStrategyNeed = .established ∨ f.livelihoodNeed = .established) ∧
        f.scientificDemonstration = .established ∧
        f.approvalProceduresUnderWaterLaw = .established) := by
  have hor : ∀ a b : FactStatus,
      a.or b = .established ↔ a = .established ∨ b = .established := by
    intro a b; cases a <;> cases b <;> decide
  simp [art895P3RestrictionScope, art895P3ExceptionRoute,
    FactStatus.and_eq_established_iff, hor]

/-! ## 第895条第4款：植物保护带的营造义务与禁止开垦、开发 -/

@[legal_model] structure Art895P4Facts where
  /-- 位于侵蚀沟沟坡沟岸、河流两岸或湖泊水库周边。 -/
  qualifyingLocation : FactStatus
  /-- 属于土地所有权人。 -/
  landOwner : FactStatus
  /-- 属于土地使用权人。 -/
  landUseRightHolder : FactStatus
  /-- 属于有关管理单位。 -/
  relevantManagementUnit : FactStatus
  /-- 已营造植物保护带。 -/
  beltEstablished : FactStatus
  /-- 实施开垦、开发植物保护带行为。 -/
  reclaimOrDevelopProtectionBelt : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art895P4DutyTrigger (f : Art895P4Facts) : FactStatus :=
  f.qualifyingLocation.and
    ((f.landOwner.or f.landUseRightHolder).or f.relevantManagementUnit)

@[legal_model] def art895P4BeltOmission (f : Art895P4Facts) : FactStatus :=
  (art895P4DutyTrigger f).and f.beltEstablished.not

@[legal_model] def art895P4ProhibitionViolation (f : Art895P4Facts) : FactStatus :=
  f.reclaimOrDevelopProtectionBelt

@[legal_model] def art895P4Model :
    LegalModel (Art895P4Facts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 895 "4"
        "在侵蚀沟的沟坡和沟岸、河流的两岸以及湖泊和水库的周边，土地所有权人、使用权人或者有关管理单位应当营造植物保护带。禁止开垦、开发植物保护带。"
     methods := [.literal]
     conclusion := "在所列区域，土地所有权人、使用权人或有关管理单位触发营造植物保护带义务；禁止开垦、开发植物保护带不以上述主体或区域要件为前提。"
     scopeNote := "营造义务与禁止开垦、开发分别输出，不把两者相互替代；不判断植物保护带的具体宽度、技术标准或处罚。"
     assumptions := ["土地所有权人、使用权人或者有关管理单位任一身份成立即触发营造义务。",
       "开垦、开发植物保护带为独立禁止行为，不以行为人为土地权利人或管理单位为要件。"]
     externalFacts := ["是否位于侵蚀沟沟坡沟岸、河流两岸或湖泊水库周边；是否具有土地所有权人、使用权人或有关管理单位身份；是否已营造植物保护带；是否开垦、开发植物保护带。"] },
   fun f => (art895P4DutyTrigger f, art895P4BeltOmission f,
     art895P4ProhibitionViolation f)⟩

theorem plant_belt_rules (f : Art895P4Facts) :
    (art895P4DutyTrigger f = .established ↔
      f.qualifyingLocation = .established ∧
        (f.landOwner = .established ∨ f.landUseRightHolder = .established ∨
          f.relevantManagementUnit = .established)) ∧
    (art895P4BeltOmission f = .established ↔
      art895P4DutyTrigger f = .established ∧ f.beltEstablished = .negated) ∧
    (art895P4ProhibitionViolation f = .established ↔
      f.reclaimOrDevelopProtectionBelt = .established) := by
  have hor : ∀ a b : FactStatus,
      a.or b = .established ↔ a = .established ∨ b = .established := by
    intro a b; cases a <;> cases b <;> decide
  have hnot : ∀ a : FactStatus, a.not = .established ↔ a = .negated := by
    intro a; cases a <;> decide
  simp [art895P4DutyTrigger, art895P4BeltOmission, art895P4ProhibitionViolation,
    FactStatus.and_eq_established_iff, hor, hnot, or_assoc]

/-! ## 第895条第5款：二十五度以上陡坡地种农作物禁止与种经济林义务 -/

@[legal_model] structure Art895P5Facts where
  /-- 实测坡度（以度为单位的精确有理数）；未测定或证据冲突时为 none。 -/
  slopeDegrees : Option Rat
  /-- 在陡坡地开垦种植农作物。 -/
  plantCrops : FactStatus
  /-- 在陡坡地种植经济林。 -/
  plantEconomicForest : FactStatus
  /-- 已科学选择经济林树种。 -/
  speciesSelectedScientifically : FactStatus
  /-- 已合理确定经济林规模。 -/
  scaleReasonable : FactStatus
  /-- 已采取水土保持措施。 -/
  soilConservationMeasuresTaken : FactStatus
  /-- 已防止造成水土流失。 -/
  erosionPrevented : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art895P5CropProhibited (f : Art895P5Facts) : FactStatus :=
  (match f.slopeDegrees with
    | some d => FactStatus.ofBool (decide ((25 : Rat) ≤ d))
    | none => .undetermined).and f.plantCrops

@[legal_model] def art895P5EconomicForestBreach (f : Art895P5Facts) : FactStatus :=
  ((match f.slopeDegrees with
      | some d => FactStatus.ofBool (decide ((25 : Rat) ≤ d))
      | none => .undetermined).and f.plantEconomicForest).and
    ((((f.speciesSelectedScientifically.and f.scaleReasonable).and
      f.soilConservationMeasuresTaken).and f.erosionPrevented).not)

@[legal_model] def art895P5Model :
    LegalModel (Art895P5Facts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 895 "5"
        "禁止在二十五度以上陡坡地开垦种植农作物。在二十五度以上陡坡地种植经济林的，应当科学选择树种，合理确定规模，采取水土保持措施，防止造成水土流失。"
     methods := [.literal]
     conclusion := "二十五度以上含二十五度本数；达到该坡度且开垦种植农作物的，成立绝对禁止。种植经济林不落入该禁止，但须同时满足科学选种、合理规模、水土保持措施与防止水土流失四项要求；任一确定未履行且其余不矛盾时成立违反。"
     scopeNote := "坡度以精确有理数角度记录，未测定保留未定；不将经济林种植一律当作禁止。“科学”“合理”标准、措施适配性与实际防止效果由有权机关核定。"
     assumptions := ["“二十五度以上”按通常法定含义含二十五度本数。",
       "农作物种植与经济林种植分别取证，不相互替代或反推。",
       "四项经济林要求分别取证；部分未确定而无一确定未履行时不推定违反。"]
     externalFacts := ["实测坡度（以度为单位的精确有理数）或未测定；是否开垦种植农作物；是否种植经济林；科学选种、合理规模、水土保持措施及防止水土流失的履行情况。"] },
   fun f => (art895P5CropProhibited f, art895P5EconomicForestBreach f)⟩

theorem steep_crop_prohibition_iff (f : Art895P5Facts) :
    art895P5CropProhibited f = .established ↔
      (match f.slopeDegrees with
        | some d => (25 : Rat) ≤ d
        | none => False) ∧
      f.plantCrops = .established := by
  unfold art895P5CropProhibited
  cases h : f.slopeDegrees with
  | none =>
    simp [FactStatus.and_eq_established_iff]
  | some d =>
    by_cases hd : (25 : Rat) ≤ d
    · simp [hd, FactStatus.ofBool, FactStatus.and_eq_established_iff]
    · simp [hd, FactStatus.ofBool, FactStatus.and_eq_established_iff]

theorem steep_economic_forest_breach_iff (f : Art895P5Facts) :
    art895P5EconomicForestBreach f = .established ↔
      (match f.slopeDegrees with
        | some d => (25 : Rat) ≤ d
        | none => False) ∧
      f.plantEconomicForest = .established ∧
      (f.speciesSelectedScientifically = .negated ∨ f.scaleReasonable = .negated ∨
        f.soilConservationMeasuresTaken = .negated ∨ f.erosionPrevented = .negated) := by
  have handneg : ∀ a b : FactStatus,
      a.and b = .negated ↔ a = .negated ∨ b = .negated := by
    intro a b; cases a <;> cases b <;> decide
  have hnot : ∀ a : FactStatus, a.not = .established ↔ a = .negated := by
    intro a; cases a <;> decide
  unfold art895P5EconomicForestBreach
  cases h : f.slopeDegrees with
  | none =>
    simp only [false_and]
    constructor
    · intro hLhs
      rw [FactStatus.and_eq_established_iff] at hLhs
      exact (FactStatus.and_undetermined_not_established f.plantEconomicForest).2 hLhs.1
    · intro hRhs
      cases hRhs
  | some d =>
    by_cases hd : (25 : Rat) ≤ d
    · simp [hd, FactStatus.ofBool, FactStatus.and_eq_established_iff,
        hnot, handneg, or_assoc]
    · simp [hd, FactStatus.ofBool, FactStatus.and]

theorem steep_crop_boundary (f : Art895P5Facts) :
    art895P5CropProhibited { f with slopeDegrees := some (24 : Rat), plantCrops := .established } = .negated ∧
    art895P5CropProhibited { f with slopeDegrees := some (25 : Rat), plantCrops := .established } = .established ∧
    art895P5CropProhibited { f with slopeDegrees := some (26 : Rat), plantCrops := .established } = .established := by
  simp only [art895P5CropProhibited]
  simp only [show decide ((25 : Rat) ≤ 24) = false by decide,
    show decide ((25 : Rat) ≤ 25) = true by decide,
    show decide ((25 : Rat) ≤ 26) = true by decide,
    FactStatus.ofBool, FactStatus.and]
  simp

/-! ## 第895条第6款：毁林毁草开垦、采集发菜与重点区域挖采禁止 -/

@[legal_model] structure Art895P6Facts where
  /-- 毁林开垦。 -/
  destroyForestForReclamation : FactStatus
  /-- 毁草开垦。 -/
  destroyGrassForReclamation : FactStatus
  /-- 采集发菜。 -/
  collectNostoc : FactStatus
  /-- 位于水土流失重点预防区或者重点治理区。 -/
  keyPreventionOrTreatmentArea : FactStatus
  /-- 铲草皮。 -/
  cutTurf : FactStatus
  /-- 挖树兜。 -/
  digTreeStumps : FactStatus
  /-- 采挖虫草、甘草、麻黄等所列药材。 -/
  digListedHerbs : FactStatus
  /-- 采挖达到“滥挖”程度。 -/
  indiscriminateDigging : FactStatus
  /-- 实施经外部核定属于“等”内其他重点区域破坏活动。 -/
  otherKeyAreaDestructiveActivity : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art895P6ForestGrassProhibition (f : Art895P6Facts) : FactStatus :=
  f.destroyForestForReclamation.or f.destroyGrassForReclamation

@[legal_model] def art895P6NostocProhibition (f : Art895P6Facts) : FactStatus :=
  f.collectNostoc

@[legal_model] def art895P6KeyAreaProhibition (f : Art895P6Facts) : FactStatus :=
  f.keyPreventionOrTreatmentArea.and
    (((f.cutTurf.or f.digTreeStumps).or
      (f.digListedHerbs.and f.indiscriminateDigging)).or
      f.otherKeyAreaDestructiveActivity)

@[legal_model] def art895P6Model :
    LegalModel (Art895P6Facts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 895 "6"
        "禁止毁林、毁草开垦和采集发菜。禁止在水土流失重点预防区和重点治理区铲草皮、挖树兜或者滥挖虫草、甘草、麻黄等。"
     methods := [.literal]
     conclusion := "毁林开垦、毁草开垦与采集发菜为无区域限定的禁止；重点预防区或重点治理区内的铲草皮、挖树兜、滥挖虫草甘草麻黄等及经核定的其他同类活动另受禁止。"
     scopeNote := "“滥挖”仅修饰所列药材采挖，不把未达滥挖程度的采挖一律当作禁止；其他未列行为是否属“等”由有权机关核定，不由模型封闭列举。"
     assumptions := ["明列的毁林、毁草开垦、采集发菜、铲草皮、挖树兜不以重点区域或程度为额外要件。",
       "虫草、甘草、麻黄等药材采挖须同时具备“滥挖”程度要件。",
       "“等”保留开放列举，其他重点区域活动的认定不得由模型自行补足。"]
     externalFacts := ["是否毁林开垦、毁草开垦、采集发菜；是否位于重点预防区或重点治理区；是否铲草皮、挖树兜、采挖虫草甘草麻黄等；是否达到滥挖程度；其他活动是否属于“等”内情形。"] },
   fun f => (art895P6ForestGrassProhibition f, art895P6NostocProhibition f,
     art895P6KeyAreaProhibition f)⟩

theorem forest_grass_nostoc_key_area_iffs (f : Art895P6Facts) :
    (art895P6ForestGrassProhibition f = .established ↔
      f.destroyForestForReclamation = .established ∨
        f.destroyGrassForReclamation = .established) ∧
    (art895P6NostocProhibition f = .established ↔ f.collectNostoc = .established) ∧
    (art895P6KeyAreaProhibition f = .established ↔
      f.keyPreventionOrTreatmentArea = .established ∧
        (f.cutTurf = .established ∨ f.digTreeStumps = .established ∨
          (f.digListedHerbs = .established ∧ f.indiscriminateDigging = .established) ∨
          f.otherKeyAreaDestructiveActivity = .established)) := by
  have hor : ∀ a b : FactStatus,
      a.or b = .established ↔ a = .established ∨ b = .established := by
    intro a b; cases a <;> cases b <;> decide
  simp [art895P6ForestGrassProhibition, art895P6NostocProhibition,
    art895P6KeyAreaProhibition, FactStatus.and_eq_established_iff, hor, or_assoc]

theorem non_indiscriminate_digging_not_prohibited (f : Art895P6Facts)
    (hArea : f.keyPreventionOrTreatmentArea = .established)
    (hHerbs : f.digListedHerbs = .established)
    (hNotExcessive : f.indiscriminateDigging = .negated)
    (hTurf : f.cutTurf = .negated)
    (hStumps : f.digTreeStumps = .negated)
    (hOther : f.otherKeyAreaDestructiveActivity = .negated) :
    art895P6KeyAreaProhibition f = .negated := by
  simp [art895P6KeyAreaProhibition, hArea, hHerbs, hNotExcessive, hTurf, hStumps,
    hOther, FactStatus.and, FactStatus.or]

/-! ## 第896条：防护林采伐限制与采伐防治、更新义务 -/

@[legal_model] structure Art896Facts where
  /-- 属于水源涵养林、水土保持林、防风固沙林等防护林（含“等”内外部核定类型）。 -/
  protectionForest : FactStatus
  /-- 采伐属于抚育或者更新性质。未实施采伐时取 `.negated`（无抚育或更新性质采伐事实）；
  若因事实未查取 `.undetermined`，本款限制结论亦同，均不成立违反。 -/
  tendingOrRegenerationCut : FactStatus
  /-- 实施林木采伐。 -/
  harvestingConducted : FactStatus
  /-- 存在采伐区或者集材道。 -/
  harvestAreaOrSkidTrailExists : FactStatus
  /-- 对采伐区、集材道采取防止水土流失措施。 -/
  erosionPreventionMeasuresTaken : FactStatus
  /-- 采伐后及时更新造林。 -/
  timelyReforestation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art896RestrictedCutViolation (f : Art896Facts) : FactStatus :=
  (f.protectionForest.and f.harvestingConducted).and f.tendingOrRegenerationCut.not

@[legal_model] def art896ErosionMeasuresBreach (f : Art896Facts) : FactStatus :=
  (f.harvestingConducted.and f.harvestAreaOrSkidTrailExists).and
    f.erosionPreventionMeasuresTaken.not

@[legal_model] def art896ReforestationBreach (f : Art896Facts) : FactStatus :=
  f.harvestingConducted.and f.timelyReforestation.not

@[legal_model] def art896Model :
    LegalModel (Art896Facts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 896 "1"
        "林木采伐应当采用合理方式，严格控制皆伐；对水源涵养林、水土保持林、防风固沙林等防护林只能进行抚育和更新性质的采伐；对采伐区和集材道应当采取防止水土流失的措施，并在采伐后及时更新造林。"
     methods := [.literal]
     conclusion := "防护林上实施采伐时，只能进行抚育、更新性质采伐，其他性质采伐触及禁止；未实施采伐时不触发该限制。对采伐区、集材道须采取防止水土流失措施，采伐后须及时更新造林。"
     scopeNote := "“严格控制皆伐”并非一律禁止皆伐，本模型不把严格控制或合理方式推成无条件禁止；不判断采伐许可、更新技术标准或处罚。"
     assumptions := ["“等防护林”的开放范围由有权机关按森林类别核定。",
       "抚育、更新性质采伐以外部核定为准；仅当防护林上实际实施采伐且该采伐非抚育、更新性质时触发禁止。未实施采伐时 tendingOrRegenerationCut 取 .negated（或 .undetermined），不因该字段否定而认定违反。",
       "采伐区、集材道防流失措施与采伐后及时更新造林分别以履行事实核验。"]
     externalFacts := ["是否属于防护林及何种防护林；采伐是否属于抚育或更新性质；是否实施采伐及存在采伐区或集材道；是否采取防流失措施；采伐后是否及时更新造林。"] },
   fun f => (art896RestrictedCutViolation f, art896ErosionMeasuresBreach f,
     art896ReforestationBreach f)⟩

theorem protection_forest_cut_violation_iff (f : Art896Facts) :
    art896RestrictedCutViolation f = .established ↔
      f.protectionForest = .established ∧ f.harvestingConducted = .established ∧
        f.tendingOrRegenerationCut = .negated := by
  have hnot : ∀ a : FactStatus, a.not = .established ↔ a = .negated := by
    intro a; cases a <;> decide
  simp [art896RestrictedCutViolation, FactStatus.and_eq_established_iff, hnot, and_assoc]

theorem no_harvesting_no_restricted_cut_violation (f : Art896Facts)
    (hNoHarvest : f.harvestingConducted = .negated) :
    art896RestrictedCutViolation f = .negated := by
  have handNegRight : ∀ a : FactStatus, a.and .negated = .negated := by
    intro a; cases a <;> rfl
  have handNegLeft : ∀ a : FactStatus, FactStatus.and .negated a = .negated := by
    intro a; cases a <;> rfl
  unfold art896RestrictedCutViolation
  rw [hNoHarvest, handNegRight]
  exact handNegLeft _

theorem harvest_breaches_iff (f : Art896Facts) :
    (art896ErosionMeasuresBreach f = .established ↔
      f.harvestingConducted = .established ∧
        f.harvestAreaOrSkidTrailExists = .established ∧
        f.erosionPreventionMeasuresTaken = .negated) ∧
    (art896ReforestationBreach f = .established ↔
      f.harvestingConducted = .established ∧ f.timelyReforestation = .negated) := by
  have hnot : ∀ a : FactStatus, a.not = .established ↔ a = .negated := by
    intro a; cases a <;> decide
  simp [art896ErosionMeasuresBreach, art896ReforestationBreach,
    FactStatus.and_eq_established_iff, hnot, and_assoc]

/-! ## 第897条第2款：水土保持方案编制、报批与按批准方案实施 -/

@[legal_model] structure Art897P2Facts where
  /-- 位于山区、丘陵区或者风沙区。 -/
  mountainHillyWindSandArea : FactStatus
  /-- 位于水土保持规划确定的容易发生水土流失的其他区域。 -/
  planDesignatedOtherArea : FactStatus
  /-- 开办可能造成水土流失的生产建设项目。 -/
  possibleErosionProject : FactStatus
  /-- 已编制水土保持方案。 -/
  planPrepared : FactStatus
  /-- 已报县级以上人民政府水行政主管部门审批。 -/
  submittedToWaterAuthorityForApproval : FactStatus
  /-- 水土保持方案已获批准。 -/
  planApproved : FactStatus
  /-- 已按照经批准的水土保持方案采取水土流失预防和治理措施。 -/
  measuresAccordingToApprovedPlan : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art897P2Applies (f : Art897P2Facts) : FactStatus :=
  (f.mountainHillyWindSandArea.or f.planDesignatedOtherArea).and
    f.possibleErosionProject

@[legal_model] def art897P2PreparationBreach (f : Art897P2Facts) : FactStatus :=
  (art897P2Applies f).and f.planPrepared.not

@[legal_model] def art897P2ApprovalSubmissionBreach (f : Art897P2Facts) : FactStatus :=
  (art897P2Applies f).and f.submittedToWaterAuthorityForApproval.not

@[legal_model] def art897P2ImplementationBreach (f : Art897P2Facts) : FactStatus :=
  (art897P2Applies f).and
    (f.planApproved.and f.measuresAccordingToApprovedPlan).not

@[legal_model] def art897P2Model :
    LegalModel (Art897P2Facts → FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 897 "2"
        "在山区、丘陵区、风沙区以及水土保持规划确定的容易发生水土流失的其他区域开办可能造成水土流失的生产建设项目，生产建设单位应当编制水土保持方案，报县级以上人民政府水行政主管部门审批，并按照经批准的水土保持方案，采取水土流失预防和治理措施。"
     methods := [.literal]
     conclusion := "除山区、丘陵区、风沙区外，其他区域须经水土保持规划确定才进入本款；开办可能造成水土流失的生产建设项目时，应编制方案、报县级以上水行政主管部门审批，并按经批准方案采取预防和治理措施。"
     scopeNote := "“可能造成水土流失”为外部事实；其他区域以规划确定为要件，不由模型推定。仅核三项义务的触发与违反，不判断审批结论、方案技术内容、第三款防治标准或处罚。"
     assumptions := ["规划确定的“其他区域”以有权规划文件及核定事实输入；未核定不推定为属于或不属于。",
       "审批结论与按批准方案实施分别取证；未获批准或未按批准方案履行的违反仅在适用范围成立时确认。"]
     externalFacts := ["是否位于山区、丘陵区、风沙区或规划确定的容易发生水土流失的其他区域；项目是否可能造成水土流失；是否编制方案、报请审批、获批准并按批准方案采取措施。"] },
   fun f => (art897P2Applies f, art897P2PreparationBreach f,
     art897P2ApprovalSubmissionBreach f, art897P2ImplementationBreach f)⟩

theorem plan_scope_and_breaches_iff (f : Art897P2Facts) :
    (art897P2Applies f = .established ↔
      (f.mountainHillyWindSandArea = .established ∨
        f.planDesignatedOtherArea = .established) ∧
        f.possibleErosionProject = .established) ∧
    (art897P2PreparationBreach f = .established ↔
      art897P2Applies f = .established ∧ f.planPrepared = .negated) ∧
    (art897P2ApprovalSubmissionBreach f = .established ↔
      art897P2Applies f = .established ∧
        f.submittedToWaterAuthorityForApproval = .negated) ∧
    (art897P2ImplementationBreach f = .established ↔
      art897P2Applies f = .established ∧
        (f.planApproved = .negated ∨ f.measuresAccordingToApprovedPlan = .negated)) := by
  have hor : ∀ a b : FactStatus,
      a.or b = .established ↔ a = .established ∨ b = .established := by
    intro a b; cases a <;> cases b <;> decide
  have hnot : ∀ a : FactStatus, a.not = .established ↔ a = .negated := by
    intro a; cases a <;> decide
  have handneg : ∀ a b : FactStatus,
      a.and b = .negated ↔ a = .negated ∨ b = .negated := by
    intro a b; cases a <;> cases b <;> decide
  simp [art897P2Applies, art897P2PreparationBreach, art897P2ApprovalSubmissionBreach,
    art897P2ImplementationBreach, FactStatus.and_eq_established_iff, hor, hnot, handneg]

theorem plan_other_area_pending (f : Art897P2Facts)
    (hNotNamed : f.mountainHillyWindSandArea = .negated)
    (hProject : f.possibleErosionProject = .established)
    (hDesignation : f.planDesignatedOtherArea = .undetermined) :
    art897P2Applies f = .undetermined ∧
    art897P2PreparationBreach f ≠ .established ∧
    art897P2ApprovalSubmissionBreach f ≠ .established ∧
    art897P2ImplementationBreach f ≠ .established := by
  have hApply : art897P2Applies f = .undetermined := by
    simp [art897P2Applies, hNotNamed, hProject, hDesignation,
      FactStatus.or, FactStatus.and]
  refine ⟨hApply, ?_, ?_, ?_⟩
  · simp [art897P2PreparationBreach, hApply, FactStatus.and_undetermined_not_established]
  · simp [art897P2ApprovalSubmissionBreach, hApply,
      FactStatus.and_undetermined_not_established]
  · simp [art897P2ImplementationBreach, hApply,
      FactStatus.and_undetermined_not_established]

/-! ## 第898条第1款：三同时、竣工验收与未验收/不合格不得投产 -/

@[legal_model] structure Art898P1Facts where
  /-- 属于依法应当编制水土保持方案的生产建设项目。 -/
  shouldPreparePlanProject : FactStatus
  /-- 水土保持设施与主体工程同时设计。 -/
  simultaneousDesign : FactStatus
  /-- 水土保持设施与主体工程同时施工。 -/
  simultaneousConstruction : FactStatus
  /-- 水土保持设施与主体工程同时投产使用。 -/
  simultaneousCommissioning : FactStatus
  /-- 已进行生产建设项目竣工验收。 -/
  completionAcceptanceHeld : FactStatus
  /-- 竣工验收中已验收水土保持设施。 -/
  facilitiesInspectedInAcceptance : FactStatus
  /-- 水土保持设施已经验收。 -/
  inspectionCompleted : FactStatus
  /-- 水土保持设施验收合格。 -/
  inspectionQualified : FactStatus
  /-- 生产建设项目已投产使用。 -/
  commissionedForUse : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art898P1SimultaneityBreach (f : Art898P1Facts) : FactStatus :=
  f.shouldPreparePlanProject.and
    ((f.simultaneousDesign.and f.simultaneousConstruction).and
      f.simultaneousCommissioning).not

@[legal_model] def art898P1AcceptanceInspectionBreach (f : Art898P1Facts) : FactStatus :=
  (f.shouldPreparePlanProject.and f.completionAcceptanceHeld).and
    f.facilitiesInspectedInAcceptance.not

@[legal_model] def art898P1CommissioningProhibitionViolation
    (f : Art898P1Facts) : FactStatus :=
  (f.shouldPreparePlanProject.and
    (f.inspectionCompleted.and f.inspectionQualified).not).and f.commissionedForUse

@[legal_model] def art898P1Model :
    LegalModel (Art898P1Facts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 898 "1"
        "依法应当编制水土保持方案的生产建设项目中的水土保持设施，应当与主体工程同时设计、同时施工、同时投产使用；生产建设项目竣工验收，应当验收水土保持设施；水土保持设施未经验收或者验收不合格的，生产建设项目不得投产使用。"
     methods := [.literal, .systematic]
     conclusion := "依法应编方案的项目，其水土保持设施须与主体工程同时设计、同时施工、同时投产使用；竣工验收须验收水土保持设施；设施未经验收或验收不合格时不得投产使用。"
     scopeNote := "按首句主语统领全款理解，三同时、验收与投产禁止适用于依法应编方案的生产建设项目；不判断何项目属于该范围、验收技术结论或处罚。"
     assumptions := ["三同时分别以与主体工程同时履行的时段事实输入，不把设计、施工、投产按同一日机械等同。",
       "验收合格以“经验收且合格”核验；未经验收或验收不合格均属不得投产使用情形。",
       "首句项目范围统领全款；如采其他范围解释，需另行核定适用对象。"]
     externalFacts := ["项目是否依法应编水土保持方案；三同时履行情况；竣工验收是否举行及是否验收水土保持设施；设施是否验收、是否合格；项目是否投产使用。"] },
   fun f => (art898P1SimultaneityBreach f, art898P1AcceptanceInspectionBreach f,
     art898P1CommissioningProhibitionViolation f)⟩

theorem three_simultaneous_and_acceptance_iffs (f : Art898P1Facts) :
    (art898P1SimultaneityBreach f = .established ↔
      f.shouldPreparePlanProject = .established ∧
        (f.simultaneousDesign = .negated ∨ f.simultaneousConstruction = .negated ∨
          f.simultaneousCommissioning = .negated)) ∧
    (art898P1AcceptanceInspectionBreach f = .established ↔
      f.shouldPreparePlanProject = .established ∧
        f.completionAcceptanceHeld = .established ∧
        f.facilitiesInspectedInAcceptance = .negated) := by
  have hnot : ∀ a : FactStatus, a.not = .established ↔ a = .negated := by
    intro a; cases a <;> decide
  have handneg : ∀ a b : FactStatus,
      a.and b = .negated ↔ a = .negated ∨ b = .negated := by
    intro a b; cases a <;> cases b <;> decide
  simp [art898P1SimultaneityBreach, art898P1AcceptanceInspectionBreach,
    FactStatus.and_eq_established_iff, hnot, handneg, or_assoc, and_assoc]

theorem commissioning_prohibition_iff (f : Art898P1Facts) :
    art898P1CommissioningProhibitionViolation f = .established ↔
      f.shouldPreparePlanProject = .established ∧
      f.commissionedForUse = .established ∧
      (f.inspectionCompleted = .negated ∨ f.inspectionQualified = .negated) := by
  have hnot : ∀ a : FactStatus, a.not = .established ↔ a = .negated := by
    intro a; cases a <;> decide
  have handneg : ∀ a b : FactStatus,
      a.and b = .negated ↔ a = .negated ∨ b = .negated := by
    intro a b; cases a <;> cases b <;> decide
  simp [art898P1CommissioningProhibitionViolation, FactStatus.and_eq_established_iff,
    hnot, handneg, and_comm, and_left_comm]

/-! ## 第898条第2款：水土保持补偿费缴纳义务 -/

@[legal_model] structure Art898P2Facts where
  /-- 位于山区、丘陵区或者风沙区。 -/
  mountainHillyWindSandArea : FactStatus
  /-- 位于水土保持规划确定的容易发生水土流失的其他区域。 -/
  planDesignatedOtherArea : FactStatus
  /-- 开办生产建设项目或者从事其他生产建设活动。 -/
  productionOrConstructionActivity : FactStatus
  /-- 损坏水土保持设施或者地貌植被。 -/
  damagesFacilitiesOrVegetation : FactStatus
  /-- 不能恢复原有水土保持功能。 -/
  cannotRestoreOriginalFunction : FactStatus
  /-- 已缴纳水土保持补偿费。 -/
  compensationFeePaid : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art898P2FeeDutyTrigger (f : Art898P2Facts) : FactStatus :=
  (((f.mountainHillyWindSandArea.or f.planDesignatedOtherArea).and
    f.productionOrConstructionActivity).and
    f.damagesFacilitiesOrVegetation).and f.cannotRestoreOriginalFunction

@[legal_model] def art898P2NonpaymentBreach (f : Art898P2Facts) : FactStatus :=
  (art898P2FeeDutyTrigger f).and f.compensationFeePaid.not

@[legal_model] def art898P2Model :
    LegalModel (Art898P2Facts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 898 "2"
        "在山区、丘陵区、风沙区以及水土保持规划确定的容易发生水土流失的其他区域开办生产建设项目或者从事其他生产建设活动，损坏水土保持设施、地貌植被，不能恢复原有水土保持功能的，应当缴纳水土保持补偿费，专项用于水土流失预防和治理。"
     methods := [.literal]
     conclusion := "在所列区域开办生产建设项目或从事其他生产建设活动，损坏水土保持设施、地貌植被且不能恢复原有水土保持功能的，触发缴纳水土保持补偿费义务；未缴纳时成立违反。"
     scopeNote := "仅核补偿费缴纳义务的四个条件及未缴纳违反；不判断收费标准、计算方式、减免、专项使用监管或处罚。"
     assumptions := ["区域、活动、损坏与不能恢复四项条件须并存；能够恢复原有功能时不触发本款缴费义务。",
       "“不能恢复原有水土保持功能”以有权机关核定事实输入。"]
     externalFacts := ["是否位于山区、丘陵区、风沙区或规划确定的其他区域；是否开办生产建设项目或从事其他生产建设活动；是否损坏水土保持设施或地貌植被；是否不能恢复原有水土保持功能；是否已缴纳补偿费。"] },
   fun f => (art898P2FeeDutyTrigger f, art898P2NonpaymentBreach f)⟩

theorem compensation_fee_rules_iff (f : Art898P2Facts) :
    (art898P2FeeDutyTrigger f = .established ↔
      (f.mountainHillyWindSandArea = .established ∨
        f.planDesignatedOtherArea = .established) ∧
        f.productionOrConstructionActivity = .established ∧
        f.damagesFacilitiesOrVegetation = .established ∧
        f.cannotRestoreOriginalFunction = .established) ∧
    (art898P2NonpaymentBreach f = .established ↔
      art898P2FeeDutyTrigger f = .established ∧ f.compensationFeePaid = .negated) := by
  have hor : ∀ a b : FactStatus,
      a.or b = .established ↔ a = .established ∨ b = .established := by
    intro a b; cases a <;> cases b <;> decide
  have hnot : ∀ a : FactStatus, a.not = .established ↔ a = .negated := by
    intro a; cases a <;> decide
  simp [art898P2FeeDutyTrigger, art898P2NonpaymentBreach,
    FactStatus.and_eq_established_iff, hor, hnot, and_assoc]

/-! ## 第903条第1款：已开垦禁止陡坡地的生态修复与替代路径 -/

@[legal_model] structure Art903P1Facts where
  /-- 已在禁止开垦的陡坡地上开垦种植农作物。 -/
  prohibitedSteepLandReclaimedCrops : FactStatus
  /-- 耕地短缺。 -/
  farmlandShortage : FactStatus
  /-- 退耕确有困难。 -/
  returnFarmingTrulyDifficult : FactStatus
  /-- 已按国家规定进行生态修复。 -/
  ecologicalRestorationPerNationalRules : FactStatus
  /-- 已修建梯田或者采取其他水土保持措施。 -/
  terracesOrOtherSoilMeasures : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art903P1AlternativeRouteTrigger (f : Art903P1Facts) : FactStatus :=
  f.prohibitedSteepLandReclaimedCrops.and
    (f.farmlandShortage.or f.returnFarmingTrulyDifficult)

@[legal_model] def art903P1GeneralRestorationBreach (f : Art903P1Facts) : FactStatus :=
  (f.prohibitedSteepLandReclaimedCrops.and
    (f.farmlandShortage.or f.returnFarmingTrulyDifficult).not).and
      f.ecologicalRestorationPerNationalRules.not

@[legal_model] def art903P1AlternativeRouteBreach (f : Art903P1Facts) : FactStatus :=
  (art903P1AlternativeRouteTrigger f).and f.terracesOrOtherSoilMeasures.not

@[legal_model] def art903P1Model :
    LegalModel (Art903P1Facts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 903 "1"
        "已在禁止开垦的陡坡地上开垦种植农作物的，应当按照国家规定进行生态修复；耕地短缺、退耕确有困难的，应当修建梯田或者采取其他水土保持措施。"
     methods := [.literal, .systematic]
     conclusion := "已在禁止开垦陡坡地开垦种植农作物的，原则应按国家规定进行生态修复；耕地短缺或退耕确有困难时，触发修建梯田或采取其他水土保持措施路径，未履行该路径措施时成立违反。"
     scopeNote := "“禁止开垦的陡坡地”以第895条第5款及相关规定核定的禁止开垦陡坡地为外部事实，不由本模型重算坡度；两条路径按分号后为特殊情形替代路径理解，是否并行适用留待复核。"
     assumptions := ["耕地短缺、退耕确有困难按顿号并列两项条件处理，任一成立即触发替代路径；两项均以外部事实核定。",
       "按替代路径理解：替代条件成立时不以未生态修复单独确认一般路径违反；如采并行适用说需另行核定。"]
     externalFacts := ["是否已在禁止开垦的陡坡地开垦种植农作物；是否耕地短缺或退耕确有困难；是否按国家规定进行生态修复；是否修建梯田或采取其他水土保持措施。"] },
   fun f => (art903P1AlternativeRouteTrigger f, art903P1GeneralRestorationBreach f,
     art903P1AlternativeRouteBreach f)⟩

theorem steep_reclaimed_restoration_rules_iff (f : Art903P1Facts) :
    (art903P1AlternativeRouteTrigger f = .established ↔
      f.prohibitedSteepLandReclaimedCrops = .established ∧
        (f.farmlandShortage = .established ∨
          f.returnFarmingTrulyDifficult = .established)) ∧
    (art903P1GeneralRestorationBreach f = .established ↔
      f.prohibitedSteepLandReclaimedCrops = .established ∧
        f.farmlandShortage = .negated ∧
        f.returnFarmingTrulyDifficult = .negated ∧
        f.ecologicalRestorationPerNationalRules = .negated) ∧
    (art903P1AlternativeRouteBreach f = .established ↔
      f.prohibitedSteepLandReclaimedCrops = .established ∧
        (f.farmlandShortage = .established ∨
          f.returnFarmingTrulyDifficult = .established) ∧
        f.terracesOrOtherSoilMeasures = .negated) := by
  have hor : ∀ a b : FactStatus,
      a.or b = .established ↔ a = .established ∨ b = .established := by
    intro a b; cases a <;> cases b <;> decide
  have horneg : ∀ a b : FactStatus,
      a.or b = .negated ↔ a = .negated ∧ b = .negated := by
    intro a b; cases a <;> cases b <;> decide
  have hnot : ∀ a : FactStatus, a.not = .established ↔ a = .negated := by
    intro a; cases a <;> decide
  simp [art903P1AlternativeRouteTrigger, art903P1GeneralRestorationBreach,
    art903P1AlternativeRouteBreach, FactStatus.and_eq_established_iff, hor, horneg, hnot,
    and_assoc]

/-! ## 第903条第2款：禁止开垦坡度以下坡耕地的措施义务 -/

@[legal_model] structure Art903P2Facts where
  /-- 位于禁止开垦坡度以下的坡耕地。 -/
  belowProhibitedReclamationSlope : FactStatus
  /-- 在该坡耕地开垦种植农作物。 -/
  croplandOnSlope : FactStatus
  /-- 已采取修建梯田、坡面水系整治、蓄水保土耕作或退耕之一。 -/
  adoptedListedMeasure : FactStatus
  /-- 已采取经外部核定属于“等”内其他水土保持措施。 -/
  otherSoilConservationMeasure : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art903P2Breach (f : Art903P2Facts) : FactStatus :=
  (f.belowProhibitedReclamationSlope.and f.croplandOnSlope).and
    (f.adoptedListedMeasure.or f.otherSoilConservationMeasure).not

@[legal_model] def art903P2Model : LegalModel (Art903P2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 903 "2"
        "在禁止开垦坡度以下的坡耕地上开垦种植农作物的，应当根据不同情况，采取修建梯田、坡面水系整治、蓄水保土耕作或者退耕等水土保持措施。"
     methods := [.literal]
     conclusion := "在禁止开垦坡度以下坡耕地开垦种植农作物的，应采取明列四类措施之一，或经核定属于“等”内其他水土保持措施；明列措施与经核定其他措施均无时成立违反。"
     scopeNote := "“根据情况”要求的措施适配性及“等”内其他措施由有权机关核定；本模型只核明列措施或经核定其他措施任一具备，不自行补列措施种类，不重算禁止开垦坡度。"
     assumptions := ["明列四类措施任一完成即满足明列路径；不判断个案选择是否最适当。",
       "“等”保留开放列举，未明列措施须经外部核定属于水土保持措施。"]
     externalFacts := ["是否位于禁止开垦坡度以下的坡耕地；是否开垦种植农作物；是否采取明列四类措施之一；其他措施是否属于“等”内水土保持措施。"] },
   art903P2Breach⟩

theorem below_slope_measures_breach_iff (f : Art903P2Facts) :
    art903P2Breach f = .established ↔
      f.belowProhibitedReclamationSlope = .established ∧
      f.croplandOnSlope = .established ∧
      f.adoptedListedMeasure = .negated ∧
      f.otherSoilConservationMeasure = .negated := by
  have hnot : ∀ a : FactStatus, a.not = .established ↔ a = .negated := by
    intro a; cases a <;> decide
  have horneg : ∀ a b : FactStatus,
      a.or b = .negated ↔ a = .negated ∧ b = .negated := by
    intro a b; cases a <;> cases b <;> decide
  simp [art903P2Breach, FactStatus.and_eq_established_iff, hnot, horneg, and_assoc]

end CnLaw.Semantics.Ecology.EcologicalCode.SoilWaterConservation
