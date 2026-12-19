import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国生态环境法典》大气污染防治分编核心规则

2026 年通过，2026-08-15 施行。语料锚点：
`lexifina/china-law@8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f`
`法律/生态环境法典/第0XXX条.md`（第 187–265 条为大气污染防治分编）。

本模块按第 202、207、227、240、243、250、259、262、263、264 条建立可判定规则：
燃煤洗选与有毒有害煤炭、高污染燃料禁燃区、机动车环保召回、施工扬尘与裸露土地、
物料堆场围挡高度、餐饮油烟与露天烧烤、重点区域煤炭等量减量替代、重污染天气预案、
预警信息发布禁止与应急响应启动。

所有事实以 `FactStatus` 三值表示；未核定事实不推定为成立，也不推定为违法。各模型
仅判断本条直接触发的义务、禁令或违反状态，不判断行政管辖、裁量处罚、其他法律
责任或行政许可效力。金额、期限与标准数值均未自行设定；条文中的高度、月数等
比较仅在外部核定的同一计量口径下作临界检验。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.AirPollution
open CnLaw CnLaw.Organization

/-! ## 三值逻辑辅助恒等式（非法律判断） -/

@[legal_auxiliary "三值逻辑恒等式，供各条定理化简复用"]
private theorem fs_not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by cases a <;> decide

@[legal_auxiliary "三值逻辑恒等式，供各条定理化简复用"]
private theorem fs_not_eq_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by cases a <;> decide

@[legal_auxiliary "三值逻辑恒等式，供各条定理化简复用"]
private theorem fs_and_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑恒等式，供各条定理化简复用"]
private theorem fs_or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑恒等式，供各条定理化简复用"]
private theorem fs_ofBool_true_iff (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by cases b <;> decide

@[legal_auxiliary "三值逻辑恒等式，供各条定理化简复用"]
private theorem fs_ofBool_negated_iff (b : Bool) :
    FactStatus.ofBool b = .negated ↔ b = false := by cases b <;> decide

@[legal_auxiliary "三值合取成立条件的展开与重排"]
private theorem fs_and3_established_iff (a b c : FactStatus) :
    ((a.and b).and c) = .established ↔
      a = .established ∧ b = .established ∧ c = .established := by
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff]
  constructor
  · rintro ⟨⟨ha, hb⟩, hc⟩; exact ⟨ha, hb, hc⟩
  · rintro ⟨ha, hb, hc⟩; exact ⟨⟨ha, hb⟩, hc⟩

@[legal_auxiliary "三值合取成立条件的展开与重排"]
private theorem fs_and4_established_iff (a b c d : FactStatus) :
    (((a.and b).and c).and d) = .established ↔
      a = .established ∧ b = .established ∧ c = .established ∧ d = .established := by
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_established_iff]
  constructor
  · rintro ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩; exact ⟨ha, hb, hc, hd⟩
  · rintro ⟨ha, hb, hc, hd⟩; exact ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩

@[legal_auxiliary "三值合取左项不成立时，合取结果亦不成立"]
private theorem fs_and_ne_established (a b : FactStatus) (h : a ≠ .established) :
    a.and b ≠ .established := by
  cases a <;> cases b <;> simp_all [FactStatus.and]

@[legal_auxiliary "三值合取否定条件的展开与重排"]
private theorem fs_not_and3_established_iff (a b c : FactStatus) :
    ((a.and b).and c).not = .established ↔
      a = .negated ∨ b = .negated ∨ c = .negated := by
  rw [fs_not_eq_established_iff, fs_and_negated_iff, fs_and_negated_iff, or_assoc]

@[legal_auxiliary "三值合取否定条件的展开与重排"]
private theorem fs_not_and4_established_iff (a b c d : FactStatus) :
    (((a.and b).and c).and d).not = .established ↔
      a = .negated ∨ b = .negated ∨ c = .negated ∨ d = .negated := by
  rw [fs_not_eq_established_iff, fs_and_negated_iff, fs_and_negated_iff,
      fs_and_negated_iff, or_assoc, or_assoc]

/-! ## 第 202 条：煤炭洗选设施与有毒有害煤炭开采禁止 -/

@[legal_source] def art202p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 202, "1"⟩
  quotation := "国家推行煤炭洗选加工，降低煤炭的硫分和灰分，限制高硫分、高灰分煤炭的开采。新建煤矿应当同步建设配套的煤炭洗选设施，使煤炭的硫分、灰分含量达到规定标准；已建成的煤矿除所采煤炭属于低硫分、低灰分或者根据已达标排放的燃煤电厂要求不需要洗选的外，应当限期建成配套的煤炭洗选设施。"

@[legal_source] def art202p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 202, "2"⟩
  quotation := "禁止开采含放射性和砷等有毒有害物质超过规定标准的煤炭。"

@[legal_model] structure CoalMine where
  newMine : FactStatus
  existingMine : FactStatus
  lowSulfurLowAsh : FactStatus
  powerPlantWaiver : FactStatus
  washingBuilt : FactStatus

@[legal_model] def washingDuty (m : CoalMine) : FactStatus :=
  m.newMine.or (m.existingMine.and (m.lowSulfurLowAsh.or m.powerPlantWaiver).not)

@[legal_model] def washingBreach (m : CoalMine) : FactStatus :=
  (washingDuty m).and m.washingBuilt.not

@[legal_model] def washing : LegalModel (CoalMine → FactStatus) :=
  ⟨{ source := art202p1
     methods := [.literal]
     conclusion := "新建煤矿一律触发配套煤炭洗选设施义务；已建成煤矿仅在低硫分低灰分与达标排放燃煤电厂不需洗选两项法定例外均不成立时触发限期建成义务，义务成立而未建成即构成违反状态。"
     scopeNote := "仅判断设施建成义务及未建成的违反状态，不判断是否同步建设、是否在期限内，也不由未触发本款推出其他许可。"
     assumptions := ["煤矿新建或已建成身份、两项法定例外与配套洗选设施建成情况分别核定。"]
     externalFacts := ["煤矿建设状态、所采煤炭是否低硫分低灰分、已达标排放燃煤电厂是否要求不需洗选、配套煤炭洗选设施是否建成。"] },
   washingBreach⟩

theorem washing_duty_iff (m : CoalMine) :
    washingDuty m = .established ↔
      m.newMine = .established ∨
        (m.existingMine = .established ∧
          (m.lowSulfurLowAsh.or m.powerPlantWaiver) = .negated) := by
  unfold washingDuty
  rw [fs_or_established_iff, FactStatus.and_eq_established_iff, fs_not_eq_established_iff]

theorem washing_breach_iff (m : CoalMine) :
    washing.expected m = .established ↔
      washingDuty m = .established ∧ m.washingBuilt = .negated := by
  change washingBreach m = .established ↔ _
  unfold washingBreach
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff]

/-- 两项法定例外均未核定且新建与否已排除为已建成时，不得推定建成义务成立。 -/
theorem washing_exemption_unknown (m : CoalMine)
    (hnew : m.newMine = .negated) (hex : m.existingMine = .established)
    (hlow : m.lowSulfurLowAsh = .undetermined)
    (hpp : m.powerPlantWaiver = .undetermined) :
    washingDuty m = .undetermined := by
  unfold washingDuty
  rw [hnew, hex, hlow, hpp]
  decide

/-- 已建成煤矿落入任一法定例外时，本款建成义务不成立。 -/
theorem washing_exempt (m : CoalMine)
    (hnew : m.newMine = .negated) (hex : m.existingMine = .established)
    (hlow : m.lowSulfurLowAsh = .established) :
    washingDuty m = .negated := by
  unfold washingDuty
  rw [hnew, hex, hlow]
  cases m.powerPlantWaiver <;> decide

@[legal_model] def toxicCoalBan : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := art202p2
     methods := [.literal]
     conclusion := "开采含放射性和砷等有毒有害物质超过规定标准的煤炭的，落入禁止；未超过或超标事实未定时不推定为禁止成立。"
     scopeNote := "仅判断本款禁止的触发；不将放射性、砷限定为封闭清单，也不自行设定标准数值。"
     externalFacts := ["拟开采煤炭是否含放射性、砷等有毒有害物质以及是否超过规定标准。"] },
   fun exceeded => exceeded⟩

theorem toxic_coal_ban_iff (e : FactStatus) :
    toxicCoalBan.expected e = .established ↔ e = .established := Iff.rfl

theorem toxic_coal_ban_pending :
    toxicCoalBan.expected .undetermined = .undetermined := rfl

/-! ## 第 207 条：高污染燃料禁燃区 -/

@[legal_source] def art207p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 207, "1"⟩
  quotation := "设区的市级以上地方人民政府可以划定并公布高污染燃料禁燃区，并根据大气环境质量改善要求，逐步扩大高污染燃料禁燃区范围。高污染燃料的目录由国务院生态环境主管部门确定。"

@[legal_source] def art207p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 207, "2"⟩
  quotation := "在禁燃区内，禁止销售、燃用高污染燃料；禁止新建、扩建燃用高污染燃料的设施，已建成的，应当在设区的市级以上地方人民政府规定的期限内改用天然气、页岩气、液化石油气、电或者其他清洁低碳能源。"

@[legal_model] structure FuelZone where
  inZone : FactStatus
  highPollutionFuel : FactStatus
  soldOrUsed : FactStatus
  newOrExpandedFacility : FactStatus
  facilityBurnsHighPollutionFuel : FactStatus
  existingFacility : FactStatus
  deadlineExpired : FactStatus
  switchedToCleanEnergy : FactStatus

@[legal_model] def fuelSaleUseTrigger (z : FuelZone) : FactStatus :=
  (z.inZone.and z.highPollutionFuel).and z.soldOrUsed

@[legal_model] def newFuelFacilityTrigger (z : FuelZone) : FactStatus :=
  (z.inZone.and z.newOrExpandedFacility).and z.facilityBurnsHighPollutionFuel

@[legal_model] def existingFuelSwitchBreach (z : FuelZone) : FactStatus :=
  (((z.inZone.and z.existingFacility).and z.deadlineExpired).and
    z.switchedToCleanEnergy.not)

@[legal_model] structure FuelZoneOutcome where
  saleUseTriggered : FactStatus
  newFacilityTriggered : FactStatus
  switchBreach : FactStatus

@[legal_model] def fuelZone : LegalModel (FuelZone → FuelZoneOutcome) :=
  ⟨{ source := art207p2
     supporting := [⟨art207p1, .relatedProvision, "第1款限定禁燃区划定与高污染燃料目录。"⟩]
     methods := [.literal]
     conclusion := "禁燃区内销售或燃用高污染燃料，以及新建或扩建燃用高污染燃料的设施，分别触发禁止；仅新建或扩建设施而该设施不燃用高污染燃料的，不落入本项禁止。已建成设施须在规定期限内改用清洁低碳能源，期限届满仍未改用构成该义务的违反。"
     scopeNote := "三项分列，不由一项不成立推出其他项；新建、扩建禁止以该设施燃用高污染燃料为独立要件，不将禁燃区内新建、扩建不燃用高污染燃料的设施判为禁止。是否属于高污染燃料以国务院生态环境主管部门目录为准，改用期限由设区的市级以上地方人民政府规定，模型仅以外部事实表示期限届满。"
     assumptions := ["同一设施或行为的事实分别核对；不推定禁燃区范围或目录内容。"]
     externalFacts := ["是否位于禁燃区、是否属于高污染燃料目录所列燃料、销售或燃用行为、设施新建扩建或已建成状态、新建或扩建设施是否燃用高污染燃料、规定期限是否届满、是否改用清洁低碳能源。"] },
   fun z => ⟨fuelSaleUseTrigger z, newFuelFacilityTrigger z,
     existingFuelSwitchBreach z⟩⟩

theorem fuel_sale_use_iff (z : FuelZone) :
    (fuelZone.expected z).saleUseTriggered = .established ↔
      z.inZone = .established ∧ z.highPollutionFuel = .established ∧
      z.soldOrUsed = .established := by
  change fuelSaleUseTrigger z = .established ↔ _
  unfold fuelSaleUseTrigger
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff]
  constructor
  · rintro ⟨⟨hz, hf⟩, hs⟩; exact ⟨hz, hf, hs⟩
  · rintro ⟨hz, hf, hs⟩; exact ⟨⟨hz, hf⟩, hs⟩

theorem fuel_new_facility_iff (z : FuelZone) :
    (fuelZone.expected z).newFacilityTriggered = .established ↔
      z.inZone = .established ∧ z.newOrExpandedFacility = .established ∧
      z.facilityBurnsHighPollutionFuel = .established := by
  change newFuelFacilityTrigger z = .established ↔ _
  unfold newFuelFacilityTrigger
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff]
  constructor
  · rintro ⟨⟨hz, hn⟩, hf⟩; exact ⟨hz, hn, hf⟩
  · rintro ⟨hz, hn, hf⟩; exact ⟨⟨hz, hn⟩, hf⟩

theorem fuel_switch_breach_iff (z : FuelZone) :
    (fuelZone.expected z).switchBreach = .established ↔
      z.inZone = .established ∧ z.existingFacility = .established ∧
      z.deadlineExpired = .established ∧ z.switchedToCleanEnergy = .negated := by
  change existingFuelSwitchBreach z = .established ↔ _
  unfold existingFuelSwitchBreach
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_established_iff, fs_not_eq_established_iff]
  constructor
  · rintro ⟨⟨⟨hz, he⟩, hd⟩, hs⟩; exact ⟨hz, he, hd, hs⟩
  · rintro ⟨hz, he, hd, hs⟩; exact ⟨⟨⟨hz, he⟩, hd⟩, hs⟩

/-- 禁燃区是否成立未核定时，三项禁止与义务均不得推定为已触发。 -/
theorem fuel_zone_unknown_zone (z : FuelZone) (h : z.inZone = .undetermined) :
    (fuelZone.expected z).saleUseTriggered ≠ .established ∧
    (fuelZone.expected z).newFacilityTriggered ≠ .established ∧
    (fuelZone.expected z).switchBreach ≠ .established := by
  have hz : z.inZone ≠ .established := by rw [h]; decide
  have hsale : fuelSaleUseTrigger z ≠ .established := by
    unfold fuelSaleUseTrigger
    exact fs_and_ne_established _ _ (fs_and_ne_established _ _ hz)
  have hnew : newFuelFacilityTrigger z ≠ .established := by
    unfold newFuelFacilityTrigger
    exact fs_and_ne_established _ _
      (fs_and_ne_established _ _ hz)
  have hswitch : existingFuelSwitchBreach z ≠ .established := by
    unfold existingFuelSwitchBreach
    exact fs_and_ne_established _ _
      (fs_and_ne_established _ _
        (fs_and_ne_established _ _ hz))
  change fuelSaleUseTrigger z ≠ .established ∧
    newFuelFacilityTrigger z ≠ .established ∧
    existingFuelSwitchBreach z ≠ .established
  exact ⟨hsale, hnew, hswitch⟩

/-- 已按期改用清洁低碳能源的已建成设施，不成立本款逾期违反。 -/
theorem fuel_switch_compliant (z : FuelZone)
    (hz : z.inZone = .established) (he : z.existingFacility = .established)
    (hd : z.deadlineExpired = .established)
    (hs : z.switchedToCleanEnergy = .established) :
    (fuelZone.expected z).switchBreach = .negated := by
  change existingFuelSwitchBreach z = .negated
  unfold existingFuelSwitchBreach
  rw [hz, he, hd, hs]
  decide

/-! ## 第 227 条：机动车、非道路移动机械环保召回 -/

@[legal_source] def art227p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 227, "2"⟩
  quotation := "生产、进口企业获知机动车、非道路移动机械不符合大气污染物排放标准或者存在不合理排放大气污染物情形，属于设计、生产缺陷的，应当召回；未召回的，由国务院市场监督管理部门会同国务院生态环境主管部门责令其召回。"

@[legal_model] structure RecallCase where
  producerOrImporter : FactStatus
  knew : FactStatus
  noncompliantOrUnreasonable : FactStatus
  designOrProductionDefect : FactStatus
  recalled : FactStatus

@[legal_model] def recallDuty (c : RecallCase) : FactStatus :=
  (((c.producerOrImporter.and c.knew).and c.noncompliantOrUnreasonable).and
    c.designOrProductionDefect)

@[legal_model] def recallOrderBasis (c : RecallCase) : FactStatus :=
  (recallDuty c).and c.recalled.not

@[legal_model] structure RecallOutcome where
  duty : FactStatus
  orderBasis : FactStatus

@[legal_model] def vehicleRecall : LegalModel (RecallCase → RecallOutcome) :=
  ⟨{ source := art227p2
     methods := [.literal]
     conclusion := "生产、进口企业同时具备获知、不符合排放标准或存在不合理排放情形以及属于设计、生产缺陷时触发召回义务；义务成立而未召回时触发责令召回的事实基础。"
     scopeNote := "仅判断本款召回义务和责令召回的事实基础，不判断由哪个部门实际作出责令、召回实施方式或其他法律责任；获知与缺陷分别核定。"
     externalFacts := ["主体是否生产或进口企业、是否获知、是否不符合排放标准或存在不合理排放大气污染物情形、是否属于设计或生产缺陷、是否已召回。"] },
   fun c => ⟨recallDuty c, recallOrderBasis c⟩⟩

theorem recall_duty_iff (c : RecallCase) :
    (vehicleRecall.expected c).duty = .established ↔
      c.producerOrImporter = .established ∧ c.knew = .established ∧
      c.noncompliantOrUnreasonable = .established ∧
      c.designOrProductionDefect = .established := by
  change recallDuty c = .established ↔ _
  unfold recallDuty
  exact fs_and4_established_iff _ _ _ _

theorem recall_order_basis_iff (c : RecallCase) :
    (vehicleRecall.expected c).orderBasis = .established ↔
      (vehicleRecall.expected c).duty = .established ∧ c.recalled = .negated := by
  change recallOrderBasis c = .established ↔
    recallDuty c = .established ∧ c.recalled = .negated
  unfold recallOrderBasis
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff]

/-- 获知事实未核定时，不得推定召回义务或责令召回基础成立。 -/
theorem recall_knowledge_unknown (c : RecallCase)
    (hp : c.producerOrImporter = .established)
    (hk : c.knew = .undetermined)
    (hn : c.noncompliantOrUnreasonable = .established)
    (hd : c.designOrProductionDefect = .established)
    (hr : c.recalled = .negated) :
    (vehicleRecall.expected c).duty = .undetermined ∧
    (vehicleRecall.expected c).orderBasis = .undetermined := by
  have hduty : recallDuty c = .undetermined := by
    unfold recallDuty
    rw [hp, hk, hn, hd]
    decide
  change recallDuty c = .undetermined ∧ recallOrderBasis c = .undetermined
  constructor
  · exact hduty
  · unfold recallOrderBasis
    rw [hduty, hr]
    decide

/-- 缺陷不属于设计、生产缺陷时，即使获知或排放异常成立也不触发本款召回义务。 -/
theorem recall_no_defect (c : RecallCase)
    (hd : c.designOrProductionDefect = .negated) :
    (vehicleRecall.expected c).duty = .negated ∧
    (vehicleRecall.expected c).orderBasis = .negated := by
  have hduty : recallDuty c = .negated := by
    unfold recallDuty
    rw [hd]
    cases c.producerOrImporter <;> cases c.knew <;>
      cases c.noncompliantOrUnreasonable <;> decide
  change recallDuty c = .negated ∧ recallOrderBasis c = .negated
  constructor
  · exact hduty
  · unfold recallOrderBasis
    rw [hduty]
    rfl

/-! ## 第 240 条第 5 款：暂时不能开工建设用地的裸露地面覆盖 -/

@[legal_source] def art240p5 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 240, "5"⟩
  quotation := "暂时不能开工的建设用地，建设单位应当对裸露地面进行覆盖；超过三个月的，应当进行绿化、铺装或者遮盖。"

/-- 期间是否超过三个月：完整月数由外部核定，完整月数之外的不足一月剩余是否为正
    亦由外部核定，不将三个月折算为固定天数。满三个月且无正数剩余才不构成超过。 -/
@[legal_model] def exceedsThreeMonths (fullMonths : Nat) (partialMonth : FactStatus) :
    FactStatus :=
  if fullMonths < 3 then .negated
  else if fullMonths = 3 then partialMonth
  else .established

@[legal_model] structure IdleLand where
  temporarilyCannotStart : FactStatus
  bareGround : FactStatus
  fullMonths : Nat
  partialMonth : FactStatus
  covered : FactStatus
  greenedPavedOrCovered : FactStatus

@[legal_model] def idleCoverDuty (l : IdleLand) : FactStatus :=
  l.temporarilyCannotStart.and l.bareGround

@[legal_model] def idleCoverBreach (l : IdleLand) : FactStatus :=
  (idleCoverDuty l).and l.covered.not

@[legal_model] def idleExtendedDuty (l : IdleLand) : FactStatus :=
  (idleCoverDuty l).and (exceedsThreeMonths l.fullMonths l.partialMonth)

@[legal_model] def idleExtendedBreach (l : IdleLand) : FactStatus :=
  (idleExtendedDuty l).and l.greenedPavedOrCovered.not

@[legal_model] structure IdleLandOutcome where
  coverDuty : FactStatus
  coverBreach : FactStatus
  extendedDuty : FactStatus
  extendedBreach : FactStatus

@[legal_model] def idleLand : LegalModel (IdleLand → IdleLandOutcome) :=
  ⟨{ source := art240p5
     methods := [.literal]
     conclusion := "暂时不能开工且存在裸露地面的建设用地，建设单位应先行覆盖；按外部核定的期间严格超过三个月的，还应进行绿化、铺装或者遮盖。"
     scopeNote := "覆盖义务与超过三个月的绿化铺装遮盖义务分列；是否超过三个月依据外部核定的已届满完整月数与不足一月剩余期间是否为正判断：恰满三个月且无正数剩余不构成超过，已满三个月仍有正数剩余或已满四个月构成超过，已满三个月但剩余期间是否为正未核定时保持未定，不得推定为未超过。起算日、期间计算口径及不足整月处理由外部核定，本模型不将三个月折算为固定天数。"
     assumptions := ["fullMonths 为外部核定已届满的完整月数，partialMonth 表示完整月数之外是否存在正数剩余期间；模型只比较上述外部事实，不推算具体起止日期。"]
     externalFacts := ["是否暂时不能开工、是否存在裸露地面、已届满完整月数、是否存在不足一月的正数剩余期间、是否已覆盖、是否已绿化或铺装或遮盖。"] },
   fun l => ⟨idleCoverDuty l, idleCoverBreach l, idleExtendedDuty l,
     idleExtendedBreach l⟩⟩

theorem idle_land_cover_breach_iff (l : IdleLand) :
    (idleLand.expected l).coverBreach = .established ↔
      l.temporarilyCannotStart = .established ∧ l.bareGround = .established ∧
      l.covered = .negated := by
  change idleCoverBreach l = .established ↔ _
  unfold idleCoverBreach idleCoverDuty
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff,
      fs_not_eq_established_iff]
  constructor
  · rintro ⟨⟨ha, hb⟩, hc⟩; exact ⟨ha, hb, hc⟩
  · rintro ⟨ha, hb, hc⟩; exact ⟨⟨ha, hb⟩, hc⟩

theorem idle_land_extended_breach_iff (l : IdleLand) :
    (idleLand.expected l).extendedBreach = .established ↔
      l.temporarilyCannotStart = .established ∧ l.bareGround = .established ∧
      exceedsThreeMonths l.fullMonths l.partialMonth = .established ∧
      l.greenedPavedOrCovered = .negated := by
  change idleExtendedBreach l = .established ↔ _
  unfold idleExtendedBreach idleExtendedDuty idleCoverDuty
  rw [fs_and4_established_iff, fs_not_eq_established_iff]

/-- 三个月临界：恰满三个月且无剩余不构成超过；满三个月仍有正数剩余、或已满四个月
    构成超过；满三个月剩余期间未核定时保持未定；不足三个月不构成超过。 -/
theorem idle_land_three_month_boundary :
    exceedsThreeMonths 3 .negated = .negated ∧
    exceedsThreeMonths 3 .established = .established ∧
    exceedsThreeMonths 3 .undetermined = .undetermined ∧
    exceedsThreeMonths 4 .negated = .established ∧
    exceedsThreeMonths 2 .established = .negated ∧
    (∀ m : Nat, m < 3 → exceedsThreeMonths m .established = .negated) ∧
    (∀ m : Nat, 3 < m → exceedsThreeMonths m .negated = .established) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro m hm
    unfold exceedsThreeMonths
    rw [ite_eq_left hm]
  · intro m hm
    unfold exceedsThreeMonths
    have hnot : ¬ m < 3 := by omega
    rw [ite_eq_right hnot]
    have hne : ¬ m = 3 := by omega
    rw [ite_eq_right hne]

/-- 恰好满三个月且无正数剩余时，延长义务不成立；即使尚未绿化铺装遮盖亦然。 -/
theorem idle_land_at_three_months (l : IdleLand)
    (hc : l.temporarilyCannotStart = .established)
    (hb : l.bareGround = .established)
    (h3 : l.fullMonths = 3)
    (hnopart : l.partialMonth = .negated) :
    (idleLand.expected l).extendedDuty = .negated ∧
    (idleLand.expected l).extendedBreach = .negated := by
  have hcd : idleCoverDuty l = .established := by
    unfold idleCoverDuty
    rw [hc, hb]
    rfl
  have hm3 : exceedsThreeMonths l.fullMonths l.partialMonth = .negated := by
    unfold exceedsThreeMonths
    rw [h3, hnopart]
    rfl
  have hed : idleExtendedDuty l = .negated := by
    unfold idleExtendedDuty
    rw [hcd, hm3]
    rfl
  change idleExtendedDuty l = .negated ∧ idleExtendedBreach l = .negated
  constructor
  · exact hed
  · unfold idleExtendedBreach
    rw [hed]
    rfl

/-- 已满三个月但正数剩余期间是否未核定时，延长义务保持未定，不得推定为未超过。 -/
theorem idle_land_unknown_exceeds (l : IdleLand)
    (hc : l.temporarilyCannotStart = .established)
    (hb : l.bareGround = .established)
    (h3 : l.fullMonths = 3)
    (hpart : l.partialMonth = .undetermined) :
    (idleLand.expected l).extendedDuty = .undetermined := by
  have hcd : idleCoverDuty l = .established := by
    unfold idleCoverDuty
    rw [hc, hb]
    rfl
  have hm : exceedsThreeMonths l.fullMonths l.partialMonth = .undetermined := by
    unfold exceedsThreeMonths
    rw [h3, hpart]
    rfl
  change idleExtendedDuty l = .undetermined
  unfold idleExtendedDuty
  rw [hcd, hm]
  rfl

/-! ## 第 243 条：易产生扬尘物料堆存的密闭、围挡与覆盖 -/

@[legal_source] def art243p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 243, "1"⟩
  quotation := "贮存煤炭、煤矸石、煤渣、煤灰、水泥、石灰、石膏、砂土、铁矿石等易产生扬尘的物料应当密闭；不能密闭的，应当设置不低于堆放物高度的严密围挡，并采取有效覆盖措施防治扬尘污染。"

@[legal_model] structure DustPile where
  enclosed : FactStatus
  cannotEnclose : FactStatus
  enclosureProvided : FactStatus
  effectiveCover : FactStatus
  pileHeight : Nat
  enclosureHeight : Nat

@[legal_model] def enclosureTallEnough (p : DustPile) : FactStatus :=
  FactStatus.ofBool (decide (p.pileHeight ≤ p.enclosureHeight))

@[legal_model] def dustPileCompliant (p : DustPile) : FactStatus :=
  p.enclosed.or
    (((p.cannotEnclose.and p.enclosureProvided).and (enclosureTallEnough p)).and
      p.effectiveCover)

@[legal_model] def dustPileBreach (p : DustPile) : FactStatus :=
  (dustPileCompliant p).not

@[legal_model] def dustPile : LegalModel (DustPile → FactStatus) :=
  ⟨{ source := art243p1
     methods := [.literal]
     conclusion := "易产生扬尘物料应当密闭；不能密闭时，须同时设置高度不低于堆放物高度的严密围挡并采取有效覆盖措施，任一欠缺即构成本款要求的违反状态。"
     scopeNote := "围挡高度与堆放物高度以外部核定的同一计量口径比较，不自行规定具体米数；密闭成立时不再要求替代围挡。"
     assumptions := ["堆放物高度与围挡高度为同一计量口径下的外部核定整数。"]
     externalFacts := ["是否已密闭、是否不能密闭、是否设置围挡、围挡高度与堆放物高度、是否采取有效覆盖措施。"] },
   dustPileBreach⟩

/-- 密闭、不能密闭时的高度与围挡覆盖共同条件，逐项刻画违反状态。 -/
theorem dust_pile_breach_iff (p : DustPile) :
    dustPile.expected p = .established ↔
      p.enclosed = .negated ∧
        (p.cannotEnclose = .negated ∨ p.enclosureProvided = .negated ∨
          p.enclosureHeight < p.pileHeight ∨ p.effectiveCover = .negated) := by
  change dustPileBreach p = .established ↔ _
  unfold dustPileBreach dustPileCompliant enclosureTallEnough
  rw [fs_not_eq_established_iff, FactStatus.or_eq_negated_iff,
      fs_and_negated_iff, fs_and_negated_iff, fs_and_negated_iff,
      fs_ofBool_negated_iff, decide_eq_false_iff_not, Nat.not_le,
      or_assoc, or_assoc]

/-- 围挡高度等于堆放物高度即满足不低于要求；低一个计量单位即不足。 -/
theorem dust_pile_height_boundary (h : Nat) :
    dustPile.expected ⟨.negated, .established, .established, .established, h, h⟩ = .negated ∧
    dustPile.expected ⟨.negated, .established, .established, .established, h + 1, h⟩ =
      .established := by
  constructor
  · change dustPileBreach ⟨.negated, .established, .established, .established, h, h⟩ = .negated
    unfold dustPileBreach dustPileCompliant enclosureTallEnough
    have hdec : decide (h ≤ h) = true := decide_eq_true_eq.mpr (by omega)
    rw [hdec]
    rfl
  · change dustPileBreach
      ⟨.negated, .established, .established, .established, h + 1, h⟩ = .established
    unfold dustPileBreach dustPileCompliant enclosureTallEnough
    have hgt : ¬ h + 1 ≤ h := by omega
    have hdec : decide (h + 1 ≤ h) = false := decide_eq_false_iff_not.mpr hgt
    rw [hdec]
    rfl

/-- 是否不能密闭未核定时，即使围挡与覆盖已具备，也不得推定违反成立。 -/
theorem dust_pile_cannot_enclose_unknown (p : DustPile)
    (henc : p.enclosed = .negated)
    (hc : p.cannotEnclose = .undetermined)
    (hprov : p.enclosureProvided = .established)
    (hcover : p.effectiveCover = .established)
    (htall : p.pileHeight ≤ p.enclosureHeight) :
    dustPile.expected p = .undetermined := by
  change dustPileBreach p = .undetermined
  unfold dustPileBreach dustPileCompliant enclosureTallEnough
  rw [henc, hc, hprov, hcover]
  have hdec : decide (p.pileHeight ≤ p.enclosureHeight) = true :=
    decide_eq_true_eq.mpr htall
  rw [hdec]
  rfl

/-- 已密闭时无需再满足不能密闭之替代条件，违反状态为否定。 -/
theorem dust_pile_enclosed_compliant (p : DustPile)
    (h : p.enclosed = .established) :
    dustPile.expected p = .negated := by
  change dustPileBreach p = .negated
  unfold dustPileBreach dustPileCompliant
  rw [h]
  rfl

/-! ## 第 250 条：餐饮服务业油烟、选址禁止与露天烧烤 -/

@[legal_source] def art250p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 250, "2"⟩
  quotation := "排放油烟污染物的餐饮服务业经营者应当按照规定安装油烟净化等污染防治设施并保持正常使用。禁止在居民住宅楼、未配套设立专用烟道的商住综合楼以及商住综合楼内与居住层相邻的商业楼层内新建、改建、扩建产生油烟、异味、废气的餐饮服务项目。"

@[legal_source] def art250p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 250, "3"⟩
  quotation := "排放油烟污染物的餐饮服务业经营者应当采取有效措施，使污染物达标排放，并防止对附近居民的正常生活环境造成污染。"

@[legal_source] def art250p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 250, "4"⟩
  quotation := "任何单位和个人不得在当地人民政府禁止的时段和区域露天烧烤食品或者为露天烧烤食品提供场地。"

@[legal_model] structure CateringProject where
  newRenovationExpansion : FactStatus
  producesFumeOdorGas : FactStatus
  inResidentialBuilding : FactStatus
  inCommercialResidentialWithoutDedicatedFlue : FactStatus
  inCommercialFloorAdjacentToResidential : FactStatus

@[legal_model] def prohibitedCateringLocation (p : CateringProject) : FactStatus :=
  p.inResidentialBuilding.or
    (p.inCommercialResidentialWithoutDedicatedFlue.or
      p.inCommercialFloorAdjacentToResidential)

@[legal_model] def cateringSiteBan (p : CateringProject) : FactStatus :=
  (p.newRenovationExpansion.and p.producesFumeOdorGas).and
    (prohibitedCateringLocation p)

@[legal_model] def cateringSite : LegalModel (CateringProject → FactStatus) :=
  ⟨{ source := art250p2
     methods := [.literal]
     conclusion := "在居民住宅楼、未配套设立专用烟道的商住综合楼、商住综合楼内与居住层相邻的商业楼层三类场所之一，新建、改建、扩建产生油烟、异味、废气的餐饮服务项目，落入禁止。"
     scopeNote := "仅判断新建、改建、扩建项目是否落入本款禁止，不从本款不成立推出项目在其他条款下当然合法；场所类别逐项核定。"
     externalFacts := ["项目是否新建、改建或扩建，是否产生油烟、异味、废气，以及是否位于三类法定场所之一。"] },
   cateringSiteBan⟩

theorem catering_site_ban_iff (p : CateringProject) :
    cateringSite.expected p = .established ↔
      p.newRenovationExpansion = .established ∧
      p.producesFumeOdorGas = .established ∧
      (p.inResidentialBuilding = .established ∨
        p.inCommercialResidentialWithoutDedicatedFlue = .established ∨
        p.inCommercialFloorAdjacentToResidential = .established) := by
  change cateringSiteBan p = .established ↔ _
  unfold cateringSiteBan prohibitedCateringLocation
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff,
      fs_or_established_iff, fs_or_established_iff]
  constructor
  · rintro ⟨⟨hn, hp⟩, hl⟩; exact ⟨hn, hp, hl⟩
  · rintro ⟨hn, hp, hl⟩; exact ⟨⟨hn, hp⟩, hl⟩

/-- 既有餐饮项目不属于本款新建、改建、扩建禁止范围。 -/
theorem catering_existing_project (p : CateringProject)
    (h : p.newRenovationExpansion = .negated) :
    cateringSite.expected p = .negated := by
  change cateringSiteBan p = .negated
  unfold cateringSiteBan
  rw [h]
  cases p.producesFumeOdorGas <;> cases prohibitedCateringLocation p <;> decide

/-- 场所类别仅剩一项未核定时，不得推定禁止成立。 -/
theorem catering_site_unknown_location (p : CateringProject)
    (hn : p.newRenovationExpansion = .established)
    (hp : p.producesFumeOdorGas = .established)
    (hr : p.inResidentialBuilding = .negated)
    (hc : p.inCommercialResidentialWithoutDedicatedFlue = .negated)
    (ha : p.inCommercialFloorAdjacentToResidential = .undetermined) :
    cateringSite.expected p = .undetermined := by
  change cateringSiteBan p = .undetermined
  unfold cateringSiteBan prohibitedCateringLocation
  rw [hn, hp, hr, hc, ha]
  decide

@[legal_model] structure CateringOperator where
  emitsOilFume : FactStatus
  purificationInstalled : FactStatus
  purificationNormalUse : FactStatus
  dischargeStandardsMet : FactStatus
  nearbyResidentsProtected : FactStatus

@[legal_model] def cateringFacilityBreach (o : CateringOperator) : FactStatus :=
  o.emitsOilFume.and
    (o.purificationInstalled.and o.purificationNormalUse).not

@[legal_model] def cateringDischargeBreach (o : CateringOperator) : FactStatus :=
  o.emitsOilFume.and
    (o.dischargeStandardsMet.and o.nearbyResidentsProtected).not

@[legal_model] structure CateringOperatorOutcome where
  facilityBreach : FactStatus
  dischargeBreach : FactStatus

@[legal_model] def cateringOperator :
    LegalModel (CateringOperator → CateringOperatorOutcome) :=
  ⟨{ source := art250p2
     supporting := [⟨art250p3, .relatedProvision, "第3款另规定达标排放和防止影响附近居民。"⟩]
     methods := [.literal, .systematic]
     conclusion := "排放油烟污染物的餐饮服务业经营者须安装油烟净化等污染防治设施并保持正常使用，同时采取有效措施达标排放并防止影响附近居民正常生活环境；未安装、未正常使用、未达标或未防止影响分别构成相应违反状态。"
     scopeNote := "两项义务分列，不以设施安装替代达标排放，也不以达标排放免除设施正常使用义务。"
     externalFacts := ["是否排放油烟污染物、设施是否安装并保持正常使用、排放是否达标、是否防止对附近居民正常生活环境造成污染。"] },
   fun o => ⟨cateringFacilityBreach o, cateringDischargeBreach o⟩⟩

theorem catering_facility_breach_iff (o : CateringOperator) :
    (cateringOperator.expected o).facilityBreach = .established ↔
      o.emitsOilFume = .established ∧
        (o.purificationInstalled = .negated ∨
          o.purificationNormalUse = .negated) := by
  change cateringFacilityBreach o = .established ↔ _
  unfold cateringFacilityBreach
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff,
      fs_and_negated_iff]

theorem catering_discharge_breach_iff (o : CateringOperator) :
    (cateringOperator.expected o).dischargeBreach = .established ↔
      o.emitsOilFume = .established ∧
        (o.dischargeStandardsMet = .negated ∨
          o.nearbyResidentsProtected = .negated) := by
  change cateringDischargeBreach o = .established ↔ _
  unfold cateringDischargeBreach
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff,
      fs_and_negated_iff]

/-- 设施是否保持正常使用未核定时，不得推定设施义务违反；达标且防止影响已成立时排放义务不违反。 -/
theorem catering_operator_unknown_use (o : CateringOperator)
    (hemits : o.emitsOilFume = .established)
    (hinstalled : o.purificationInstalled = .established)
    (huse : o.purificationNormalUse = .undetermined)
    (hstd : o.dischargeStandardsMet = .established)
    (hprotect : o.nearbyResidentsProtected = .established) :
    (cateringOperator.expected o).facilityBreach = .undetermined ∧
    (cateringOperator.expected o).dischargeBreach = .negated := by
  change cateringFacilityBreach o = .undetermined ∧
    cateringDischargeBreach o = .negated
  unfold cateringFacilityBreach cateringDischargeBreach
  rw [hemits, hinstalled, huse, hstd, hprotect]
  decide

@[legal_model] structure OutdoorBarbecue where
  inGovernmentProhibitedTime : FactStatus
  inGovernmentProhibitedArea : FactStatus
  conductingOrProvidingSite : FactStatus

@[legal_model] def outdoorBarbecueBan (b : OutdoorBarbecue) : FactStatus :=
  (b.inGovernmentProhibitedTime.and b.inGovernmentProhibitedArea).and
    b.conductingOrProvidingSite

@[legal_model] def outdoorBarbecue : LegalModel (OutdoorBarbecue → FactStatus) :=
  ⟨{ source := art250p4
     methods := [.literal]
     conclusion := "在当地人民政府禁止的时段和区域同时成立时，露天烧烤食品或为其提供场地落入禁止。"
     scopeNote := "采用“禁止的时段和区域”的合取解读：行为须同时落入当地人民政府禁止的时段与区域，仅落入其中一项不构成本款禁止。该表述以“和”并列限定同一行为的时间与空间条件，不按“或者”择一扩张禁止范围；政府禁止时段和区域的范围由有权机关确定，不由本模型推定。"
     externalFacts := ["当地人民政府禁止的时段、禁止的区域、是否露天烧烤或提供场地。"] },
   outdoorBarbecueBan⟩

theorem outdoor_bbq_ban_iff (b : OutdoorBarbecue) :
    outdoorBarbecue.expected b = .established ↔
      b.inGovernmentProhibitedTime = .established ∧
      b.inGovernmentProhibitedArea = .established ∧
      b.conductingOrProvidingSite = .established := by
  change outdoorBarbecueBan b = .established ↔ _
  unfold outdoorBarbecueBan
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff]
  constructor
  · rintro ⟨⟨ht, ha⟩, hc⟩; exact ⟨ht, ha, hc⟩
  · rintro ⟨ht, ha, hc⟩; exact ⟨⟨ht, ha⟩, hc⟩

/-- 仅落入禁止时段而未落入禁止区域，不构成本款禁止。 -/
theorem outdoor_bbq_single_condition (b : OutdoorBarbecue)
    (htime : b.inGovernmentProhibitedTime = .established)
    (harea : b.inGovernmentProhibitedArea = .negated)
    (hact : b.conductingOrProvidingSite = .established) :
    outdoorBarbecue.expected b = .negated := by
  change outdoorBarbecueBan b = .negated
  unfold outdoorBarbecueBan
  rw [htime, harea, hact]
  decide

/-! ## 第 259 条：国家大气污染防治重点区域用煤项目等量或减量替代 -/

@[legal_source] def art259p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 259, "1"⟩
  quotation := "国家大气污染防治重点区域内新建、改建、扩建用煤项目的，应当实行煤炭的等量或者减量替代。"

@[legal_model] structure KeyRegionCoalProject where
  inKeyRegion : FactStatus
  newRenovationExpansion : FactStatus
  equalOrReducedSubstitution : FactStatus

@[legal_model] def coalSubstitutionDuty (p : KeyRegionCoalProject) : FactStatus :=
  p.inKeyRegion.and p.newRenovationExpansion

@[legal_model] def coalSubstitutionBreach (p : KeyRegionCoalProject) : FactStatus :=
  (coalSubstitutionDuty p).and p.equalOrReducedSubstitution.not

@[legal_model] structure CoalSubstitutionOutcome where
  duty : FactStatus
  breach : FactStatus

@[legal_model] def coalSubstitution :
    LegalModel (KeyRegionCoalProject → CoalSubstitutionOutcome) :=
  ⟨{ source := art259p1
     methods := [.literal]
     conclusion := "国家大气污染防治重点区域内新建、改建、扩建用煤项目触发煤炭等量或减量替代义务；义务成立而未实行等量或减量替代构成违反状态。"
     scopeNote := "仅判断本款等量或减量替代义务；重点区域范围、项目是否属于用煤项目以及替代是否达到等量或减量由外部核定，不自行设定计量口径或数值限值。"
     externalFacts := ["是否位于国家大气污染防治重点区域、是否新建改建扩建用煤项目、是否实行煤炭等量或减量替代。"] },
   fun p => ⟨coalSubstitutionDuty p, coalSubstitutionBreach p⟩⟩

theorem coal_substitution_duty_iff (p : KeyRegionCoalProject) :
    (coalSubstitution.expected p).duty = .established ↔
      p.inKeyRegion = .established ∧ p.newRenovationExpansion = .established := by
  change coalSubstitutionDuty p = .established ↔ _
  exact FactStatus.and_eq_established_iff _ _

theorem coal_substitution_breach_iff (p : KeyRegionCoalProject) :
    (coalSubstitution.expected p).breach = .established ↔
      (coalSubstitution.expected p).duty = .established ∧
      p.equalOrReducedSubstitution = .negated := by
  change coalSubstitutionBreach p = .established ↔
    coalSubstitutionDuty p = .established ∧
    p.equalOrReducedSubstitution = .negated
  unfold coalSubstitutionBreach
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff]

/-- 是否位于重点区域未核定时，不得推定替代义务或违反成立。 -/
theorem coal_substitution_unknown_region (p : KeyRegionCoalProject)
    (hregion : p.inKeyRegion = .undetermined)
    (hproj : p.newRenovationExpansion = .established)
    (hsub : p.equalOrReducedSubstitution = .negated) :
    (coalSubstitution.expected p).duty = .undetermined ∧
    (coalSubstitution.expected p).breach = .undetermined := by
  have hduty : coalSubstitutionDuty p = .undetermined := by
    unfold coalSubstitutionDuty
    rw [hregion, hproj]
    rfl
  change coalSubstitutionDuty p = .undetermined ∧
    coalSubstitutionBreach p = .undetermined
  constructor
  · exact hduty
  · unfold coalSubstitutionBreach
    rw [hduty, hsub]
    rfl

/-- 等量或减量替代成立时，不成立本款违反状态。 -/
theorem coal_substitution_compliant (p : KeyRegionCoalProject)
    (h : p.equalOrReducedSubstitution = .established) :
    (coalSubstitution.expected p).breach ≠ .established := by
  change coalSubstitutionBreach p ≠ .established
  unfold coalSubstitutionBreach
  rw [h]
  cases coalSubstitutionDuty p <;> decide

/-! ## 第 262 条：重污染天气应对预案制定、备案与公布 -/

@[legal_source] def art262p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 262, "1"⟩
  quotation := "设区的市级以上地方人民政府以及可能发生重污染天气的县级人民政府，应当制定重污染天气应对预案，报上一级人民政府生态环境主管部门备案并公布。"

@[legal_model] structure HeavyWeatherPlanCase where
  levelGovernment : FactStatus
  countyMayHaveHeavyPollution : FactStatus
  planFormulated : FactStatus
  filedWithHigherAuthority : FactStatus
  published : FactStatus

@[legal_model] def heavyPlanSubject (c : HeavyWeatherPlanCase) : FactStatus :=
  c.levelGovernment.or c.countyMayHaveHeavyPollution

@[legal_model] def heavyPlanCompliance (c : HeavyWeatherPlanCase) : FactStatus :=
  ((c.planFormulated.and c.filedWithHigherAuthority).and c.published)

@[legal_model] def heavyPlanBreach (c : HeavyWeatherPlanCase) : FactStatus :=
  (heavyPlanSubject c).and (heavyPlanCompliance c).not

@[legal_model] def heavyPlan : LegalModel (HeavyWeatherPlanCase → FactStatus) :=
  ⟨{ source := art262p1
     methods := [.literal]
     conclusion := "设区的市级以上地方人民政府以及可能发生重污染天气的县级人民政府负有制定预案、报上一级生态环境主管部门备案并公布的三项义务；主体成立而任一项未完成即构成违反状态。"
     scopeNote := "仅判断本款预案制定、备案、公布义务；可能发生重污染天气由外部核定，不推定具体县级政府名单或预案内容。"
     externalFacts := ["是否属于设区的市级以上地方人民政府或可能发生重污染天气的县级人民政府、是否制定预案、是否报上一级生态环境主管部门备案、是否公布。"] },
   heavyPlanBreach⟩

theorem heavy_plan_breach_iff (c : HeavyWeatherPlanCase) :
    heavyPlan.expected c = .established ↔
      (c.levelGovernment = .established ∨
        c.countyMayHaveHeavyPollution = .established) ∧
      (c.planFormulated = .negated ∨ c.filedWithHigherAuthority = .negated ∨
        c.published = .negated) := by
  change heavyPlanBreach c = .established ↔ _
  unfold heavyPlanBreach heavyPlanSubject heavyPlanCompliance
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff,
      fs_or_established_iff, fs_and_negated_iff, fs_and_negated_iff,
      or_assoc]

/-- 非设区的市级以上政府且无重污染天气可能的县级政府，不属于本款义务主体。 -/
theorem heavy_plan_out_of_scope (c : HeavyWeatherPlanCase)
    (hl : c.levelGovernment = .negated)
    (hc : c.countyMayHaveHeavyPollution = .negated)
    (hp : c.planFormulated = .negated) :
    heavyPlan.expected c = .negated := by
  change heavyPlanBreach c = .negated
  unfold heavyPlanBreach heavyPlanSubject heavyPlanCompliance
  rw [hl, hc, hp]
  rfl

/-- 县级政府是否可能发生重污染天气未核定，且备案未完成时，不得推定违反成立。 -/
theorem heavy_plan_county_unknown (c : HeavyWeatherPlanCase)
    (hl : c.levelGovernment = .negated)
    (hc : c.countyMayHaveHeavyPollution = .undetermined)
    (hp : c.planFormulated = .established)
    (hf : c.filedWithHigherAuthority = .negated)
    (hpub : c.published = .established) :
    heavyPlan.expected c = .undetermined := by
  change heavyPlanBreach c = .undetermined
  unfold heavyPlanBreach heavyPlanSubject heavyPlanCompliance
  rw [hl, hc, hp, hf, hpub]
  decide

/-! ## 第 263 条：重污染天气预报预警信息发布的禁止 -/

@[legal_source] def art263p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 263, "1"⟩
  quotation := "设区的市级以上地方人民政府生态环境主管部门会同气象主管机构建立健全会商机制，进行大气环境质量预报。可能发生重污染天气的，应当及时向本级人民政府报告。设区的市级以上地方人民政府依据重污染天气预报信息，进行综合研判，确定预警等级并及时发出预警。预警等级根据情况变化及时调整。任何单位和个人不得擅自发布重污染天气预报预警信息。"

@[legal_model] structure WarningPublication where
  publishedForecastOrWarning : FactStatus
  authorized : FactStatus

@[legal_model] def unauthorizedWarningPublication (p : WarningPublication) : FactStatus :=
  p.publishedForecastOrWarning.and p.authorized.not

@[legal_model] def warningPublication : LegalModel (WarningPublication → FactStatus) :=
  ⟨{ source := art263p1
     methods := [.literal]
     conclusion := "任何单位和个人发布重污染天气预报预警信息，未经授权即落入本款禁止；已获授权或未发布则不触发。"
     scopeNote := "本款禁止“擅自”发布，即发布重污染天气预报预警信息而未获授权；发布事实与是否获得授权由外部核定，授权主体、授权形式与预警发布权限由相关规范另定，不自行推定。"
     externalFacts := ["是否发布重污染天气预报预警信息以及是否获得授权。"] },
   unauthorizedWarningPublication⟩

theorem unauthorized_warning_iff (p : WarningPublication) :
    warningPublication.expected p = .established ↔
      p.publishedForecastOrWarning = .established ∧ p.authorized = .negated := by
  change unauthorizedWarningPublication p = .established ↔ _
  unfold unauthorizedWarningPublication
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff]

/-- 已获授权发布时，不构成本款擅自发布禁止。 -/
theorem authorized_warning_compliant (p : WarningPublication)
    (h : p.authorized = .established) :
    warningPublication.expected p = .negated := by
  change unauthorizedWarningPublication p = .negated
  unfold unauthorizedWarningPublication
  rw [h]
  cases p.publishedForecastOrWarning <;> decide

/-- 是否获得授权未核定时，不得推定擅自发布成立。 -/
theorem warning_authorization_unknown (p : WarningPublication)
    (hpub : p.publishedForecastOrWarning = .established)
    (hauth : p.authorized = .undetermined) :
    warningPublication.expected p = .undetermined := by
  change unauthorizedWarningPublication p = .undetermined
  unfold unauthorizedWarningPublication
  rw [hpub, hauth]
  decide

/-! ## 第 264 条：重污染天气预警后启动应对预案的义务 -/

@[legal_source] def art264p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 264, "1"⟩
  quotation := "县级以上地方人民政府应当依据重污染天气的预警等级，及时启动应对预案，根据应对的需要可以采取责令有关企业停产或者限产、限制部分机动车行驶和非道路移动机械使用、禁止燃放烟花爆竹、停止工地土石方作业和建筑物拆除施工、停止露天烧烤、停止幼儿园和学校组织的户外活动、组织开展人工影响天气作业等应对措施。"

@[legal_model] structure WarningResponse where
  warningLevelIssued : FactStatus
  planActivatedTimely : FactStatus

@[legal_model] def activationBreach (r : WarningResponse) : FactStatus :=
  r.warningLevelIssued.and r.planActivatedTimely.not

@[legal_model] def warningResponse : LegalModel (WarningResponse → FactStatus) :=
  ⟨{ source := art264p1
     methods := [.literal]
     conclusion := "县级以上地方人民政府在重污染天气预警等级发布后，应当及时启动应对预案；预警已发布而未及时启动构成违反状态。"
     scopeNote := "本款列举的责令停产限产、限制行驶等措施使用“可以”，属于应对裁量选项，本模型不将其编码为必须采取的个别义务；是否达到预警等级及是否及时启动由外部核定。"
     assumptions := ["预警等级已经有权机关发布并作为启动前提；不推定预警级别内容或具体应对措施选择。"]
     externalFacts := ["重污染天气预警等级是否发布、是否及时启动应对预案。"] },
   activationBreach⟩

theorem warning_response_activation_iff (r : WarningResponse) :
    warningResponse.expected r = .established ↔
      r.warningLevelIssued = .established ∧ r.planActivatedTimely = .negated := by
  change activationBreach r = .established ↔ _
  unfold activationBreach
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff]

/-- 预警等级是否发布未核定时，不得推定未启动预案的违反成立。 -/
theorem warning_response_unknown_warning (r : WarningResponse)
    (hw : r.warningLevelIssued = .undetermined)
    (ha : r.planActivatedTimely = .negated) :
    warningResponse.expected r = .undetermined := by
  change activationBreach r = .undetermined
  unfold activationBreach
  rw [hw, ha]
  decide

/-- 已及时启动应对预案时，不构成本款启动义务的违反。 -/
theorem warning_response_activated_compliant (r : WarningResponse)
    (ha : r.planActivatedTimely = .established) :
    warningResponse.expected r = .negated := by
  change activationBreach r = .negated
  unfold activationBreach
  rw [ha]
  cases r.warningLevelIssued <;> decide

end CnLaw.Semantics.Ecology.EcologicalCode.AirPollution
