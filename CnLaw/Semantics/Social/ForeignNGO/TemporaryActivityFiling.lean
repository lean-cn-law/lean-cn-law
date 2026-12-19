import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国境外非政府组织境内活动管理法》第17条：紧急临时活动备案期限

2017年11月4日修正，2017年11月5日起施行（现行有效，`cn_06_025`）。
官方公开来源：国家法律法规数据库 https://flk.npc.gov.cn/ （核对日期 2026-12-15）。
本模块核验第17条全部四款，并引用第9条、第30条、第32条衔接条款，核查统一缺陷账本
线索 `720893a206ab`：第17条第2款仅免除提前十五日备案的时间限制，未设紧急情形下的
补备案截止期限；第30条活动结束后三十日报告不能替代备案。此处只作防误报核验；
候选解释全部 `unverified`，不进入现行规则集，不作为缺陷入库，待法学复核。

## 共用口径与建模边界
- 活动起止时间以「距开展临时活动的天数」`Int` 表示：正数表示开展前，0 表示开展当日，
  负数表示开展后；十五日前门槛为 `15 ≤ daysBeforeStart`；
- 第17条第2款紧急情形仅解除时间限制，不解除第9条和第17条第1款的备案义务；
- 「临时活动期限不超过一年」以整月数 `≤ 12` 表示，延长须重新备案；
- 候选中「尽快备案」的合理期限无明确数值，仅以活动结束后补备案是否仍满足时间要求作对照，
  不自行设定具体天数阈值；全部候选均为 `unverified`。
-/

namespace CnLaw.Semantics.Social.ForeignNGO.TemporaryActivityFiling

open CnLaw CnLaw.Organization

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem all2_eq_established_iff (a b : FactStatus) :
    FactStatus.all [a, b] = .established ↔
      a = .established ∧ b = .established := by
  simp [FactStatus.all, FactStatus.and_eq_established_iff]

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem all4_eq_established_iff (a b c d : FactStatus) :
    FactStatus.all [a, b, c, d] = .established ↔
      a = .established ∧ b = .established ∧ c = .established ∧ d = .established := by
  simp [FactStatus.all, FactStatus.and_eq_established_iff]

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem ofBool_decide_iff (p : Prop) [Decidable p] :
    FactStatus.ofBool (decide p) = .established ↔ p := by
  by_cases h : p <;> simp [FactStatus.ofBool, h]

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem bool_and_true_iff (a b : Bool) :
    (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem and_negated_right (a : FactStatus) : a.and .negated = .negated := by
  cases a <;> rfl

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem and_negated_left (a : FactStatus) : FactStatus.negated.and a = .negated := by
  cases a <;> rfl

/-! ## 第9条、第17条第1至2款：备案义务与时间限制 -/

@[legal_source] def art9p1Source : LawSource.SourceText where
  provision := ⟨.registered "cn_06_025", "2017-11-05", 9, "1"⟩
  quotation := "境外非政府组织在中国境内开展活动，应当依法登记设立代表机构；未登记设立代表机构需要在中国境内开展临时活动的，应当依法备案。"

@[legal_source] def art9p2Source : LawSource.SourceText where
  provision := ⟨.registered "cn_06_025", "2017-11-05", 9, "2"⟩
  quotation := "境外非政府组织未登记设立代表机构、开展临时活动未经备案的，不得在中国境内开展或者变相开展活动，不得委托、资助或者变相委托、资助中国境内任何单位和个人在中国境内开展活动。"

@[legal_source] def art17p1Source : LawSource.SourceText where
  provision := ⟨.registered "cn_06_025", "2017-11-05", 17, "1"⟩
  quotation := "境外非政府组织开展临时活动，中方合作单位应当按照国家规定办理审批手续，并在开展临时活动十五日前向其所在地的登记管理机关备案。备案应当提交下列文件、材料：（一）境外非政府组织合法成立的证明文件、材料；（二）境外非政府组织与中方合作单位的书面协议；（三）临时活动的名称、宗旨、地域和期限等相关材料；（四）项目经费、资金来源证明材料及中方合作单位的银行账户；（五）中方合作单位获得批准的文件；（六）法律、行政法规规定的其他文件、材料。"

@[legal_source] def art17p2Source : LawSource.SourceText where
  provision := ⟨.registered "cn_06_025", "2017-11-05", 17, "2"⟩
  quotation := "在赈灾、救援等紧急情况下，需要开展临时活动的，备案时间不受前款规定的限制。"

@[legal_source] def art17p3Source : LawSource.SourceText where
  provision := ⟨.registered "cn_06_025", "2017-11-05", 17, "3"⟩
  quotation := "临时活动期限不超过一年，确实需要延长期限的，应当重新备案。"

@[legal_source] def art17p4Source : LawSource.SourceText where
  provision := ⟨.registered "cn_06_025", "2017-11-05", 17, "4"⟩
  quotation := "登记管理机关认为备案的临时活动不符合本法第五条规定的，应当及时通知中方合作单位停止临时活动。"

@[legal_model] structure TemporaryActivityFacts where
  hasRepresentativeOffice : FactStatus
  conductsTemporaryActivity : FactStatus

/-- 第9条第1款：未登记设立代表机构而开展临时活动的，应当依法备案。 -/
@[legal_model] def temporaryFilingObligation (f : TemporaryActivityFacts) : FactStatus :=
  FactStatus.all [f.hasRepresentativeOffice.not, f.conductsTemporaryActivity]

@[legal_model] def obligationModel : LegalModel (TemporaryActivityFacts → FactStatus) :=
  ⟨{ source := art9p1Source
     methods := [.literal]
     conclusion := "未登记设立代表机构需要开展临时活动的境外非政府组织应当依法备案；境外组织亦可依法登记设立代表机构。"
     scopeNote := "仅核对备案义务触发条件，不判断是否已实际备案或代表机构登记。"
     externalFacts := ["是否已登记设立代表机构及是否开展临时活动。"] },
   temporaryFilingObligation⟩

/-- 第9条第2款禁止触发状态：未登记代表机构且开展临时活动未经备案。 -/
@[legal_model] def unfiledProhibitionApplies (noOffice filed : FactStatus) : FactStatus :=
  FactStatus.all [noOffice, filed.not]

@[legal_model] def prohibitionModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art9p2Source
     methods := [.literal]
     conclusion := "境外非政府组织未登记设立代表机构、开展临时活动未经备案的，不得在中国境内开展或者变相开展活动，不得委托、资助或者变相委托、资助中国境内任何单位和个人在中国境内开展活动。"
     scopeNote := "仅核对境外非政府组织自身的禁止状态触发条件，不判断境内主体接受行为的责任或具体处罚。"
     externalFacts := ["境外非政府组织是否未登记设立代表机构、临时活动是否未经备案。"] },
   unfiledProhibitionApplies⟩

/-- 第17条第1款、第2款备案时间合规：普通情形须在开展前十五日（含）完成时间要求，
紧急情形排除该时间限制，但不免除备案义务本身。 -/
@[legal_model] def filingTimeCompliant (emergency : FactStatus) (daysBeforeStart : Int) :
    FactStatus :=
  if 15 ≤ daysBeforeStart then .established
  else match emergency with
    | .established => .established
    | .negated => .negated
    | .undetermined => .undetermined

@[legal_model] def timingModel : LegalModel (FactStatus → Int → FactStatus) :=
  ⟨{ source := art17p1Source
     methods := [.literal]
     supporting := [⟨art17p2Source, .relatedProvision,
       "紧急情况下备案时间不受前款十五日限制；未设补备案截止期限。"⟩]
     conclusion := "普通临时活动须在开展前十五日向其所在地登记管理机关备案；紧急情形下备案时间不受该提前十五日限制。"
     scopeNote := "仅核对提前十五日时间限制；紧急情形是否应另设尽快备案期限属候选解释，不自行设定阈值。"
     assumptions := ["以距开展日天数表示：15 表示十五日前，0 表示开展当日，负数表示开展后。"]
     externalFacts := ["是否属于赈灾、救援等紧急情况以及备案相对开展日的时间。"] },
   filingTimeCompliant⟩

@[legal_model] structure TemporaryFilingFacts where
  approvalHandled : FactStatus
  emergency : FactStatus
  daysBeforeStart : Int
  filingFiled : FactStatus
  materialsComplete : FactStatus

/-- 第17条第1至2款综合备案合规状态：审批手续、时间要求、已备案与材料齐备四项。
时间要求对紧急情形不设限制，但备案本身仍须完成。 -/
@[legal_model] def temporaryFilingCompliant (f : TemporaryFilingFacts) : FactStatus :=
  FactStatus.all
    [f.approvalHandled, filingTimeCompliant f.emergency f.daysBeforeStart,
     f.filingFiled, f.materialsComplete]

@[legal_model] def filingModel : LegalModel (TemporaryFilingFacts → FactStatus) :=
  ⟨{ source := art17p1Source
     methods := [.literal, .systematic]
     supporting := [⟨art17p2Source, .relatedProvision, "紧急情况下备案时间不受提前十五日限制。"⟩]
     conclusion := "临时活动备案须具备中方合作单位审批手续、时间要求、已备案及材料齐备；紧急情形仅解除提前十五日限制，不免除备案义务。"
     scopeNote := "不将第17条第2款解释为无限期未备案合法；紧急补备案期限空白留待法学复核。"
     externalFacts := ["审批手续、紧急情况、时间、是否已备案及材料齐备等外部事实。"] },
   temporaryFilingCompliant⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem filingTimeCompliant_iff (e : FactStatus) (d : Int) :
    filingTimeCompliant e d = .established ↔ 15 ≤ d ∨ e = .established := by
  unfold filingTimeCompliant
  by_cases h : 15 ≤ d
  · simp [h]
  · cases e <;> simp [h]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem filingTimeCompliant_negated_iff (e : FactStatus) (d : Int) :
    filingTimeCompliant e d = .negated ↔ ¬ 15 ≤ d ∧ e = .negated := by
  unfold filingTimeCompliant
  by_cases h : 15 ≤ d
  · simp [h]
  · cases e <;> simp [h]

/-- 紧急情形下第17条第1款、第2款不设备案时间终点：任意相对日（含开展后）时间要求成立。
防误报；不作为缺陷入库；待法学复核。 -/
theorem emergency_no_time_limit (d : Int) :
    filingTimeCompliant .established d = .established := by
  rw [filingTimeCompliant_iff]
  exact Or.inr rfl

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem temporaryFilingCompliant_iff (f : TemporaryFilingFacts) :
    temporaryFilingCompliant f = .established ↔
      f.approvalHandled = .established ∧
      filingTimeCompliant f.emergency f.daysBeforeStart = .established ∧
      f.filingFiled = .established ∧ f.materialsComplete = .established := by
  unfold temporaryFilingCompliant
  exact all4_eq_established_iff _ _ _ _

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem temporaryFilingObligation_iff (f : TemporaryActivityFacts) :
    temporaryFilingObligation f = .established ↔
      f.hasRepresentativeOffice = .negated ∧
      f.conductsTemporaryActivity = .established := by
  unfold temporaryFilingObligation
  rw [all2_eq_established_iff]
  simp [not_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem unfiledProhibitionApplies_iff (noOffice filed : FactStatus) :
    unfiledProhibitionApplies noOffice filed = .established ↔
      noOffice = .established ∧ filed = .negated := by
  unfold unfiledProhibitionApplies
  rw [all2_eq_established_iff]
  simp [not_eq_established_iff]

/-- 紧急情形下即使时间要求不构成障碍，未备案仍触发第9条第2款禁止状态，
第17条的备案义务并未解除；紧急活动未备案时综合备案合规状态为否定。
防误报；不作为缺陷入库；待法学复核。 -/
theorem emergency_unfiled_tension (d : Int) :
    let f : TemporaryFilingFacts :=
      { approvalHandled := .established, emergency := .established,
        daysBeforeStart := d, filingFiled := .negated,
        materialsComplete := .established }
    filingTimeCompliant f.emergency f.daysBeforeStart = .established ∧
    unfiledProhibitionApplies .established f.filingFiled = .established ∧
    temporaryFilingCompliant f = .negated := by
  refine ⟨emergency_no_time_limit d, ?_, ?_⟩
  · unfold unfiledProhibitionApplies
    simp [FactStatus.all, FactStatus.and, FactStatus.not]
  · unfold temporaryFilingCompliant
    simp [FactStatus.all, FactStatus.and, emergency_no_time_limit d]

/-! ## 第17条第3、4款：期限一年、延长重新备案与非合规停止 -/

/-- 第17条第3款：临时活动期限不超过一年（整月数 ≤ 12）。 -/
@[legal_model] def activityDurationValid (months : Nat) : Bool :=
  decide (months ≤ 12)

/-- 第17条第3款：确实需要延长期限的，应当重新备案；未延长或已重新备案为合规。 -/
@[legal_model] def extensionRefilingCompliant (extended refiled : FactStatus) : FactStatus :=
  extended.not.or refiled

@[legal_model] def durationModel :
    LegalModel ((Nat → Bool) × (FactStatus → FactStatus → FactStatus)) :=
  ⟨{ source := art17p3Source
     methods := [.literal]
     conclusion := "临时活动期限不超过一年；确实需要延长的应当重新备案。"
     scopeNote := "仅核对整月期限上限与延长重新备案要求，不判断原备案是否自动失效。"
     assumptions := ["一年按十二个月比较；延长是否确有必要由外部事实核定。"]
     externalFacts := ["活动期限月数、是否需要延长及是否已重新备案。"] },
   (activityDurationValid, extensionRefilingCompliant)⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem activityDurationValid_iff (months : Nat) :
    activityDurationValid months = true ↔ months ≤ 12 := by
  unfold activityDurationValid
  exact decide_eq_true_iff

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem extensionRefilingCompliant_iff (e r : FactStatus) :
    extensionRefilingCompliant e r = .established ↔
      e = .negated ∨ r = .established := by
  unfold extensionRefilingCompliant
  rw [or_eq_established_iff]
  simp [not_eq_established_iff]

/-- 第17条第4款义务触发事实：在备案临时活动域内，登记管理机关认定不符合第5条即触发
及时通知中方合作单位停止活动的义务；通知发出与及时性另行检验履行。 -/
@[legal_model] structure StopMechanismFacts where
  filedTemporaryActivity : FactStatus
  findingViolatesArt5 : FactStatus
  notificationSent : FactStatus
  notificationTimely : FactStatus

@[legal_model] def stopMechanismTriggered (f : StopMechanismFacts) : FactStatus :=
  FactStatus.all [f.filedTemporaryActivity, f.findingViolatesArt5]

@[legal_model] def stopMechanismCompliant (f : StopMechanismFacts) : FactStatus :=
  FactStatus.all
    [f.filedTemporaryActivity, f.findingViolatesArt5,
     f.notificationSent, f.notificationTimely]

@[legal_model] def stopModel :
    LegalModel (StopMechanismFacts → FactStatus × FactStatus) :=
  ⟨{ source := art17p4Source
     methods := [.literal]
     conclusion := "登记管理机关认为备案的临时活动不符合第5条规定时，应及时通知中方合作单位停止活动；机关认定触发义务，通知发出与及时性检验履行。"
     scopeNote := "仅在备案临时活动域内核对义务触发；不判断第5条具体违规类型，通知是否及时由外部事实核定，不自行设定具体时限。"
     supporting := [⟨art17p1Source, .relatedProvision, "备案临时活动的范围依第17条第1款。"⟩]
     externalFacts := ["是否属于备案临时活动、登记管理机关是否认定不符合第5条、是否发出通知及通知是否及时。"] },
   fun f => (stopMechanismTriggered f, stopMechanismCompliant f)⟩

/-- 防误报；不作为缺陷入库；待法学复核。
备案临时活动被机关认定不符合第5条时，通知义务即触发，不取决于通知是否已发出或待定。 -/
theorem stopMechanismTriggered_iff (f : StopMechanismFacts) :
    stopMechanismTriggered f = .established ↔
      f.filedTemporaryActivity = .established ∧
      f.findingViolatesArt5 = .established := by
  unfold stopMechanismTriggered
  exact all2_eq_established_iff _ _

/-- 防误报；不作为缺陷入库；待法学复核。
义务触发后，已发出通知且通知及时才构成履行合规。 -/
theorem stopMechanismCompliant_iff (f : StopMechanismFacts) :
    stopMechanismCompliant f = .established ↔
      f.filedTemporaryActivity = .established ∧
      f.findingViolatesArt5 = .established ∧
      f.notificationSent = .established ∧
      f.notificationTimely = .established := by
  unfold stopMechanismCompliant
  exact all4_eq_established_iff _ _ _ _

/-- 合成对照：第17条期限12个月可过、13个月越界；延长未重新备案时否定；
紧急活动时间要求成立而缺备案时综合状态否定。
防误报；不作为缺陷入库；待法学复核。 -/
theorem filingExamples :
    activityDurationValid 0 = true ∧
    activityDurationValid 12 = true ∧
    activityDurationValid 13 = false ∧
    extensionRefilingCompliant .established .negated = .negated ∧
    extensionRefilingCompliant .established .established = .established ∧
    extensionRefilingCompliant .negated .negated = .established ∧
    filingTimeCompliant .negated 15 = .established ∧
    filingTimeCompliant .negated 14 = .negated ∧
    filingTimeCompliant .established 0 = .established ∧
    filingTimeCompliant .established (-100) = .established ∧
    filingTimeCompliant .undetermined (-100) = .undetermined ∧
    temporaryFilingObligation ⟨.negated, .established⟩ = .established ∧
    temporaryFilingObligation ⟨.established, .established⟩ = .negated ∧
    stopMechanismTriggered ⟨.established, .established, .negated, .negated⟩ =
      .established ∧
    stopMechanismTriggered ⟨.established, .established, .undetermined, .negated⟩ =
      .established ∧
    stopMechanismTriggered ⟨.established, .negated, .established, .established⟩ =
      .negated ∧
    stopMechanismCompliant ⟨.established, .established, .negated, .established⟩ =
      .negated ∧
    stopMechanismCompliant ⟨.established, .established, .undetermined, .established⟩ =
      .undetermined ∧
    stopMechanismCompliant ⟨.established, .established, .established, .negated⟩ =
      .negated ∧
    stopMechanismCompliant ⟨.established, .established, .established, .established⟩ =
      .established := by
  decide

/-! ## 第30条、第32条：活动后报告与境内主体接受禁止 -/

@[legal_source] def art30p1Source : LawSource.SourceText where
  provision := ⟨.registered "cn_06_025", "2017-11-05", 30, "1"⟩
  quotation := "开展临时活动的境外非政府组织，应当以经备案的名称开展活动。"

@[legal_source] def art30p2Source : LawSource.SourceText where
  provision := ⟨.registered "cn_06_025", "2017-11-05", 30, "2"⟩
  quotation := "境外非政府组织、中方合作单位应当于临时活动结束后三十日内将活动情况、资金使用情况等书面报送登记管理机关。"

@[legal_source] def art32Source : LawSource.SourceText where
  provision := ⟨.registered "cn_06_025", "2017-11-05", 32, "1"⟩
  quotation := "中国境内任何单位和个人不得接受未登记代表机构、开展临时活动未经备案的境外非政府组织的委托、资助，代理或者变相代理境外非政府组织在中国境内开展活动。"

/-- 第30条第1款：以备案名称开展活动。 -/
@[legal_model] def approvedNameUsed (nameFiled usingFiledName : FactStatus) : FactStatus :=
  FactStatus.all [nameFiled, usingFiledName]

@[legal_model] def approvedNameModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art30p1Source
     methods := [.literal]
     conclusion := "开展临时活动的境外非政府组织应以经备案的名称开展活动。"
     scopeNote := "仅核对备案名称与使用名称两项事实。"
     externalFacts := ["活动名称是否已备案及实际使用是否一致。"] },
   approvedNameUsed⟩

/-- 第30条第2款：活动结束后三十日内书面报送活动情况、资金使用情况等。 -/
@[legal_model] def postActivityReportCompliant (reportFiled : FactStatus) (daysAfterEnd : Nat) :
    FactStatus :=
  FactStatus.all [reportFiled, FactStatus.ofBool (decide (daysAfterEnd ≤ 30))]

@[legal_model] def reportModel : LegalModel (FactStatus → Nat → FactStatus) :=
  ⟨{ source := art30p2Source
     methods := [.literal]
     conclusion := "境外非政府组织、中方合作单位应于临时活动结束后三十日内书面报送活动情况和资金使用情况等。"
     scopeNote := "仅核验活动结束后三十日报告义务，不将其等同于事前或紧急备案。"
     externalFacts := ["是否已书面报送及活动结束后经过的天数。"] },
   postActivityReportCompliant⟩

/-- 第32条：境内主体不得接受未登记代表机构、临时活动未经备案的境外非政府组织的委托、资助或代理。 -/
@[legal_model] def chineseEntityAcceptanceProhibited (lawfullyRegisteredOrFiled accepts : FactStatus) :
    FactStatus :=
  FactStatus.all [lawfullyRegisteredOrFiled.not, accepts]

@[legal_model] def art32Model : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art32Source
     methods := [.literal]
     conclusion := "境内任何单位和个人不得接受未登记代表机构、临时活动未经备案的境外非政府组织的委托、资助，代理或变相代理其活动。"
     scopeNote := "仅核对接受行为禁止触发状态；具体处罚依第46条另核。"
     externalFacts := ["境外非政府组织是否已登记或备案，以及境内主体是否接受委托、资助或代理。"] },
   chineseEntityAcceptanceProhibited⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem approvedNameUsed_iff (f u : FactStatus) :
    approvedNameUsed f u = .established ↔ f = .established ∧ u = .established := by
  unfold approvedNameUsed
  exact all2_eq_established_iff _ _

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem postActivityReportCompliant_iff (r : FactStatus) (d : Nat) :
    postActivityReportCompliant r d = .established ↔
      r = .established ∧ d ≤ 30 := by
  unfold postActivityReportCompliant
  rw [all2_eq_established_iff]
  simp [ofBool_decide_iff]

/-- 第30条活动结束后报告不替代第17条备案：紧急情形未备案时，即使活动后三十日内报告合规，
第17条综合备案状态仍为否定。
防误报；不作为缺陷入库；待法学复核。 -/
theorem report_does_not_replace_filing (d : Int) :
    let f : TemporaryFilingFacts :=
      { approvalHandled := .established, emergency := .established,
        daysBeforeStart := d, filingFiled := .negated,
        materialsComplete := .established }
    postActivityReportCompliant .established 30 = .established ∧
    temporaryFilingCompliant f = .negated := by
  exact ⟨by decide, (by
    unfold temporaryFilingCompliant
    simp [FactStatus.all, FactStatus.and, emergency_no_time_limit d])⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem chineseEntityAcceptanceProhibited_iff (l a : FactStatus) :
    chineseEntityAcceptanceProhibited l a = .established ↔
      l = .negated ∧ a = .established := by
  unfold chineseEntityAcceptanceProhibited
  rw [all2_eq_established_iff]
  simp [not_eq_established_iff]

/-- 合成对照：报告30日端点计入、31日否定；未登记或备案时境内主体接受行为禁止成立。
防误报；不作为缺陷入库；待法学复核。 -/
theorem relatedProvisionExamples :
    postActivityReportCompliant .established 0 = .established ∧
    postActivityReportCompliant .established 30 = .established ∧
    postActivityReportCompliant .established 31 = .negated ∧
    postActivityReportCompliant .negated 30 = .negated ∧
    postActivityReportCompliant .established 30 = .established ∧
    chineseEntityAcceptanceProhibited .negated .established = .established ∧
    chineseEntityAcceptanceProhibited .established .established = .negated ∧
    approvedNameUsed .established .established = .established ∧
    approvedNameUsed .established .negated = .negated := by
  decide

/-! ## 候选解释：紧急补备案是否存在时间终点 -/

@[legal_model] structure EmergencyFilingCase where
  emergency : Bool
  filingFiled : Bool
  /-- 备案仅在临时活动结束后才提交。 -/
  filedOnlyAfterEnd : Bool

/-- 严格文义：第17条第2款仅解除提前十五日时间限制，文本未设补备案截止日；
只要已备案，即使在活动结束后提交也不违反该时间限制。 -/
@[legal_model] def literalEmergencyTimingAccepted (c : EmergencyFilingCase) : Bool :=
  c.emergency && c.filingFiled

/-- 尽快备案候选：紧急情形仍应在合理时间内备案，活动结束后才补备案不满足时间要求。
合理期限具体长短留待法学复核，不自行设定数字阈值。 -/
@[legal_model] def promptEmergencyTimingAccepted (c : EmergencyFilingCase) : Bool :=
  c.emergency && c.filingFiled && !c.filedOnlyAfterEnd

@[legal_model] def emergencyCandidateModel :
    LegalModel ((EmergencyFilingCase → Bool) × (EmergencyFilingCase → Bool)) :=
  ⟨{ source := art17p2Source
     methods := [.literal, .systematic, .purposive]
     supporting := [⟨art17p1Source, .relatedProvision, "提前十五日备案的一般时间要求。"⟩,
       ⟨art9p1Source, .relatedProvision, "未设代表机构开展临时活动应当依法备案。"⟩]
     conclusion := "第17条第2款仅规定紧急情况下备案时间不受提前十五日限制，未明确补备案截止日；是否要求尽快备案属候选解释争点。"
     scopeNote := "候选解释全部 unverified，不进入现行规则集；不将期限空白直接定性为立法瑕疵或解释空白。"
     externalFacts := ["是否属于紧急情况、是否已备案及是否仅在活动结束后才备案。"] },
   (literalEmergencyTimingAccepted, promptEmergencyTimingAccepted)⟩

@[legal_auxiliary "第17条第2款紧急补备案期限的候选解释记录，非现行法律判断"]
def literalEmergencyCandidate : Interpretation.Candidate EmergencyFilingCase where
  id := "foreign-ngo-art17p2-literal-no-deadline"
  provisionId := "cn_06_025#art17p2"
  methods := [.literal]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "第17条第2款仅免提前十五日而未设补备案期限的文义假设"
             effectiveDate := some 20171105
             scopeNote := "仅检验紧急补备案是否无文本截止日，待法学复核" }
  status := .unverified
  applies := fun _ => True
  holds := fun c => literalEmergencyTimingAccepted c = true

@[legal_auxiliary "第17条第2款紧急补备案期限的候选解释记录，非现行法律判断"]
def promptEmergencyCandidate : Interpretation.Candidate EmergencyFilingCase where
  id := "foreign-ngo-art17p2-prompt-filing"
  provisionId := "cn_06_025#art17p2"
  methods := [.systematic, .purposive]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "紧急情形仍应尽快备案的候选假设"
             effectiveDate := some 20171105
             scopeNote := "仅检验活动结束后才补备案是否不满足时间要求，待法学复核" }
  status := .unverified
  applies := fun _ => True
  holds := fun c => promptEmergencyTimingAccepted c = true

/-- 两项候选均不进入现行规则集；仅在紧急、已备案且仅活动结束后才备案时，
严格文义认为时间要求满足而尽快备案候选认为不满足。
防误报；不作为缺陷入库；待法学复核。 -/
theorem emergency_candidates_disagree_iff :
    literalEmergencyCandidate.isCurrent = false ∧
    promptEmergencyCandidate.isCurrent = false ∧
    (Interpretation.DisagreeOn (fun _ => True)
      literalEmergencyCandidate.holds promptEmergencyCandidate.holds ↔
      ∃ c : EmergencyFilingCase,
        c.emergency = true ∧ c.filingFiled = true ∧
        c.filedOnlyAfterEnd = true ∧
        literalEmergencyTimingAccepted c = true ∧
        promptEmergencyTimingAccepted c = false) := by
  refine ⟨rfl, rfl, ?_⟩
  constructor
  · rintro ⟨c, _hd, hdiff⟩
    rcases hdiff with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1l : literalEmergencyTimingAccepted c = true := by
        simpa [literalEmergencyCandidate] using h1
      have h2p : ¬ promptEmergencyTimingAccepted c = true := by
        simpa [promptEmergencyCandidate] using h2
      rcases (bool_and_true_iff _ _).mp h1l with ⟨he, hf⟩
      have hend : c.filedOnlyAfterEnd = true := by
        cases hcase : c.filedOnlyAfterEnd with
        | true => rfl
        | false =>
          exfalso
          apply h2p
          unfold promptEmergencyTimingAccepted
          simp [he, hf, hcase]
      refine ⟨c, he, hf, hend, h1l, ?_⟩
      unfold promptEmergencyTimingAccepted
      simp [he, hf, hend]
    · have h1p : promptEmergencyTimingAccepted c = true := by
        simpa [promptEmergencyCandidate] using h1
      have h2l : ¬ literalEmergencyTimingAccepted c = true := by
        simpa [literalEmergencyCandidate] using h2
      unfold promptEmergencyTimingAccepted at h1p
      have hout := (bool_and_true_iff _ _).mp h1p
      have hin := (bool_and_true_iff _ _).mp hout.1
      have hlit : literalEmergencyTimingAccepted c = true := by
        unfold literalEmergencyTimingAccepted
        simp [hin.1, hin.2]
      exact absurd hlit h2l
  · rintro ⟨c, he, hf, hend, hlit, hprompt⟩
    refine ⟨c, trivial, Or.inl ⟨?_, ?_⟩⟩
    · simpa [literalEmergencyCandidate] using hlit
    · intro hp
      have htrue : promptEmergencyTimingAccepted c = true := by
        simpa [promptEmergencyCandidate] using hp
      rw [hprompt] at htrue
      exact Bool.noConfusion htrue

/-- 合成对照：紧急且仅在活动结束后备案时，严格文义候选接受而尽快备案候选拒绝；
若在活动结束前已备案，两候选一致接受；非紧急情形两候选均不接受。
防误报；不作为缺陷入库；待法学复核。 -/
theorem emergencyCandidateExamples :
    literalEmergencyTimingAccepted
      { emergency := true, filingFiled := true, filedOnlyAfterEnd := true } = true ∧
    promptEmergencyTimingAccepted
      { emergency := true, filingFiled := true, filedOnlyAfterEnd := true } = false ∧
    promptEmergencyTimingAccepted
      { emergency := true, filingFiled := true, filedOnlyAfterEnd := false } = true ∧
    literalEmergencyTimingAccepted
      { emergency := false, filingFiled := true, filedOnlyAfterEnd := false } = false ∧
    promptEmergencyTimingAccepted
      { emergency := false, filingFiled := true, filedOnlyAfterEnd := false } = false := by
  decide

end CnLaw.Semantics.Social.ForeignNGO.TemporaryActivityFiling
