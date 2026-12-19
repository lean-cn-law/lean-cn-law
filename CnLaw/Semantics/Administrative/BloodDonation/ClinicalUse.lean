import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国献血法》第8–10、12–16条：血站设立、采血规范与临床用血义务

1997年12月29日通过并公布，1998年10月1日施行，现行有效（`cn_04_032`）。
条文取自任务提供并固定的 lexifina/china-law@8cfb75cfc5 原文（第00N条），
并与国家卫健委公开文本的范围一致；本模块不重复 `Trading.lean` 已覆盖的第11、18条
以及既有定额罚款模型中的第20条。

建模范围：
- 第8条：血站性质、设立批准主体、非营利与献血者条件；
- 第9条：免费健康检查、不符合条件不得采集并说明；采血量一般二百毫升、上限四百毫升；
  两次采集间隔不少于六个月；禁止超量、频繁采集；
- 第10条：操作规程、采血资格、一次性器材销毁、质量标准和血液检测及不得提供；
- 第12条：临床用血包装、储存、运输卫生标准；
- 第13条：医疗机构核查与不得使用不符合标准血液；
- 第14条：临床用血费用范围与收费标准制定权限；无偿献血者及配偶、直系亲属费用减免；
- 第15条第2款：医疗机构应急临时采集血液的条件与法定安全义务；
- 第16条：临床用血计划、合理科学原则、禁止浪费滥用与成份输血推行。

法律术语相对性：本模块中的“献血者”“无偿献血者”“配偶”“直系亲属”“临床用血”
仅在《献血法》上述条文范围内使用，不与其他法律中的同名概念合并为全局定义。
事实三值分别为已证实、已否定、未核定；未核定事实不推定为成立或否定。
本模块是作者形式化初稿，不替代独立法学复核或独立 Norm 对照。
-/

namespace CnLaw.Semantics.BloodDonation

open CnLaw
open CnLaw.Organization
open CnLaw.TimePeriod

/-! ## 纯逻辑辅助 -/

@[legal_auxiliary "三值否定与成立关系的纯逻辑等价辅助，不含新的法律判断"]
private theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值析取与成立关系的纯逻辑等价辅助，不含新的法律判断"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值合取与否定关系的纯逻辑等价辅助，不含新的法律判断"]
private theorem and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "布尔映射与成立关系的纯逻辑等价辅助，不含新的法律判断"]
private theorem ofBool_established_iff (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> decide

/-! ## 第8条：血站性质、设立批准与条件 -/

@[legal_source] def art8 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_032", "1998-10-01", ArticleId.ordinary 8, "1"⟩
  quotation :=
    "血站是采集、提供临床用血的机构，是不以营利为目的的公益性组织。设立血站向公民采集血液，必须经国务院卫生行政部门或者省、自治区、直辖市人民政府卫生行政部门批准。血站应当为献血者提供各种安全、卫生、便利的条件。血站的设立条件和管理办法由国务院卫生行政部门制定。"

/-- 第8条事实记录：血站身份、向公民采集血液、两类有权批准、营利状态与条件提供。 -/
@[legal_model] structure BloodStationRecord where
  isBloodStation : FactStatus
  /-- 向公民采集血液（含设立血站采集血液的行为）。 -/
  collectsFromCitizens : FactStatus
  /-- 经国务院卫生行政部门批准。 -/
  nationalHealthApproval : FactStatus
  /-- 经省、自治区、直辖市人民政府卫生行政部门批准。 -/
  provincialHealthApproval : FactStatus
  /-- 以营利为目的组织或运营。 -/
  organizedForProfit : FactStatus
  /-- 为献血者提供了安全、卫生、便利的条件。 -/
  conditionsProvided : FactStatus

@[legal_model] structure BloodStationOutcome where
  qualifiedApproval : FactStatus
  unapprovedCollection : FactStatus
  forProfitOperation : FactStatus
  conditionsShortfall : FactStatus

/-- 两类有权主体择一批准即可；其他机关批准不在本条批准主体之列。 -/
@[legal_model] def bloodStationOutcome (r : BloodStationRecord) : BloodStationOutcome :=
  let approval := r.nationalHealthApproval.or r.provincialHealthApproval
  { qualifiedApproval := approval
    unapprovedCollection := r.collectsFromCitizens.and approval.not
    forProfitOperation := r.isBloodStation.and r.organizedForProfit
    conditionsShortfall := r.isBloodStation.and r.conditionsProvided.not }

@[legal_model] def art8Model : LegalModel (BloodStationRecord → BloodStationOutcome) :=
  ⟨{ source := art8
     methods := [.literal, .systematic]
     conclusion := "血站是不以营利为目的的公益性组织；设立血站向公民采集血液须经国务院或省级政府卫生行政部门批准，两者择一；血站应提供安全、卫生、便利条件。"
     scopeNote := "只核批准主体类别、非营利性与条件提供义务的触发和违反；不判断其他机关批准是否有效、具体设立条件和管理办法的内容或行政处罚后果。"
     assumptions := ["对同一血站、同一次设立或采血事实判断。", "国务院卫生行政部门与省级政府卫生行政部门以外主体的批准不计入本条合格批准。"]
     externalFacts := ["行为人是否属于血站、是否向公民采集血液、批准由哪一卫生行政部门作出、是否以营利为目的、是否提供安全卫生便利条件。"] },
   bloodStationOutcome⟩

/-- 未经合格批准采集 = 向公民采集且两类有权批准均未被证实；批准或采集未定时保留未定。 -/
theorem unapprovedCollection_iff (r : BloodStationRecord) :
    (art8Model.expected r).unapprovedCollection = .established ↔
      r.collectsFromCitizens = .established ∧
        r.nationalHealthApproval = .negated ∧
        r.provincialHealthApproval = .negated := by
  simp [art8Model, bloodStationOutcome, FactStatus.and_eq_established_iff,
    not_eq_established_iff, FactStatus.or_eq_negated_iff]

theorem forProfitOperation_iff (r : BloodStationRecord) :
    (art8Model.expected r).forProfitOperation = .established ↔
      r.isBloodStation = .established ∧ r.organizedForProfit = .established := by
  simp [art8Model, bloodStationOutcome, FactStatus.and_eq_established_iff]

theorem conditionsShortfall_iff (r : BloodStationRecord) :
    (art8Model.expected r).conditionsShortfall = .established ↔
      r.isBloodStation = .established ∧ r.conditionsProvided = .negated := by
  simp [art8Model, bloodStationOutcome, FactStatus.and_eq_established_iff,
    not_eq_established_iff]

/-- 仅一类省级或国家级批准即满足合格批准；两类均否定时才确定未经批准。 -/
theorem qualifiedApproval_iff (r : BloodStationRecord) :
    (art8Model.expected r).qualifiedApproval = .established ↔
      r.nationalHealthApproval = .established ∨ r.provincialHealthApproval = .established := by
  simp [art8Model, bloodStationOutcome, or_eq_established_iff]

example :
    let r : BloodStationRecord :=
      { isBloodStation := .established
        collectsFromCitizens := .established
        nationalHealthApproval := .negated
        provincialHealthApproval := .established
        organizedForProfit := .negated
        conditionsProvided := .established }
    (art8Model.expected r).unapprovedCollection = .negated ∧
    (art8Model.expected r).forProfitOperation = .negated ∧
    (art8Model.expected r).conditionsShortfall = .negated := by decide

/-! ## 第9条第1款：免费健康检查、不符合条件说明与不得采集 -/

@[legal_source] def art9p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_032", "1998-10-01", ArticleId.ordinary 9, "1"⟩
  quotation :=
    "血站对献血者必须免费进行必要的健康检查；身体状况不符合献血条件的，血站应当向其说明情况，不得采集血液。献血者的身体健康条件由国务院卫生行政部门规定。"

/-- 第9条第1款事实记录：健康检查提供与收费、献血条件、说明及是否采集。 -/
@[legal_model] structure DonorHealthRecord where
  isBloodStation : FactStatus
  healthCheckProvided : FactStatus
  chargedForHealthCheck : FactStatus
  /-- 身体状况符合献血条件；未核定时保留未定。 -/
  healthConditionQualified : FactStatus
  conditionExplained : FactStatus
  bloodCollected : FactStatus

@[legal_model] structure DonorHealthOutcome where
  freeCheckBreach : FactStatus
  unqualifiedCollectionViolation : FactStatus
  failureToExplain : FactStatus

@[legal_model] def donorHealthOutcome (r : DonorHealthRecord) : DonorHealthOutcome :=
  { freeCheckBreach := r.isBloodStation.and
      (r.healthCheckProvided.not.or r.chargedForHealthCheck)
    unqualifiedCollectionViolation := r.isBloodStation.and
      (r.bloodCollected.and r.healthConditionQualified.not)
    failureToExplain := r.isBloodStation.and
      (r.healthConditionQualified.not.and r.conditionExplained.not) }

@[legal_model] def art9p1Model : LegalModel (DonorHealthRecord → DonorHealthOutcome) :=
  ⟨{ source := art9p1
     methods := [.literal, .systematic]
     conclusion := "血站对献血者须免费进行必要健康检查；身体条件不符合献血条件时须说明情况且不得采集血液。"
     scopeNote := "只核免费健康检查义务、不符合条件时的说明义务和不得采集禁止；具体健康条件由国务院卫生行政部门规定，外部核定，不在此列举医学指标。"
     assumptions := ["对同一献血者、同一次采血检查判断。", "未提供检查或收取费用任一情形均使免费检查义务落空。"]
     externalFacts := ["血站身份、是否提供健康检查、是否收取健康检查费用、身体条件是否符合献血条件、是否已说明、是否采集血液。"] },
   donorHealthOutcome⟩

theorem freeCheckBreach_iff (r : DonorHealthRecord) :
    (art9p1Model.expected r).freeCheckBreach = .established ↔
      r.isBloodStation = .established ∧
        (r.healthCheckProvided = .negated ∨ r.chargedForHealthCheck = .established) := by
  simp [art9p1Model, donorHealthOutcome, FactStatus.and_eq_established_iff,
    not_eq_established_iff, or_eq_established_iff]

theorem unqualifiedCollectionViolation_iff (r : DonorHealthRecord) :
    (art9p1Model.expected r).unqualifiedCollectionViolation = .established ↔
      r.isBloodStation = .established ∧ r.bloodCollected = .established ∧
        r.healthConditionQualified = .negated := by
  simp [art9p1Model, donorHealthOutcome, FactStatus.and_eq_established_iff,
    not_eq_established_iff]

theorem failureToExplain_iff (r : DonorHealthRecord) :
    (art9p1Model.expected r).failureToExplain = .established ↔
      r.isBloodStation = .established ∧ r.healthConditionQualified = .negated ∧
        r.conditionExplained = .negated := by
  simp [art9p1Model, donorHealthOutcome, FactStatus.and_eq_established_iff,
    not_eq_established_iff]

/-- 合成对照：条件不符合但已说明且未采集，仍不构成两项违反。 -/
example :
    let r : DonorHealthRecord :=
      { isBloodStation := .established
        healthCheckProvided := .established
        chargedForHealthCheck := .negated
        healthConditionQualified := .negated
        conditionExplained := .established
        bloodCollected := .negated }
    (art9p1Model.expected r).freeCheckBreach = .negated ∧
    (art9p1Model.expected r).unqualifiedCollectionViolation = .negated ∧
    (art9p1Model.expected r).failureToExplain = .negated := by decide

/-- 合成反例：未说明且采集不符合条件者，同时触发说明义务与不得采集禁止。 -/
example :
    let r : DonorHealthRecord :=
      { isBloodStation := .established
        healthCheckProvided := .established
        chargedForHealthCheck := .negated
        healthConditionQualified := .negated
        conditionExplained := .negated
        bloodCollected := .established }
    (art9p1Model.expected r).unqualifiedCollectionViolation = .established ∧
    (art9p1Model.expected r).failureToExplain = .established := by decide

/-! ## 第9条第2、3款：采血量、间隔与超量频繁采集禁止 -/

@[legal_source] def art9p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_032", "1998-10-01", ArticleId.ordinary 9, "2"⟩
  quotation :=
    "血站对献血者每次采集血液量一般为二百毫升，最多不得超过四百毫升，两次采集间隔期不少于六个月。"

@[legal_source] def art9p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_032", "1998-10-01", ArticleId.ordinary 9, "3"⟩
  quotation := "严格禁止血站违反前款规定对献血者超量、频繁采集血液。"

@[legal_auxiliary "基于共享日历引擎按六个自然月计算最早再次采血日，不含独立法律判断"]
def earliestNextCollection? (previous : Ymd) : Option Ymd :=
  match computePeriodEnd previous (.months 6) .excludeStartDay .noRollover
      (fun _ => .workday) with
  | .determined d => some d
  | .unknown _ => none

/-- 两次采集间隔是否少于六个自然月；日期缺失或任一日无效时保留未定。 -/
@[legal_model] def intervalShortfall (previous next : Option Ymd) : FactStatus :=
  match previous, next with
  | some p, some n =>
      match earliestNextCollection? p with
      | none => .undetermined
      | some earliest =>
          if p.valid && n.valid then
            FactStatus.ofBool (n.lt earliest)
          else .undetermined
  | _, _ => .undetermined

/-- 存在前次采集时按日期判断间隔；首次采集不触发间隔限制，前次情况未定时保留未定。 -/
@[legal_model] def intervalStatus (hasPrevious : FactStatus)
    (previous next : Option Ymd) : FactStatus :=
  match hasPrevious with
  | .negated => .negated
  | .established => intervalShortfall previous next
  | .undetermined => .undetermined

/-- 是否超过每次四百毫升的硬上限；缺失量值保留未定。 -/
@[legal_model] def volumeExcess (volumeMl : Option Nat) : FactStatus :=
  match volumeMl with
  | none => .undetermined
  | some v => FactStatus.ofBool (decide (400 < v))

/-- 是否采用“一般二百毫升”的基准量，与硬上限另行区分。 -/
@[legal_model] def volumeGeneral (volumeMl : Option Nat) : FactStatus :=
  match volumeMl with
  | none => .undetermined
  | some v => FactStatus.ofBool (decide (v = 200))

@[legal_model] structure CollectionLimitRecord where
  isBloodStation : FactStatus
  /-- 本次采集量（毫升）；未核定用 none。 -/
  volumeMl : Option Nat
  /-- 本次是否属于再次采集；首次采集为 negated。 -/
  hasPreviousCollection : FactStatus
  previousCollection : Option Ymd
  nextCollection : Option Ymd

@[legal_model] structure CollectionLimitOutcome where
  generalVolumeUsed : FactStatus
  overVolume : FactStatus
  shortInterval : FactStatus
  prohibitedPattern : FactStatus

@[legal_model] def collectionLimitOutcome (r : CollectionLimitRecord) : CollectionLimitOutcome :=
  let short := intervalStatus r.hasPreviousCollection r.previousCollection r.nextCollection
  { generalVolumeUsed := volumeGeneral r.volumeMl
    overVolume := volumeExcess r.volumeMl
    shortInterval := short
    prohibitedPattern := r.isBloodStation.and ((volumeExcess r.volumeMl).or short) }

@[legal_model] def art9p2Model : LegalModel (CollectionLimitRecord → CollectionLimitOutcome) :=
  ⟨{ source := art9p2
     methods := [.literal, .systematic]
     supporting := [⟨art9p3, .relatedProvision, "第3款严格禁止违反前款超量、频繁采集；前款为量值与间隔规则。"⟩]
     conclusion := "每次采集量一般为二百毫升，硬上限为四百毫升；两次采集间隔不少于六个月；违反者落入第3款禁止。"
     scopeNote := "以共享公历月引擎计算六个月间隔，不折算为固定日数。区分“一般二百毫升”基准与四百毫升硬上限，不把偏离一般量自动等同于超量；首次采集不触发间隔限制。不判断具体医学豁免、血液成分折算或其他规范要求。"
     assumptions := ["采血量以毫升计，未核定用 none；日期使用共享 Ymd。", "前次采集明确不存在时首次采集不触发间隔限制；前次情况未核对时保留未定。", "六个月间隔按自然月对应日并在月末钳制计算，不适用节假日顺延。"],
     externalFacts := ["血站身份、每次实际采血量、是否有前次采集、前次与本次采血日期。"] },
   collectionLimitOutcome⟩

/-- “一般二百毫升”与四百毫升硬上限分别判断；四百毫升不超上限但并非一般量。 -/
theorem volume_boundaries :
    volumeGeneral (some 200) = .established ∧
    volumeGeneral (some 201) = .negated ∧
    volumeExcess (some 200) = .negated ∧
    volumeExcess (some 400) = .negated ∧
    volumeExcess (some 401) = .established := by decide

theorem overVolume_iff (v : Nat) :
    volumeExcess (some v) = .established ↔ 400 < v := by
  by_cases h : 400 < v <;> simp [volumeExcess, FactStatus.ofBool, h]

theorem volume_unknown :
    volumeExcess none = .undetermined ∧ volumeGeneral none = .undetermined := by decide

/-- 六个月间隔边界：满六个自然月的同日允许再次采集，早一日即构成过频。 -/
theorem interval_six_months_boundary :
    intervalShortfall (some ⟨2024, 1, 15⟩) (some ⟨2024, 7, 15⟩) = .negated ∧
    intervalShortfall (some ⟨2024, 1, 15⟩) (some ⟨2024, 7, 14⟩) = .established := by decide

/-- 首次采集不触发间隔限制。 -/
theorem first_collection_not_frequent (next : Option Ymd) :
    intervalStatus .negated none next = .negated := by rfl

/-- 第3款禁止 = 血站且（超量或间隔过短）；任一情形成立即落入禁止，均未核定时保留未定。 -/
theorem prohibitedPattern_iff (r : CollectionLimitRecord) :
    (art9p2Model.expected r).prohibitedPattern = .established ↔
      r.isBloodStation = .established ∧
        (volumeExcess r.volumeMl = .established ∨
          intervalStatus r.hasPreviousCollection r.previousCollection r.nextCollection =
            .established) := by
  simp [art9p2Model, collectionLimitOutcome, FactStatus.and_eq_established_iff,
    or_eq_established_iff]

/-- 合成对照：首次采集四百毫升不构成超量或过频；再次采集距仅五个月则落入禁止。 -/
example :
    let r : CollectionLimitRecord :=
      { isBloodStation := .established
        volumeMl := some 400
        hasPreviousCollection := .negated
        previousCollection := none
        nextCollection := some ⟨2024, 1, 15⟩ }
    (art9p2Model.expected r).overVolume = .negated ∧
    (art9p2Model.expected r).shortInterval = .negated ∧
    (art9p2Model.expected r).prohibitedPattern = .negated := by decide

/-! ## 第10条第1款：操作规程、采血资格与一次性器材销毁 -/

@[legal_source] def art10p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_032", "1998-10-01", ArticleId.ordinary 10, "1"⟩
  quotation :=
    "血站采集血液必须严格遵守有关操作规程和制度，采血必须由具有采血资格的医务人员进行，一次性采血器材用后必须销毁，确保献血者的身体健康。"

/-- 第10条第1款事实记录。 -/
@[legal_model] structure CollectionProcedureRecord where
  isBloodStation : FactStatus
  operatingRulesFollowed : FactStatus
  qualifiedMedicalStaff : FactStatus
  /-- 使用一次性采血器材。未核定时条件是否触发保留未定。 -/
  singleUseDeviceUsed : FactStatus
  deviceDestroyedAfterUse : FactStatus

@[legal_model] structure CollectionProcedureOutcome where
  operatingRulesBreach : FactStatus
  staffBreach : FactStatus
  deviceDisposalBreach : FactStatus

@[legal_model] def collectionProcedureOutcome (r : CollectionProcedureRecord) :
    CollectionProcedureOutcome :=
  { operatingRulesBreach := r.isBloodStation.and r.operatingRulesFollowed.not
    staffBreach := r.isBloodStation.and r.qualifiedMedicalStaff.not
    deviceDisposalBreach := r.isBloodStation.and
      (r.singleUseDeviceUsed.and r.deviceDestroyedAfterUse.not) }

@[legal_model] def art10p1Model : LegalModel
    (CollectionProcedureRecord → CollectionProcedureOutcome) :=
  ⟨{ source := art10p1
     methods := [.literal]
     conclusion := "血站采血须严格遵守操作规程和制度、由具有采血资格的医务人员进行、一次性采血器材用后销毁；确保献血者健康为目的表述。"
     scopeNote := "只核操作规程、采血资格与一次性器材销毁三项要件；“确保献血者身体健康”作为规范目的，不另设为脱离前述要件的事实条件。不判断具体操作规程内容、资格认定程序和器材种类。"
     assumptions := ["对同一血站、同一次采血判断。", "仅当使用一次性采血器材时，用后销毁义务才触发；是否一次性由外部事实核定。"]
     externalFacts := ["血站身份、是否遵守操作规程和制度、医务人员是否具有采血资格、是否使用一次性采血器材及用后是否销毁。"] },
   collectionProcedureOutcome⟩

theorem operatingRulesBreach_iff (r : CollectionProcedureRecord) :
    (art10p1Model.expected r).operatingRulesBreach = .established ↔
      r.isBloodStation = .established ∧ r.operatingRulesFollowed = .negated := by
  simp [art10p1Model, collectionProcedureOutcome, FactStatus.and_eq_established_iff,
    not_eq_established_iff]

theorem staffBreach_iff (r : CollectionProcedureRecord) :
    (art10p1Model.expected r).staffBreach = .established ↔
      r.isBloodStation = .established ∧ r.qualifiedMedicalStaff = .negated := by
  simp [art10p1Model, collectionProcedureOutcome, FactStatus.and_eq_established_iff,
    not_eq_established_iff]

theorem deviceDisposalBreach_iff (r : CollectionProcedureRecord) :
    (art10p1Model.expected r).deviceDisposalBreach = .established ↔
      r.isBloodStation = .established ∧ r.singleUseDeviceUsed = .established ∧
        r.deviceDestroyedAfterUse = .negated := by
  simp [art10p1Model, collectionProcedureOutcome, FactStatus.and_eq_established_iff,
    not_eq_established_iff]

/-- 未使用一次性器材时销毁义务不触发；使用且未销毁才确定违反。 -/
example :
    let r : CollectionProcedureRecord :=
      { isBloodStation := .established
        operatingRulesFollowed := .established
        qualifiedMedicalStaff := .established
        singleUseDeviceUsed := .negated
        deviceDestroyedAfterUse := .negated }
    (art10p1Model.expected r).deviceDisposalBreach = .negated := by decide

/-! ## 第10条第2款：血液质量标准 -/

@[legal_source] def art10p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_032", "1998-10-01", ArticleId.ordinary 10, "2"⟩
  quotation := "血站应当根据国务院卫生行政部门制定的标准，保证血液质量。"

@[legal_model] structure BloodQualityRecord where
  isBloodStation : FactStatus
  /-- 血液质量符合国务院卫生行政部门制定的标准。 -/
  qualityStandardMet : FactStatus

@[legal_model] def bloodQualityBreach (r : BloodQualityRecord) : FactStatus :=
  r.isBloodStation.and r.qualityStandardMet.not

@[legal_model] def art10p2Model : LegalModel (BloodQualityRecord → FactStatus) :=
  ⟨{ source := art10p2
     methods := [.literal, .systematic]
     conclusion := "血站应按国务院卫生行政部门制定的标准保证血液质量；不符合标准且主体为血站时构成违反。"
     scopeNote := "只核血站与质量标准的对应关系；具体标准数值或技术指标由国务院卫生行政部门制定，不在本条原文内展开。"
     assumptions := ["对同一血站、同一批血液判断。"]
     externalFacts := ["血站身份、血液质量是否符合国务院卫生行政部门制定的标准。"] },
   bloodQualityBreach⟩

theorem qualityBreach_iff (r : BloodQualityRecord) :
    (art10p2Model.expected r) = .established ↔
      r.isBloodStation = .established ∧ r.qualityStandardMet = .negated := by
  simp [art10p2Model, bloodQualityBreach, FactStatus.and_eq_established_iff,
    not_eq_established_iff]

/-! ## 第10条第3款：检测与不得向医疗机构提供 -/

@[legal_source] def art10p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_032", "1998-10-01", ArticleId.ordinary 10, "3"⟩
  quotation :=
    "血站对采集的血液必须进行检测；未经检测或者检测不合格的血液，不得向医疗机构提供。"

@[legal_model] structure BloodTestingRecord where
  isBloodStation : FactStatus
  bloodCollected : FactStatus
  bloodTested : FactStatus
  /-- 检测合格；仅在已检测语义下确定。 -/
  testQualified : FactStatus
  suppliedToInstitution : FactStatus

@[legal_model] structure BloodTestingOutcome where
  testingBreach : FactStatus
  supplyEligible : FactStatus
  supplyViolation : FactStatus

@[legal_model] def bloodTestingOutcome (r : BloodTestingRecord) : BloodTestingOutcome :=
  let eligible := r.bloodTested.and r.testQualified
  { testingBreach := r.isBloodStation.and (r.bloodCollected.and r.bloodTested.not)
    supplyEligible := eligible
    supplyViolation := r.isBloodStation.and
      (r.suppliedToInstitution.and eligible.not) }

@[legal_model] def art10p3Model : LegalModel (BloodTestingRecord → BloodTestingOutcome) :=
  ⟨{ source := art10p3
     methods := [.literal, .systematic]
     conclusion := "血站对采集血液须检测；血液仅当已检测且检测合格时才可向医疗机构提供，未检测或检测不合格均不得提供。"
     scopeNote := "只核检测义务与提供禁止；不判断检测项目、复检程序、合格判定技术标准或刑事责任。检测状态与合格状态未核定时保留未定。"
     assumptions := ["检测义务以血站已采集血液为前提。", "提供资格要求已检测且合格同时成立；未检测或检测不合格任一情形均不合格。"]
     externalFacts := ["血站身份、是否采集血液、是否检测、检测是否合格、是否向医疗机构提供。"] },
   bloodTestingOutcome⟩

theorem testingBreach_iff (r : BloodTestingRecord) :
    (art10p3Model.expected r).testingBreach = .established ↔
      r.isBloodStation = .established ∧ r.bloodCollected = .established ∧
        r.bloodTested = .negated := by
  simp [art10p3Model, bloodTestingOutcome, FactStatus.and_eq_established_iff,
    not_eq_established_iff]

theorem supplyEligible_iff (r : BloodTestingRecord) :
    (art10p3Model.expected r).supplyEligible = .established ↔
      r.bloodTested = .established ∧ r.testQualified = .established := by
  simp [art10p3Model, bloodTestingOutcome, FactStatus.and_eq_established_iff]

theorem supplyViolation_iff (r : BloodTestingRecord) :
    (art10p3Model.expected r).supplyViolation = .established ↔
      r.isBloodStation = .established ∧ r.suppliedToInstitution = .established ∧
        (r.bloodTested = .negated ∨ r.testQualified = .negated) := by
  simp [art10p3Model, bloodTestingOutcome, FactStatus.and_eq_established_iff,
    not_eq_established_iff, and_eq_negated_iff]

/-- 合成对照：未检测供血与检测不合格供血均违反；检测合格供血不违反。 -/
example :
    let r : BloodTestingRecord :=
      { isBloodStation := .established
        bloodCollected := .established
        bloodTested := .established
        testQualified := .negated
        suppliedToInstitution := .established }
    (art10p3Model.expected r).supplyEligible = .negated ∧
    (art10p3Model.expected r).supplyViolation = .established := by decide

/-! ## 第12条：临床用血包装、储存、运输卫生标准 -/

@[legal_source] def art12 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_032", "1998-10-01", ArticleId.ordinary 12, "1"⟩
  quotation := "临床用血的包装、储存、运输，必须符合国家规定的卫生标准和要求。"

@[legal_model] structure ClinicalBloodLogisticsRecord where
  packagingCompliant : FactStatus
  storageCompliant : FactStatus
  transportCompliant : FactStatus

@[legal_model] structure LogisticsOutcome where
  compliant : FactStatus
  breach : FactStatus

@[legal_model] def logisticsOutcome (r : ClinicalBloodLogisticsRecord) : LogisticsOutcome :=
  let ok := r.packagingCompliant.and (r.storageCompliant.and r.transportCompliant)
  { compliant := ok
    breach := ok.not }

@[legal_model] def art12Model : LegalModel
    (ClinicalBloodLogisticsRecord → LogisticsOutcome) :=
  ⟨{ source := art12
     methods := [.literal]
     conclusion := "临床用血的包装、储存、运输三个环节均须符合国家规定的卫生标准和要求；任一环节不符合即构成违反。"
     scopeNote := "只核三个环节的卫生标准符合性，不判断具体卫生标准内容、各环节主体或第20条罚款（已由既有模型覆盖）。"
     assumptions := ["对同一批临床用血判断。", "三环节均符合才成立整体合规；任一环节已否定即确定违反；其余未核定时保留未定。"]
     externalFacts := ["包装、储存、运输分别是否符合国家规定的卫生标准和要求。"] },
   logisticsOutcome⟩

theorem logisticsCompliant_iff (r : ClinicalBloodLogisticsRecord) :
    (art12Model.expected r).compliant = .established ↔
      r.packagingCompliant = .established ∧ r.storageCompliant = .established ∧
        r.transportCompliant = .established := by
  simp [art12Model, logisticsOutcome, FactStatus.and_eq_established_iff]

theorem logisticsBreach_iff (r : ClinicalBloodLogisticsRecord) :
    (art12Model.expected r).breach = .established ↔
      r.packagingCompliant = .negated ∨ r.storageCompliant = .negated ∨
        r.transportCompliant = .negated := by
  simp [art12Model, logisticsOutcome, not_eq_established_iff, and_eq_negated_iff]

/-- 合成对照：储存未核定而其余合规时整体结论未定，不误判为合规。 -/
example :
    (art12Model.expected
      { packagingCompliant := .established
        storageCompliant := .undetermined
        transportCompliant := .established }).compliant = .undetermined := by decide

/-! ## 第13条：临床用血核查与不得使用不符合标准血液 -/

@[legal_source] def art13 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_032", "1998-10-01", ArticleId.ordinary 13, "1"⟩
  quotation := "医疗机构对临床用血必须进行核查，不得将不符合国家规定标准的血液用于临床。"

@[legal_model] structure ClinicalUseRecord where
  isMedicalInstitution : FactStatus
  bloodForClinicalUse : FactStatus
  verificationConducted : FactStatus
  bloodConforms : FactStatus
  usedForClinical : FactStatus

@[legal_model] structure ClinicalUseOutcome where
  verificationBreach : FactStatus
  nonconformingUse : FactStatus

@[legal_model] def clinicalUseOutcome (r : ClinicalUseRecord) : ClinicalUseOutcome :=
  { verificationBreach := r.isMedicalInstitution.and
      (r.bloodForClinicalUse.and r.verificationConducted.not)
    nonconformingUse := r.isMedicalInstitution.and
      (r.usedForClinical.and r.bloodConforms.not) }

@[legal_model] def art13Model : LegalModel (ClinicalUseRecord → ClinicalUseOutcome) :=
  ⟨{ source := art13
     methods := [.literal]
     conclusion := "医疗机构对临床用血须核查；不得将不符合国家规定标准的血液用于临床。"
     scopeNote := "只核核查义务与不得使用不符合标准血液的禁止；不判断核查的具体方式、记录形式、血液标准内容或其他法律责任。"
     assumptions := ["对同一医疗机构、同一批临床用血判断。", "血液是否符合国家标准与是否用于临床分别核定，不以已核查推定符合标准。"]
     externalFacts := ["医疗机构身份、是否属于临床用血、是否进行核查、血液是否符合国家规定标准、是否用于临床。"] },
   clinicalUseOutcome⟩

theorem verificationBreach_iff (r : ClinicalUseRecord) :
    (art13Model.expected r).verificationBreach = .established ↔
      r.isMedicalInstitution = .established ∧ r.bloodForClinicalUse = .established ∧
        r.verificationConducted = .negated := by
  simp [art13Model, clinicalUseOutcome, FactStatus.and_eq_established_iff,
    not_eq_established_iff]

theorem nonconformingUse_iff (r : ClinicalUseRecord) :
    (art13Model.expected r).nonconformingUse = .established ↔
      r.isMedicalInstitution = .established ∧ r.usedForClinical = .established ∧
        r.bloodConforms = .negated := by
  simp [art13Model, clinicalUseOutcome, FactStatus.and_eq_established_iff,
    not_eq_established_iff]

/-- 合成反例：已核查仍将不符合标准血液用于临床，仍构成第13条违反。 -/
example :
    let r : ClinicalUseRecord :=
      { isMedicalInstitution := .established
        bloodForClinicalUse := .established
        verificationConducted := .established
        bloodConforms := .negated
        usedForClinical := .established }
    (art13Model.expected r).verificationBreach = .negated ∧
    (art13Model.expected r).nonconformingUse = .established := by decide

/-! ## 第14条第1款：临床用血费用范围与收费标准制定主体 -/

@[legal_source] def art14p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_032", "1998-10-01", ArticleId.ordinary 14, "1"⟩
  quotation :=
    "公民临床用血时只交付用于血液的采集、储存、分离、检验等费用；具体收费标准由国务院卫生行政部门会同国务院价格主管部门制定。"

@[legal_model] structure ClinicalBloodFeeRecord where
  citizenClinicalUse : FactStatus
  /-- 收取了采集、储存、分离、检验等法定可收费用项目以外的费用。 -/
  chargedOutsidePermittedItems : FactStatus
  feeCharged : FactStatus
  /-- 适用标准由国务院卫生行政部门参与制定。 -/
  formulatedByHealthDept : FactStatus
  /-- 适用标准由国务院价格主管部门参与制定。 -/
  formulatedByPriceDept : FactStatus
  /-- 实际收费符合前述两部门共同制定的具体标准。 -/
  chargeFollowsJointStandard : FactStatus

@[legal_model] structure ClinicalBloodFeeOutcome where
  jointStandardFormulated : FactStatus
  feeScopeBreach : FactStatus
  tariffBreach : FactStatus

@[legal_model] def clinicalBloodFeeOutcome (r : ClinicalBloodFeeRecord) :
    ClinicalBloodFeeOutcome :=
  let joint := r.formulatedByHealthDept.and r.formulatedByPriceDept
  let lawfulTariff := joint.and r.chargeFollowsJointStandard
  { jointStandardFormulated := joint
    feeScopeBreach := r.citizenClinicalUse.and r.chargedOutsidePermittedItems
    tariffBreach := r.citizenClinicalUse.and (r.feeCharged.and lawfulTariff.not) }

@[legal_model] def art14p1Model : LegalModel
    (ClinicalBloodFeeRecord → ClinicalBloodFeeOutcome) :=
  ⟨{ source := art14p1
     methods := [.literal, .systematic]
     conclusion := "公民临床用血时只交付采集、储存、分离、检验等法定费用；具体收费标准由国务院卫生行政部门会同国务院价格主管部门共同制定，收费须符合该共同标准。"
     scopeNote := "只核费用项目范围与收费标准制定主体及符合性；具体收费标准金额和“等”字涵盖的具体成本项目由外部规范核定，不在本条内确定。本款不判断第11条买卖禁令。"
     assumptions := ["以收费行为是否发生及收费是否落在法定项目范围为事实输入。", "“会同”按两部门共同制定理解，单一部门标准不满足本款制定主体要求。", "收费符合共同标准仅在标准已由两部门共同制定时成立。"],
     externalFacts := ["是否属于公民临床用血、是否收取法定项目外费用、是否实际收费、标准制定部门及收费是否符合标准。"] },
   clinicalBloodFeeOutcome⟩

theorem jointStandardFormulated_iff (r : ClinicalBloodFeeRecord) :
    (art14p1Model.expected r).jointStandardFormulated = .established ↔
      r.formulatedByHealthDept = .established ∧ r.formulatedByPriceDept = .established := by
  simp [art14p1Model, clinicalBloodFeeOutcome, FactStatus.and_eq_established_iff]

theorem feeScopeBreach_iff (r : ClinicalBloodFeeRecord) :
    (art14p1Model.expected r).feeScopeBreach = .established ↔
      r.citizenClinicalUse = .established ∧ r.chargedOutsidePermittedItems = .established := by
  simp [art14p1Model, clinicalBloodFeeOutcome, FactStatus.and_eq_established_iff]

theorem tariffBreach_iff (r : ClinicalBloodFeeRecord) :
    (art14p1Model.expected r).tariffBreach = .established ↔
      r.citizenClinicalUse = .established ∧ r.feeCharged = .established ∧
        (r.formulatedByHealthDept = .negated ∨ r.formulatedByPriceDept = .negated ∨
          r.chargeFollowsJointStandard = .negated) := by
  simp [art14p1Model, clinicalBloodFeeOutcome, FactStatus.and_eq_established_iff,
    not_eq_established_iff, and_eq_negated_iff, or_assoc]

/-- 合成反例：仅卫生行政部门单方标准，收费虽符合该标准仍不满足共同制定要求。 -/
example :
    let r : ClinicalBloodFeeRecord :=
      { citizenClinicalUse := .established
        chargedOutsidePermittedItems := .negated
        feeCharged := .established
        formulatedByHealthDept := .established
        formulatedByPriceDept := .negated
        chargeFollowsJointStandard := .established }
    (art14p1Model.expected r).jointStandardFormulated = .negated ∧
    (art14p1Model.expected r).tariffBreach = .established := by decide

/-! ## 第14条第2款：无偿献血者及其配偶、直系亲属的费用减免 -/

@[legal_source] def art14p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_032", "1998-10-01", ArticleId.ordinary 14, "2"⟩
  quotation :=
    "无偿献血者临床需要用血时，免交前款规定的费用；无偿献血者的配偶和直系亲属临床需要用血时，可以按照省、自治区、直辖市人民政府的规定免交或者减交前款规定的费用。"

@[legal_model] structure ExemptionRecord where
  voluntaryDonor : FactStatus
  donorNeedsClinicalBlood : FactStatus
  spouse : FactStatus
  /-- 属于无偿献血者的直系亲属。直系亲属范围按本条外部核定。 -/
  directRelative : FactStatus
  relativeNeedsClinicalBlood : FactStatus
  /-- 省级人民政府规定允许免交。 -/
  provincialExemptionRule : FactStatus
  /-- 省级人民政府规定允许减交。 -/
  provincialReductionRule : FactStatus

@[legal_model] structure ExemptionOutcome where
  donorExempt : FactStatus
  relativeRelation : FactStatus
  relativeExemptionAuthorized : FactStatus
  relativeReductionAuthorized : FactStatus
  relativeReliefAuthorized : FactStatus

@[legal_model] def exemptionOutcome (r : ExemptionRecord) : ExemptionOutcome :=
  let related := r.spouse.or r.directRelative
  let needs := related.and r.relativeNeedsClinicalBlood
  { donorExempt := r.voluntaryDonor.and r.donorNeedsClinicalBlood
    relativeRelation := related
    relativeExemptionAuthorized := needs.and r.provincialExemptionRule
    relativeReductionAuthorized := needs.and r.provincialReductionRule
    relativeReliefAuthorized :=
      (needs.and r.provincialExemptionRule).or (needs.and r.provincialReductionRule) }

@[legal_model] def art14p2Model : LegalModel (ExemptionRecord → ExemptionOutcome) :=
  ⟨{ source := art14p2
     methods := [.literal, .systematic]
     supporting := [⟨art14p1, .relatedProvision, "费用范围为前款规定的采集、储存、分离、检验等费用。"⟩]
     conclusion := "无偿献血者本人临床需要用血时免交前款费用；其配偶和直系亲属临床需要用血时，依省级人民政府规定可以免交或者减交。"
     scopeNote := "只核减免主体、临床用血需求及省级规定条件；不判断“直系亲属”具体范围、减免比例、退费程序或跨省适用。本人免交与亲属依省级规定的裁量性减免分别判断，不把“可以”当作必然全额免除。"
     assumptions := ["对同一献血者或其配偶、直系亲属的同一次临床用血判断。", "亲属减免以省级人民政府已有免交或减交规定为条件；无相应规定时不产生本条授权。", "减免针对前款规定的费用，不另行计算具体金额。"],
     externalFacts := ["是否为无偿献血者、本人或亲属是否临床需要用血、是否属于配偶或直系亲属、省级人民政府是否规定免交或减交。"] },
   exemptionOutcome⟩

theorem donorExempt_iff (r : ExemptionRecord) :
    (art14p2Model.expected r).donorExempt = .established ↔
      r.voluntaryDonor = .established ∧ r.donorNeedsClinicalBlood = .established := by
  simp [art14p2Model, exemptionOutcome, FactStatus.and_eq_established_iff]

theorem relativeRelation_iff (r : ExemptionRecord) :
    (art14p2Model.expected r).relativeRelation = .established ↔
      r.spouse = .established ∨ r.directRelative = .established := by
  simp [art14p2Model, exemptionOutcome, or_eq_established_iff]

theorem relativeExemptionAuthorized_iff (r : ExemptionRecord) :
    (art14p2Model.expected r).relativeExemptionAuthorized = .established ↔
      (r.spouse = .established ∨ r.directRelative = .established) ∧
        r.relativeNeedsClinicalBlood = .established ∧
        r.provincialExemptionRule = .established := by
  simp [art14p2Model, exemptionOutcome, FactStatus.and_eq_established_iff,
    or_eq_established_iff, and_assoc]

theorem relativeReductionAuthorized_iff (r : ExemptionRecord) :
    (art14p2Model.expected r).relativeReductionAuthorized = .established ↔
      (r.spouse = .established ∨ r.directRelative = .established) ∧
        r.relativeNeedsClinicalBlood = .established ∧
        r.provincialReductionRule = .established := by
  simp [art14p2Model, exemptionOutcome, FactStatus.and_eq_established_iff,
    or_eq_established_iff, and_assoc]

theorem relativeReliefAuthorized_iff (r : ExemptionRecord) :
    (art14p2Model.expected r).relativeReliefAuthorized = .established ↔
      (art14p2Model.expected r).relativeExemptionAuthorized = .established ∨
        (art14p2Model.expected r).relativeReductionAuthorized = .established := by
  simp [art14p2Model, exemptionOutcome, or_eq_established_iff]

/-- 合成对照：省级无免交或减交规定时，配偶身份本身不产生减免授权；本人免交不受影响。 -/
example :
    let r : ExemptionRecord :=
      { voluntaryDonor := .established
        donorNeedsClinicalBlood := .established
        spouse := .established
        directRelative := .negated
        relativeNeedsClinicalBlood := .established
        provincialExemptionRule := .negated
        provincialReductionRule := .negated }
    (art14p2Model.expected r).donorExempt = .established ∧
    (art14p2Model.expected r).relativeReliefAuthorized = .negated := by decide

/-- 合成对照：仅规定减交时，可减交但不自动取得免交授权。 -/
example :
    let r : ExemptionRecord :=
      { voluntaryDonor := .negated
        donorNeedsClinicalBlood := .negated
        spouse := .negated
        directRelative := .established
        relativeNeedsClinicalBlood := .established
        provincialExemptionRule := .negated
        provincialReductionRule := .established }
    (art14p2Model.expected r).relativeExemptionAuthorized = .negated ∧
    (art14p2Model.expected r).relativeReductionAuthorized = .established ∧
    (art14p2Model.expected r).relativeReliefAuthorized = .established := by decide

/-! ## 第15条第2款：应急临时采集血液 -/

@[legal_source] def art15p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_032", "1998-10-01", ArticleId.ordinary 15, "2"⟩
  quotation := "为保证应急用血，医疗机构可以临时采集血液，但应当依照本法规定，确保采血用血安全。"

@[legal_model] structure TemporaryCollectionRecord where
  isMedicalInstitution : FactStatus
  emergencyBloodNeed : FactStatus
  temporaryCollectionOccurred : FactStatus
  /-- 遵守本法关于采血、用血安全的规定；具体义务内容按各相关条款分别核定。 -/
  followsThisLaw : FactStatus
  collectionUseSafetyEnsured : FactStatus

@[legal_model] structure TemporaryCollectionOutcome where
  mayCollectTemporarily : FactStatus
  safetyCompliance : FactStatus
  collectionViolation : FactStatus

@[legal_model] def temporaryCollectionOutcome (r : TemporaryCollectionRecord) :
    TemporaryCollectionOutcome :=
  let permitted := r.isMedicalInstitution.and r.emergencyBloodNeed
  let safe := r.followsThisLaw.and r.collectionUseSafetyEnsured
  { mayCollectTemporarily := permitted
    safetyCompliance := safe
    collectionViolation := r.temporaryCollectionOccurred.and (permitted.and safe).not }

@[legal_model] def art15p2Model : LegalModel
    (TemporaryCollectionRecord → TemporaryCollectionOutcome) :=
  ⟨{ source := art15p2
     methods := [.literal, .systematic]
     conclusion := "为保证应急用血，医疗机构可以临时采集血液，但行使该权限须依照本法规定并确保采血用血安全；违反时落入本条义务违反判断。"
     scopeNote := "只核第2款临时采集的主体、应急用血前提与依法安全义务。第1款为国家提倡、指导和动员的倡导性条款，不直接设定个人强制义务，未作为独立可诉义务建模。医疗机构临时采集是否还须另行取得第8条血站设立批准，涉及第8条与第15条的体系衔接，留待法学复核，不在本模型默示扩张或排除。"
     assumptions := ["“依照本法规定”以已核定的遵守本法状态输入，不在此展开全部具体操作规程。", "“可以”为授权而非强制采集义务；未实际临时采集时不产生违反。", "仅当主体、应急需要与依法安全条件全部成立时才确定合法；任一条件已否定且实际采集时确定违反；其余未核定时保留未定。"],
     externalFacts := ["医疗机构身份、是否存在应急用血需要、是否实际临时采集血液、是否依照本法规定、是否确保采血用血安全。"] },
   temporaryCollectionOutcome⟩

theorem temporaryCollectionPermitted_iff (r : TemporaryCollectionRecord) :
    (art15p2Model.expected r).mayCollectTemporarily = .established ↔
      r.isMedicalInstitution = .established ∧ r.emergencyBloodNeed = .established := by
  simp [art15p2Model, temporaryCollectionOutcome, FactStatus.and_eq_established_iff]

theorem temporaryCollectionSafety_iff (r : TemporaryCollectionRecord) :
    (art15p2Model.expected r).safetyCompliance = .established ↔
      r.followsThisLaw = .established ∧ r.collectionUseSafetyEnsured = .established := by
  simp [art15p2Model, temporaryCollectionOutcome, FactStatus.and_eq_established_iff]

theorem temporaryCollectionViolation_iff (r : TemporaryCollectionRecord) :
    (art15p2Model.expected r).collectionViolation = .established ↔
      r.temporaryCollectionOccurred = .established ∧
        (r.isMedicalInstitution = .negated ∨ r.emergencyBloodNeed = .negated ∨
          r.followsThisLaw = .negated ∨ r.collectionUseSafetyEnsured = .negated) := by
  simp [art15p2Model, temporaryCollectionOutcome, FactStatus.and_eq_established_iff,
    not_eq_established_iff, and_eq_negated_iff, or_assoc]

/-- 合成反例：有应急需要且依法安全，临时采集不构成违反；非医疗机构或无应急需要则相反。 -/
example :
    let r : TemporaryCollectionRecord :=
      { isMedicalInstitution := .established
        emergencyBloodNeed := .established
        temporaryCollectionOccurred := .established
        followsThisLaw := .established
        collectionUseSafetyEnsured := .established }
    (art15p2Model.expected r).mayCollectTemporarily = .established ∧
    (art15p2Model.expected r).collectionViolation = .negated := by decide

example :
    let r : TemporaryCollectionRecord :=
      { isMedicalInstitution := .established
        emergencyBloodNeed := .negated
        temporaryCollectionOccurred := .established
        followsThisLaw := .established
        collectionUseSafetyEnsured := .established }
    (art15p2Model.expected r).mayCollectTemporarily = .negated ∧
    (art15p2Model.expected r).collectionViolation = .established := by decide

/-! ## 第16条第1款：用血计划、合理科学原则与禁止浪费滥用 -/

@[legal_source] def art16p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_032", "1998-10-01", ArticleId.ordinary 16, "1"⟩
  quotation := "医疗机构临床用血应当制定用血计划，遵循合理、科学的原则，不得浪费和滥用血液。"

@[legal_model] structure ClinicalUsePlanRecord where
  isMedicalInstitution : FactStatus
  planMade : FactStatus
  rationalScientificFollowed : FactStatus
  wastedBlood : FactStatus
  abusedBlood : FactStatus

@[legal_model] structure ClinicalUsePlanOutcome where
  planBreach : FactStatus
  principleBreach : FactStatus
  wasteOrAbuse : FactStatus

@[legal_model] def clinicalUsePlanOutcome (r : ClinicalUsePlanRecord) :
    ClinicalUsePlanOutcome :=
  { planBreach := r.isMedicalInstitution.and r.planMade.not
    principleBreach := r.isMedicalInstitution.and r.rationalScientificFollowed.not
    wasteOrAbuse := r.isMedicalInstitution.and (r.wastedBlood.or r.abusedBlood) }

@[legal_model] def art16p1Model : LegalModel
    (ClinicalUsePlanRecord → ClinicalUsePlanOutcome) :=
  ⟨{ source := art16p1
     methods := [.literal]
     conclusion := "医疗机构临床用血须制定用血计划、遵循合理科学原则、不得浪费或滥用血液。"
     scopeNote := "只核计划制定、合理科学原则与浪费滥用禁止；不判断计划审批形式、具体合理性医学标准或用量统计方法。"
     assumptions := ["对同一医疗机构、同一期间临床用血管理判断。", "浪费与滥用分别核定，任一成立即落入禁止；均否定时确定为无浪费滥用。"],
     externalFacts := ["医疗机构身份、是否制定用血计划、是否遵循合理科学原则、是否存在浪费或滥用血液事实。"] },
   clinicalUsePlanOutcome⟩

theorem planBreach_iff (r : ClinicalUsePlanRecord) :
    (art16p1Model.expected r).planBreach = .established ↔
      r.isMedicalInstitution = .established ∧ r.planMade = .negated := by
  simp [art16p1Model, clinicalUsePlanOutcome, FactStatus.and_eq_established_iff,
    not_eq_established_iff]

theorem principleBreach_iff (r : ClinicalUsePlanRecord) :
    (art16p1Model.expected r).principleBreach = .established ↔
      r.isMedicalInstitution = .established ∧ r.rationalScientificFollowed = .negated := by
  simp [art16p1Model, clinicalUsePlanOutcome, FactStatus.and_eq_established_iff,
    not_eq_established_iff]

theorem wasteOrAbuse_iff (r : ClinicalUsePlanRecord) :
    (art16p1Model.expected r).wasteOrAbuse = .established ↔
      r.isMedicalInstitution = .established ∧
        (r.wastedBlood = .established ∨ r.abusedBlood = .established) := by
  simp [art16p1Model, clinicalUsePlanOutcome, FactStatus.and_eq_established_iff,
    or_eq_established_iff]

/-- 合成对照：计划已制定且遵循原则但存在滥用，仅触发禁止浪费滥用项。 -/
example :
    let r : ClinicalUsePlanRecord :=
      { isMedicalInstitution := .established
        planMade := .established
        rationalScientificFollowed := .established
        wastedBlood := .negated
        abusedBlood := .established }
    (art16p1Model.expected r).planBreach = .negated ∧
    (art16p1Model.expected r).principleBreach = .negated ∧
    (art16p1Model.expected r).wasteOrAbuse = .established := by decide

/-! ## 第16条第2款：成份输血与医疗实际需要 -/

@[legal_source] def art16p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_032", "1998-10-01", ArticleId.ordinary 16, "2"⟩
  quotation := "医疗机构应当积极推行按血液成份针对医疗实际需要输血，具体管理办法由国务院卫生行政部门制定。"

@[legal_model] structure ComponentTransfusionRecord where
  isMedicalInstitution : FactStatus
  /-- 已积极推行按血液成份输血。 -/
  componentTransfusionPromoted : FactStatus
  /-- 输血针对医疗实际需要。 -/
  matchesActualMedicalNeed : FactStatus

@[legal_model] structure ComponentTransfusionOutcome where
  /-- 原文“应当积极推行按血液成份针对医疗实际需要输血”施加于医疗机构的义务。主体为医疗机构时成立。义务成立不等于违法或处罚认定。 -/
  dutyToPromoteActively : FactStatus
  componentUsePromoted : FactStatus
  matchedActualNeed : FactStatus
  /-- 该义务是否履行：已积极推行且针对医疗实际需要为 established；已知未积极推行或已知不针对实际需要为 negated。negated 只表示义务未履行，不是违法成立，也不是处罚结论。事实未核定时为 undetermined。具体管理办法是实施安排，不作为义务是否履行的条件。 -/
  obligationPerformed : FactStatus

@[legal_model] def componentTransfusionOutcome (r : ComponentTransfusionRecord) :
    ComponentTransfusionOutcome :=
  { dutyToPromoteActively := r.isMedicalInstitution
    componentUsePromoted := r.componentTransfusionPromoted
    matchedActualNeed := r.matchesActualMedicalNeed
    obligationPerformed :=
      r.componentTransfusionPromoted.and r.matchesActualMedicalNeed }

@[legal_model] def art16p2Model : LegalModel
    (ComponentTransfusionRecord → ComponentTransfusionOutcome) :=
  ⟨{ source := art16p2
     methods := [.literal]
     conclusion := "医疗机构应当积极推行按血液成份针对医疗实际需要输血。模型保留该义务，并分别记录义务是否适用于该主体、以及义务是否履行。已知未积极推行或已知不针对实际需要时，义务未履行记为 negated；该 negated 不是违法成立，也不另造处罚结论。具体管理办法由国务院卫生行政部门制定，属于实施安排，不作为“应当”义务是否成立或是否履行的条件。"
     scopeNote := "只记录第16条第2款的应当积极推行义务及其履行状态。不把义务未履行命名或表述为已经认定违法。具体管理办法的内容不在本款原文中，不据此增加义务成立或履行的前提，也不假定管理办法会规定违法认定。"
     assumptions := ["对同一医疗机构、同一临床用血情形判断。", "“积极推行”与“针对医疗实际需要”分别核定；已知任一项否定即义务未履行，只有相关事实未核定时才保持未定。", "具体管理办法不进入义务成立或义务履行的判断。"],
     externalFacts := ["医疗机构身份、是否积极推行按血液成份输血、输血是否针对医疗实际需要。"] },
   componentTransfusionOutcome⟩

theorem dutyToPromoteActively_iff (r : ComponentTransfusionRecord) :
    (art16p2Model.expected r).dutyToPromoteActively = .established ↔
      r.isMedicalInstitution = .established := by
  simp [art16p2Model, componentTransfusionOutcome]

theorem componentTransfusionObligationPerformed_iff (r : ComponentTransfusionRecord) :
    (art16p2Model.expected r).obligationPerformed = .established ↔
      r.componentTransfusionPromoted = .established ∧
        r.matchesActualMedicalNeed = .established := by
  simp [art16p2Model, componentTransfusionOutcome, FactStatus.and_eq_established_iff]

/-- 已知未积极推行或已知不针对实际需要时，义务未履行记为 negated。
该 negated 只表示未履行，不是违法或处罚认定。 -/
theorem componentTransfusionObligationNotPerformed_iff (r : ComponentTransfusionRecord) :
    (art16p2Model.expected r).obligationPerformed = .negated ↔
      r.componentTransfusionPromoted = .negated ∨
        r.matchesActualMedicalNeed = .negated := by
  simp [art16p2Model, componentTransfusionOutcome, and_eq_negated_iff]

/-- 已知未积极推行时，保留“应当积极推行”的义务，并把未履行记为 negated，而不是未定。 -/
example :
    let r : ComponentTransfusionRecord :=
      { isMedicalInstitution := .established
        componentTransfusionPromoted := .negated
        matchesActualMedicalNeed := .established }
    (art16p2Model.expected r).dutyToPromoteActively = .established ∧
    (art16p2Model.expected r).obligationPerformed = .negated := by decide

/-- 已积极推行但不针对医疗实际需要时，义务未履行；这不是处罚结论。 -/
example :
    let r : ComponentTransfusionRecord :=
      { isMedicalInstitution := .established
        componentTransfusionPromoted := .established
        matchesActualMedicalNeed := .negated }
    (art16p2Model.expected r).obligationPerformed = .negated := by decide

end CnLaw.Semantics.BloodDonation
