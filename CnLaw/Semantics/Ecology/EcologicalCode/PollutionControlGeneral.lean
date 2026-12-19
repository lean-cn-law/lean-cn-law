import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Allocation
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国生态环境法典》环境污染防治通则

全国骨架现行文本（`cn_07_001`，2026-08-15 施行）。
逐条原文锚点：`lexifina/china-law@8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f`
`法律/生态环境法典/第0150条.md` 至 `第0164条.md`。

本模块选取义务与禁止可判定的条款：
- 第 150 条：排放污染物的单位和个人采取措施防治生产、生活等活动中产生的污染。
- 第 151 条：排放须符合排放标准、总量控制指标、排污许可管理及有关法律法规规章。
- 第 152 条：排放污染物的企业事业单位建立污染防治责任制度并明确责任。
- 第 157 条：企业事业单位遵守分解落实到本单位的重点污染物总量控制指标。
- 第 162 条：污染防治设施三同时、符合经批准环评要求、不得擅自拆除或闲置及投产使用前验收。
- 第 163 条：企业事业单位和其他生产经营者依法设置、使用排污口。
- 第 164 条第 1 款：禁止以逃避监管方式排放污染物；第 2 款：禁止向法定水体等地点倾倒、
  堆放、贮存固体废物和其他污染物。

第 153–156、158–161 条主要规定标准制定、总量指标分解、暂停审批、约谈、统计调查和
评估制度建设等公权力或制度安排，本模块不将其改写为私人禁止或私人义务。

共用口径：事实用 `FactStatus` 三值（证实、否定、未核定）。未知事实不推定为成立，
也不推定为违法；“可以”不编码为义务；转致的其他法律要求仅保留为外部核定事实。
总量控制指标与排放量采用 `Allocation.ExactRat` 精确比较，不取整、不换算固定单位。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.PollutionControlGeneral
open CnLaw CnLaw.Organization CnLaw.Allocation

@[legal_auxiliary "三值析取成立的通用充要条件"]
private theorem or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定成立的通用充要条件"]
private theorem not_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值合取否定成立的通用充要条件"]
private theorem and_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值合取右项否定时结果必为否定"]
private theorem and_negated_right (a : FactStatus) :
    a.and .negated = .negated := by
  cases a <;> rfl

@[legal_auxiliary "三值析取右项否定时结果与原项相同"]
private theorem or_negated_right (a : FactStatus) :
    a.or .negated = a := by
  cases a <;> rfl

/-! ## 第 150 条：污染防治的一般义务 -/

@[legal_source] def art150 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 150, "1"⟩
  quotation := "排放污染物的单位和个人，应当采取有效措施，防治在生产、生活和其他活动中产生的大气污染、水污染、海洋污染、土壤污染、固体废物污染、噪声污染、放射性污染，以及化学物质污染、电磁辐射污染、光污染等环境污染。"

@[legal_model, legal_non_action] inductive PollutionKind where
  | air | water | marine | soil | solidWaste | noise | radioactive | chemical
  | electromagnetic | light
  deriving DecidableEq

@[legal_model] def pollutionKinds : LegalModel (List PollutionKind) :=
  ⟨{ source := art150
     methods := [.literal]
     conclusion := "第 150 条明列十类环境污染；句末“等环境污染”另留其他环境污染的外部核定位置，不并入这十类。"
     scopeNote := "仅列明列种类，不判断具体污染是否发生或是否达到损害程度。" },
   [.air, .water, .marine, .soil, .solidWaste, .noise, .radioactive, .chemical,
    .electromagnetic, .light]⟩

@[legal_model] def pollutionKindTerms : LegalModel.EnumerationMapping pollutionKinds where
  entries := [("大气污染", [.air]), ("水污染", [.water]), ("海洋污染", [.marine]),
    ("土壤污染", [.soil]), ("固体废物污染", [.solidWaste]), ("噪声污染", [.noise]),
    ("放射性污染", [.radioactive]), ("化学物质污染", [.chemical]),
    ("电磁辐射污染", [.electromagnetic]), ("光污染", [.light])]

/-- 主体、活动所生各种污染及所采取的有效措施分别记录。 -/
@[legal_model] structure PollutionPrevention where
  discharging : FactStatus
  generated : PollutionKind → FactStatus
  otherGenerated : FactStatus
  measures : PollutionKind → FactStatus
  otherMeasures : FactStatus

@[legal_model] def pollutionGenerated (f : PollutionPrevention) : FactStatus :=
  ((pollutionKinds.expected.map f.generated).foldr FactStatus.or .negated).or f.otherGenerated

/-- 对每一类已产生污染须采取有效措施；未产生该类污染的，不要求针对该类采取措施。 -/
@[legal_model] def pollutionControlled (f : PollutionPrevention) : FactStatus :=
  (FactStatus.all (pollutionKinds.expected.map fun k =>
    (f.generated k).not.or (f.measures k))).and
    ((f.otherGenerated.not).or f.otherMeasures)

@[legal_model] def pollutionPreventionStatus (f : PollutionPrevention) : FactStatus :=
  (f.discharging.and (pollutionGenerated f)).and (pollutionControlled f).not

@[legal_model] def pollutionPrevention : LegalModel (PollutionPrevention → FactStatus) :=
  ⟨{ source := art150
     methods := [.literal, .systematic]
     conclusion := "排放污染物的单位和个人，应当对生产、生活和其他活动中产生的明列或其他环境污染采取有效措施；有污染产生而未采取有效措施即构成该项义务的违反。"
     scopeNote := "仅判断第 150 条防治义务的履行，不判断污染损害、行政处罚或刑事责任；“有效措施”、主体范围及污染类别由外部核定；“等环境污染”不表示未列污染当然不受防治。"
     externalFacts := ["是否属于排放污染物的单位和个人、生产生活或其他活动所生各类污染、是否采取有效措施、其他环境污染事实。"] },
   pollutionPreventionStatus⟩

theorem pollution_prevention_iff (f : PollutionPrevention) :
    pollutionPrevention.expected f = .established ↔
      f.discharging = .established ∧ pollutionGenerated f = .established ∧
        pollutionControlled f = .negated := by
  change pollutionPreventionStatus f = .established ↔ _
  unfold pollutionPreventionStatus
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff,
    not_established_iff]
  constructor
  · rintro ⟨⟨hd, hg⟩, hc⟩; exact ⟨hd, hg, hc⟩
  · rintro ⟨hd, hg, hc⟩; exact ⟨⟨hd, hg⟩, hc⟩

theorem pollution_prevention_excluded (f : PollutionPrevention)
    (h : pollutionControlled f = .established) :
    pollutionPrevention.expected f = .negated := by
  change pollutionPreventionStatus f = .negated
  unfold pollutionPreventionStatus
  rw [h]
  rw [show (FactStatus.established).not = .negated from rfl, and_negated_right]

theorem pollution_prevention_unknown (f : PollutionPrevention)
    (hd : f.discharging = .established)
    (hg : pollutionGenerated f = .established)
    (hc : pollutionControlled f = .undetermined) :
    pollutionPrevention.expected f = .undetermined := by
  change pollutionPreventionStatus f = .undetermined
  unfold pollutionPreventionStatus
  rw [hd, hg, hc]
  decide

/-! ## 第 151 条：排放标准、总量控制、排污许可与法规要求 -/

@[legal_source] def art151 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 151, "1"⟩
  quotation := "排放污染物，应当符合污染物排放标准、重点污染物排放总量控制指标、排污许可管理和有关法律、法规、规章的要求。"

@[legal_model] structure EmissionCompliance where
  discharging : FactStatus
  meetsStandard : FactStatus
  meetsTotalControl : FactStatus
  meetsPermitManagement : FactStatus
  meetsOtherLawRequirements : FactStatus

@[legal_model] def emissionComplianceMet (f : EmissionCompliance) : FactStatus :=
  FactStatus.all [f.meetsStandard, f.meetsTotalControl, f.meetsPermitManagement,
    f.meetsOtherLawRequirements]

@[legal_model] def emissionViolationStatus (f : EmissionCompliance) : FactStatus :=
  f.discharging.and (emissionComplianceMet f).not

@[legal_model] def emissionViolation : LegalModel (EmissionCompliance → FactStatus) :=
  ⟨{ source := art151
     methods := [.literal, .systematic]
     supporting := [⟨art150, .relatedProvision, "第 150 条为污染防治一般义务；本条细列排放合规要求。"⟩]
     conclusion := "排放污染物须同时符合排放标准、重点污染物总量控制指标、排污许可管理和有关法律、法规、规章的要求；任一项经核定不符合且行为人正在排放，即构成违反。"
     scopeNote := "仅判断本条排放合规义务，不判断排放标准或总量指标的具体数值，也不替有关法律、法规、规章作实体判断；排污许可管理仅作为一个合规维度，不外延为许可审批程序。"
     externalFacts := ["行为人是否排放污染物、是否符合排放标准、总量控制指标、排污许可管理及其他有关法律法规规章要求。"] },
   emissionViolationStatus⟩

theorem emission_violation_iff (f : EmissionCompliance) :
    emissionViolation.expected f = .established ↔
      f.discharging = .established ∧ emissionComplianceMet f = .negated := by
  change emissionViolationStatus f = .established ↔ _
  unfold emissionViolationStatus
  rw [FactStatus.and_eq_established_iff, not_established_iff]

theorem emission_compliance_negated_iff (f : EmissionCompliance) :
    emissionComplianceMet f = .negated ↔
      f.meetsStandard = .negated ∨ f.meetsTotalControl = .negated ∨
        f.meetsPermitManagement = .negated ∨ f.meetsOtherLawRequirements = .negated := by
  unfold emissionComplianceMet
  cases f.meetsStandard <;> cases f.meetsTotalControl <;>
    cases f.meetsPermitManagement <;> cases f.meetsOtherLawRequirements <;>
      simp [FactStatus.all, FactStatus.and]

theorem emission_permit_missing (f : EmissionCompliance)
    (hd : f.discharging = .established)
    (hp : f.meetsPermitManagement = .negated) :
    emissionViolation.expected f = .established := by
  rw [emission_violation_iff, emission_compliance_negated_iff]
  exact ⟨hd, Or.inr (Or.inr (Or.inl hp))⟩

theorem emission_unknown (f : EmissionCompliance)
    (hd : f.discharging = .established)
    (hs : f.meetsStandard = .established)
    (ht : f.meetsTotalControl = .established)
    (ho : f.meetsOtherLawRequirements = .established)
    (hp : f.meetsPermitManagement = .undetermined) :
    emissionViolation.expected f = .undetermined := by
  change emissionViolationStatus f = .undetermined
  unfold emissionViolationStatus emissionComplianceMet
  rw [hd, hs, ht, ho, hp]
  decide

theorem emission_compliant (f : EmissionCompliance)
    (h : emissionComplianceMet f = .established) :
    emissionViolation.expected f = .negated := by
  change emissionViolationStatus f = .negated
  unfold emissionViolationStatus
  rw [h]
  rw [show (FactStatus.established).not = .negated from rfl, and_negated_right]

/-! ## 第 152 条：污染防治责任制度 -/

@[legal_source] def art152 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 152, "1"⟩
  quotation := "排放污染物的企业事业单位，应当建立污染防治责任制度，明确单位负责人和相关人员的责任。"

@[legal_model] structure ResponsibilitySystem where
  subject : FactStatus
  systemEstablished : FactStatus
  headResponsibility : FactStatus
  staffResponsibility : FactStatus

@[legal_model] def responsibilityMet (f : ResponsibilitySystem) : FactStatus :=
  f.systemEstablished.and (f.headResponsibility.and f.staffResponsibility)

@[legal_model] def responsibilityViolationStatus (f : ResponsibilitySystem) : FactStatus :=
  f.subject.and (responsibilityMet f).not

@[legal_model] def responsibilityViolation : LegalModel (ResponsibilitySystem → FactStatus) :=
  ⟨{ source := art152
     methods := [.literal]
     conclusion := "排放污染物的企业事业单位，须建立污染防治责任制度并明确单位负责人和相关人员的责任；三项要求任一未落实即构成违反。"
     scopeNote := "仅判断本条责任制度建设义务，不判断制度内容是否充分、具体责任人处分或行政责任；单位负责人与相关人员的责任分别核对。"
     externalFacts := ["是否属于排放污染物的企业事业单位、是否建立污染防治责任制度、是否明确单位负责人和各类相关人员的责任。"] },
   responsibilityViolationStatus⟩

theorem responsibility_violation_iff (f : ResponsibilitySystem) :
    responsibilityViolation.expected f = .established ↔
      f.subject = .established ∧ responsibilityMet f = .negated := by
  change responsibilityViolationStatus f = .established ↔ _
  unfold responsibilityViolationStatus
  rw [FactStatus.and_eq_established_iff, not_established_iff]

theorem responsibility_system_missing (f : ResponsibilitySystem)
    (hs : f.subject = .established)
    (hsystem : f.systemEstablished = .negated) :
    responsibilityViolation.expected f = .established := by
  have hm : responsibilityMet f = .negated := by
    simp [responsibilityMet, hsystem, FactStatus.and]
  change responsibilityViolationStatus f = .established
  unfold responsibilityViolationStatus
  rw [hs, hm]
  rfl

theorem responsibility_unknown (f : ResponsibilitySystem)
    (hs : f.subject = .established)
    (hsystem : f.systemEstablished = .established)
    (hh : f.headResponsibility = .established)
    (ht : f.staffResponsibility = .undetermined) :
    responsibilityViolation.expected f = .undetermined := by
  have hm : responsibilityMet f = .undetermined := by
    simp [responsibilityMet, hsystem, hh, ht, FactStatus.and]
  change responsibilityViolationStatus f = .undetermined
  unfold responsibilityViolationStatus
  rw [hs, hm]
  decide

theorem responsibility_compliant (f : ResponsibilitySystem)
    (h : responsibilityMet f = .established) :
    responsibilityViolation.expected f = .negated := by
  change responsibilityViolationStatus f = .negated
  unfold responsibilityViolationStatus
  rw [h]
  rw [show (FactStatus.established).not = .negated from rfl, and_negated_right]

/-! ## 第 157 条：遵守分解到本单位的总量控制指标 -/

@[legal_source] def art157 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 157, "1"⟩
  quotation := "企业事业单位应当遵守分解落实到本单位的重点污染物排放总量控制指标。"

@[legal_model] structure QuotaEntry where
  indicator : Option ExactRat
  actual : Option ExactRat

/-- 实际排放量不高于指标即符合；严格高于指标即超出；任一项未核定保留未定。 -/
@[legal_model] def withinQuota (entry : QuotaEntry) : FactStatus :=
  match entry.indicator, entry.actual with
  | some indicator, some actual =>
      FactStatus.ofBool (decide (ExactRat.le actual indicator))
  | _, _ => .undetermined

@[legal_model] structure TotalControlCompliance where
  subject : FactStatus
  quotas : List QuotaEntry

@[legal_model] def quotaViolationStatus (f : TotalControlCompliance) : FactStatus :=
  f.subject.and (FactStatus.all (f.quotas.map withinQuota)).not

@[legal_model] def quotaViolation : LegalModel (TotalControlCompliance → FactStatus) :=
  ⟨{ source := art157
     methods := [.literal, .systematic]
     supporting := [⟨art151, .relatedProvision, "第 151 条将总量控制指标列为排放合规要件；本条明定企业事业单位遵守分解到本单位指标的义务。"⟩]
     conclusion := "企业事业单位对分解到本单位的重点污染物排放总量控制指标，须逐项保证实际排放量不超过对应指标；恰等于指标符合要求，严格超过指标即构成违反。"
     scopeNote := "仅按同一污染物、同一核算口径比较实际排放量与指标；不设定单位、期间、监测方法、指标分解权限或超标后的具体责任，多个指标须逐项核对。"
     assumptions := ["排放量与指标用 ExactRat 非负有理数表示，交叉相乘精确比较，不取整。"]
     externalFacts := ["是否属于企业事业单位、分解落实到本单位的各重点污染物指标及同一口径的实际排放量。"] },
   quotaViolationStatus⟩

theorem quota_within_iff (indicator actual : ExactRat) :
    withinQuota ⟨some indicator, some actual⟩ = .established ↔
      ExactRat.le actual indicator := by
  by_cases h : ExactRat.le actual indicator
  · simp [withinQuota, FactStatus.ofBool, h]
  · simp [withinQuota, FactStatus.ofBool, h]

theorem quota_over_iff (indicator actual : ExactRat) :
    withinQuota ⟨some indicator, some actual⟩ = .negated ↔
      ExactRat.lt indicator actual := by
  have hswap : ¬ ExactRat.le actual indicator ↔ ExactRat.lt indicator actual := by
    unfold ExactRat.le ExactRat.lt
    omega
  by_cases h : ExactRat.lt indicator actual
  · have hn : ¬ ExactRat.le actual indicator := hswap.mpr h
    simp [withinQuota, FactStatus.ofBool, hn, h]
  · have hle : ExactRat.le actual indicator := by
      by_cases hle : ExactRat.le actual indicator
      · exact hle
      · exact absurd (hswap.mp hle) h
    simp [withinQuota, FactStatus.ofBool, hle, h]

theorem quota_missing_unknown (indicator : Option ExactRat) :
    withinQuota ⟨indicator, none⟩ = .undetermined := by
  cases indicator <;> rfl

theorem quota_violation_single_iff (subject : FactStatus) (indicator actual : ExactRat) :
    quotaViolation.expected ⟨subject, [⟨some indicator, some actual⟩]⟩ = .established ↔
      subject = .established ∧ ExactRat.lt indicator actual := by
  change quotaViolationStatus ⟨subject, [⟨some indicator, some actual⟩]⟩ = .established ↔ _
  unfold quotaViolationStatus
  simp only [List.map_cons, List.map_nil, FactStatus.all, FactStatus.and_established,
    FactStatus.and_eq_established_iff, not_established_iff, quota_over_iff]

theorem quota_equality_compliant (subject : FactStatus) (indicator : ExactRat) :
    quotaViolation.expected ⟨subject, [⟨some indicator, some indicator⟩]⟩ = .negated := by
  have hle : ExactRat.le indicator indicator := by
    unfold ExactRat.le
    omega
  have hwithin : withinQuota ⟨some indicator, some indicator⟩ = .established := by
    simp [withinQuota, FactStatus.ofBool, hle]
  have hall : FactStatus.all [withinQuota ⟨some indicator, some indicator⟩] = .established := by
    rw [FactStatus.all_eq_established_iff]
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact hwithin
  change quotaViolationStatus ⟨subject, [⟨some indicator, some indicator⟩]⟩ = .negated
  unfold quotaViolationStatus
  simp only [List.map_cons, List.map_nil]
  rw [hall]
  rw [show (FactStatus.established).not = .negated from rfl, and_negated_right]

theorem quota_missing_violation_unknown (subject : FactStatus) (actual : ExactRat)
    (hs : subject = .established) :
    quotaViolation.expected ⟨subject, [⟨none, some actual⟩]⟩ = .undetermined := by
  have hall : FactStatus.all [withinQuota ⟨none, some actual⟩] = .undetermined := by
    simp [withinQuota, FactStatus.all, FactStatus.and]
  change quotaViolationStatus ⟨subject, [⟨none, some actual⟩]⟩ = .undetermined
  unfold quotaViolationStatus
  simp only [List.map_cons, List.map_nil]
  rw [hall, hs]
  decide

/-! ## 第 162 条：污染防治设施三同时、环评符合、不得擅自拆除或闲置及验收 -/

@[legal_source] def art162p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 162, "1"⟩
  quotation := "建设项目中的污染防治设施，应当与主体工程同时设计、同时施工、同时投产使用。污染防治设施应当符合经批准的生态环境影响报告书、生态环境影响报告表的要求，不得擅自拆除或者闲置。"

@[legal_source] def art162p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 162, "2"⟩
  quotation := "建设项目在投入生产或者使用前，建设单位应当按照国家规定，对配套建设的污染防治设施进行验收。"

@[legal_model] structure FacilityOperation where
  facilitiesInProject : FactStatus
  simultaneousDesign : FactStatus
  simultaneousConstruction : FactStatus
  simultaneousCommissioning : FactStatus
  conformsApprovedEia : FactStatus
  dismantled : FactStatus
  dismantleAuthorized : FactStatus
  idle : FactStatus
  idleAuthorized : FactStatus

@[legal_model] def threeSimultaneousDuty (f : FacilityOperation) : FactStatus :=
  f.simultaneousDesign.and (f.simultaneousConstruction.and f.simultaneousCommissioning)

@[legal_model] def threeSimultaneousBreach (f : FacilityOperation) : FactStatus :=
  f.facilitiesInProject.and (threeSimultaneousDuty f).not

@[legal_model] def eiaMismatch (f : FacilityOperation) : FactStatus :=
  f.facilitiesInProject.and f.conformsApprovedEia.not

@[legal_model] def unauthorizedRemovalOrIdle (f : FacilityOperation) : FactStatus :=
  f.facilitiesInProject.and
    ((f.dismantled.and f.dismantleAuthorized.not).or
      (f.idle.and f.idleAuthorized.not))

@[legal_model] def facilityControl :
    LegalModel (FacilityOperation → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := art162p1
     methods := [.literal, .systematic]
     supporting := [⟨art162p2, .relatedProvision, "第 2 款规定投入生产或者使用前的验收义务。"⟩]
     conclusion := "建设项目中的污染防治设施须与主体工程同时设计、同时施工、同时投产使用，符合经批准的环境影响报告书或报告表要求，且不得擅自拆除或闲置；设施在项目范围内而任一项未满足，分别构成相应违反。"
     scopeNote := "仅判断第 1 款三项设施义务；“擅自”按实施拆除或闲置且未获授权建模，授权由外部规范核定；本模型不判断环评审批、验收程序合法性或处罚。"
     externalFacts := ["项目内是否有污染防治设施、同时设计施工投产、是否符合经批准环评文件、是否拆除或闲置及是否获授权。"] },
   fun f => (threeSimultaneousBreach f, eiaMismatch f, unauthorizedRemovalOrIdle f)⟩

theorem facility_three_simultaneous_iff (f : FacilityOperation) :
    (facilityControl.expected f).1 = .established ↔
      f.facilitiesInProject = .established ∧
        threeSimultaneousDuty f = .negated := by
  change threeSimultaneousBreach f = .established ↔ _
  unfold threeSimultaneousBreach
  rw [FactStatus.and_eq_established_iff, not_established_iff]

theorem facility_three_unknown (f : FacilityOperation)
    (hf : f.facilitiesInProject = .established)
    (hd : f.simultaneousDesign = .established)
    (hc : f.simultaneousConstruction = .established)
    (hm : f.simultaneousCommissioning = .undetermined) :
    (facilityControl.expected f).1 = .undetermined := by
  have hduty : threeSimultaneousDuty f = .undetermined := by
    simp [threeSimultaneousDuty, hd, hc, hm, FactStatus.and]
  change threeSimultaneousBreach f = .undetermined
  unfold threeSimultaneousBreach
  rw [hf, hduty]
  decide

theorem facility_eia_mismatch_iff (f : FacilityOperation) :
    (facilityControl.expected f).2.1 = .established ↔
      f.facilitiesInProject = .established ∧ f.conformsApprovedEia = .negated := by
  change eiaMismatch f = .established ↔ _
  unfold eiaMismatch
  rw [FactStatus.and_eq_established_iff, not_established_iff]

theorem facility_eia_unknown (f : FacilityOperation)
    (hf : f.facilitiesInProject = .established)
    (he : f.conformsApprovedEia = .undetermined) :
    (facilityControl.expected f).2.1 = .undetermined := by
  change eiaMismatch f = .undetermined
  unfold eiaMismatch
  rw [hf, he]
  decide

theorem facility_unauthorized_removal_iff (f : FacilityOperation) :
    (facilityControl.expected f).2.2 = .established ↔
      f.facilitiesInProject = .established ∧
        ((f.dismantled = .established ∧ f.dismantleAuthorized = .negated) ∨
          (f.idle = .established ∧ f.idleAuthorized = .negated)) := by
  change unauthorizedRemovalOrIdle f = .established ↔ _
  unfold unauthorizedRemovalOrIdle
  rw [FactStatus.and_eq_established_iff]
  simp only [or_established_iff, FactStatus.and_eq_established_iff, not_established_iff]

theorem facility_authorized_removal_compliant (f : FacilityOperation)
    (hd : f.dismantleAuthorized = .established)
    (hi : f.idleAuthorized = .established) :
    (facilityControl.expected f).2.2 = .negated := by
  have hda : f.dismantleAuthorized.not = .negated := by rw [hd]; rfl
  have hia : f.idleAuthorized.not = .negated := by rw [hi]; rfl
  have hleft : f.dismantled.and f.dismantleAuthorized.not = .negated := by
    rw [hda]; exact and_negated_right _
  have hright : f.idle.and f.idleAuthorized.not = .negated := by
    rw [hia]; exact and_negated_right _
  change unauthorizedRemovalOrIdle f = .negated
  unfold unauthorizedRemovalOrIdle
  rw [hleft, hright, show FactStatus.negated.or FactStatus.negated = .negated from rfl,
    and_negated_right]

@[legal_model] structure AcceptanceFacts where
  constructionUnit : FactStatus
  facilitiesInProject : FactStatus
  putIntoProductionOrUse : FactStatus
  acceptedBeforeUse : FactStatus

@[legal_model] def acceptanceViolationStatus (f : AcceptanceFacts) : FactStatus :=
  f.constructionUnit.and
    (f.facilitiesInProject.and
      (f.putIntoProductionOrUse.and f.acceptedBeforeUse.not))

@[legal_model] def facilityAcceptance : LegalModel (AcceptanceFacts → FactStatus) :=
  ⟨{ source := art162p2
     methods := [.literal, .systematic]
     conclusion := "建设项目投入生产或者使用前，建设单位应当按照国家规定对配套污染防治设施验收；项目已投入生产或使用而未在投入前依法验收，构成该义务的违反。"
     scopeNote := "仅判断投入生产或使用前的验收义务是否违反，不判断验收主体、验收标准、验收程序、验收结论效力或未验收的处罚；是否属于建设单位、是否投入生产或使用及是否在投入前依法验收由外部核定。"
     externalFacts := ["建设单位身份、配套污染防治设施、是否已投入生产或使用、是否在投入前按国家规定完成验收。"] },
   acceptanceViolationStatus⟩

theorem facility_acceptance_iff (f : AcceptanceFacts) :
    facilityAcceptance.expected f = .established ↔
      f.constructionUnit = .established ∧ f.facilitiesInProject = .established ∧
        f.putIntoProductionOrUse = .established ∧ f.acceptedBeforeUse = .negated := by
  change acceptanceViolationStatus f = .established ↔ _
  unfold acceptanceViolationStatus
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_established_iff, not_established_iff]

theorem facility_acceptance_compliant (f : AcceptanceFacts)
    (h : f.acceptedBeforeUse = .established) :
    facilityAcceptance.expected f = .negated := by
  have hnot : f.acceptedBeforeUse.not = .negated := by rw [h]; rfl
  change acceptanceViolationStatus f = .negated
  unfold acceptanceViolationStatus
  rw [hnot]
  repeat rw [and_negated_right]

/-! ## 第 163 条：污染物排放口的设置、使用 -/

@[legal_source] def art163 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 163, "1"⟩
  quotation := "企业事业单位和其他生产经营者排放污染物的，应当依照法律法规和国务院生态环境主管部门的规定设置、使用污染物排放口（以下简称排污口）。"

@[legal_model] structure OutletUse where
  coveredOperator : FactStatus
  emitsPollutants : FactStatus
  settingMeetsRules : FactStatus
  usingMeetsRules : FactStatus

@[legal_model] def outletViolationStatus (f : OutletUse) : FactStatus :=
  (f.coveredOperator.and f.emitsPollutants).and
    (f.settingMeetsRules.and f.usingMeetsRules).not

@[legal_model] def outletViolation : LegalModel (OutletUse → FactStatus) :=
  ⟨{ source := art163
     methods := [.literal, .systematic]
     conclusion := "企业事业单位和其他生产经营者排放污染物的，须依法设置并使用排污口；主体或排放要件与合规要件同时具备时，设置或使用不符合规定即构成违反。"
     scopeNote := "仅判断排污口设置、使用的合规义务，不设定排污口具体技术规范，不判断排污许可审批或逃避监管的行政处罚；有关法律法规和国务院生态环境主管部门规定的内容由外部核定。"
     externalFacts := ["是否属于企业事业单位或其他生产经营者、是否排放污染物、设置和使用排污口是否符合适用规定。"] },
   outletViolationStatus⟩

theorem outlet_violation_iff (f : OutletUse) :
    outletViolation.expected f = .established ↔
      f.coveredOperator = .established ∧ f.emitsPollutants = .established ∧
        (f.settingMeetsRules = .negated ∨ f.usingMeetsRules = .negated) := by
  change outletViolationStatus f = .established ↔ _
  unfold outletViolationStatus
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff,
    not_established_iff, and_negated_iff]
  constructor
  · rintro ⟨⟨hc, he⟩, hor⟩; exact ⟨hc, he, hor⟩
  · rintro ⟨hc, he, hor⟩; exact ⟨⟨hc, he⟩, hor⟩

theorem outlet_unknown (f : OutletUse)
    (hc : f.coveredOperator = .established)
    (he : f.emitsPollutants = .established)
    (hs : f.settingMeetsRules = .established)
    (hu : f.usingMeetsRules = .undetermined) :
    outletViolation.expected f = .undetermined := by
  change outletViolationStatus f = .undetermined
  unfold outletViolationStatus
  rw [hc, he, hs, hu]
  decide

theorem outlet_compliant (f : OutletUse)
    (h : f.settingMeetsRules.and f.usingMeetsRules = .established) :
    outletViolation.expected f = .negated := by
  have hnot : (f.settingMeetsRules.and f.usingMeetsRules).not = .negated := by
    rw [h]; rfl
  change outletViolationStatus f = .negated
  unfold outletViolationStatus
  rw [hnot, and_negated_right]

/-! ## 第 164 条第 1 款：禁止以逃避监管方式排放污染物 -/

@[legal_source] def art164p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 164, "1"⟩
  quotation := "禁止通过暗管、渗井、渗坑、灌注、裂隙、溶洞、篡改或者伪造监测数据、以逃避现场检查为目的的临时停产、非紧急情况下开启应急排放通道、不正常运行污染防治设施等逃避监管的方式排放污染物。"

@[legal_model, legal_action] inductive EvasionMethod where
  | hiddenPipe | seepageWell | seepagePit | injection | fissure | karstCave
  | tamperedOrForgedMonitoringData
  | temporaryHaltForInspectionEvasion
  | emergencyChannelNonEmergency
  | abnormalFacilityOperation
  deriving DecidableEq

@[legal_model] def evasionMethods : LegalModel (List EvasionMethod) :=
  ⟨{ source := art164p1
     methods := [.literal]
     conclusion := "第 1 款明列十类逃避监管方式；句末“等逃避监管的方式”另留外部核定的其他方式，不把明列清单当作封闭排他范围。"
     scopeNote := "仅列明列手段，不判断是否实际用于排放污染物或是否构成处罚要件。" },
   [.hiddenPipe, .seepageWell, .seepagePit, .injection, .fissure, .karstCave,
    .tamperedOrForgedMonitoringData, .temporaryHaltForInspectionEvasion,
    .emergencyChannelNonEmergency, .abnormalFacilityOperation]⟩

@[legal_model] def evasionMethodTerms : LegalModel.EnumerationMapping evasionMethods where
  entries := [("暗管", [.hiddenPipe]), ("渗井", [.seepageWell]), ("渗坑", [.seepagePit]),
    ("灌注", [.injection]), ("裂隙", [.fissure]), ("溶洞", [.karstCave]),
    ("篡改或者伪造监测数据", [.tamperedOrForgedMonitoringData]),
    ("以逃避现场检查为目的的临时停产", [.temporaryHaltForInspectionEvasion]),
    ("非紧急情况下开启应急排放通道", [.emergencyChannelNonEmergency]),
    ("不正常运行污染防治设施", [.abnormalFacilityOperation])]

@[legal_model] def evasionMethodActions :
    LegalModel (EvasionMethod → List Shared.ActionVocabulary.Action) :=
  ⟨{ source := art164p1
     methods := [.literal]
     conclusion := "十类逃避监管手段均是实施该等行为的方式，不表示各自法律后果相同。"
     scopeNote := "共享动作仅作上位实施行为归类，不决定手段范围或责任。" },
   fun _ => [.conduct]⟩

@[legal_model] structure EvasionDischarge where
  dischargesPollutants : FactStatus
  methodUsed : EvasionMethod → FactStatus
  otherEvasion : FactStatus

@[legal_model] def evasionListedStatus (f : EvasionDischarge) : FactStatus :=
  (evasionMethods.expected.map f.methodUsed).foldr FactStatus.or .negated

@[legal_model] def evasionProhibitionStatus (f : EvasionDischarge) : FactStatus :=
  f.dischargesPollutants.and ((evasionListedStatus f).or f.otherEvasion)

@[legal_model] def evasionProhibition : LegalModel (EvasionDischarge → FactStatus) :=
  ⟨{ source := art164p1
     methods := [.literal, .systematic]
     conclusion := "通过任一项明列逃避监管方式或其他逃避监管方式排放污染物的，落入第 1 款禁止；未排放污染物或未采用该等方式的，不落入本款禁止；事实未核定保留未定。"
     scopeNote := "仅判断本款禁止是否触发，不判断监测数据真实性、现场检查程序、主观目的或具体行政处罚；以逃避现场检查为目的和非紧急情况等要件由外部核定；不把明列方式视为穷尽列举。"
     externalFacts := ["是否排放污染物、是否采用各明列方式、是否存在其他逃避监管方式。"] },
   evasionProhibitionStatus⟩

theorem evasion_prohibition_iff (f : EvasionDischarge) :
    evasionProhibition.expected f = .established ↔
      f.dischargesPollutants = .established ∧
        ((f.methodUsed .hiddenPipe = .established ∨
          f.methodUsed .seepageWell = .established ∨
          f.methodUsed .seepagePit = .established ∨
          f.methodUsed .injection = .established ∨
          f.methodUsed .fissure = .established ∨
          f.methodUsed .karstCave = .established ∨
          f.methodUsed .tamperedOrForgedMonitoringData = .established ∨
          f.methodUsed .temporaryHaltForInspectionEvasion = .established ∨
          f.methodUsed .emergencyChannelNonEmergency = .established ∨
          f.methodUsed .abnormalFacilityOperation = .established) ∨
          f.otherEvasion = .established) := by
  change evasionProhibitionStatus f = .established ↔ _
  unfold evasionProhibitionStatus evasionListedStatus
  simp only [evasionMethods, List.map, List.foldr, or_negated_right,
    FactStatus.and_eq_established_iff, or_established_iff]

theorem evasion_other_suffices (f : EvasionDischarge)
    (hd : f.dischargesPollutants = .established)
    (ho : f.otherEvasion = .established) :
    evasionProhibition.expected f = .established := by
  rw [evasion_prohibition_iff, hd]
  exact ⟨rfl, Or.inr ho⟩

theorem evasion_unknown (f : EvasionDischarge)
    (hd : f.dischargesPollutants = .established)
    (hm : ∀ m, f.methodUsed m = .negated)
    (ho : f.otherEvasion = .undetermined) :
    evasionProhibition.expected f = .undetermined := by
  have hlist : evasionListedStatus f = .negated := by
    simp [evasionListedStatus, evasionMethods, hm, FactStatus.or]
  change evasionProhibitionStatus f = .undetermined
  unfold evasionProhibitionStatus
  rw [hd, hlist, ho]
  decide

/-! ## 第 164 条第 2 款：禁止向特定地点倾倒、堆放、贮存固体废物和其他污染物 -/

@[legal_source] def art164p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 164, "2"⟩
  quotation := "禁止向江河湖泊、运河、渠道、水库及其最高水位线以下的滩地和岸坡以及法律法规规定的其他地点倾倒、堆放、贮存固体废物和其他污染物。"

@[legal_model, legal_non_action] inductive DumpLocation where
  | riversAndLakes | canal | channel | reservoir
  | belowHighWaterBeachAndBank | otherStatutoryLocation
  deriving DecidableEq

@[legal_model] def dumpLocations : LegalModel (List DumpLocation) :=
  ⟨{ source := art164p2
     methods := [.literal]
     conclusion := "第 2 款明列江河湖泊、运河、渠道、水库、最高水位线以下的滩地和岸坡，以及法律法规规定的其他地点。"
     scopeNote := "不自行扩大或限缩“其他地点”，其范围由有关法律法规外部核定。" },
   [.riversAndLakes, .canal, .channel, .reservoir, .belowHighWaterBeachAndBank,
    .otherStatutoryLocation]⟩

@[legal_model] def dumpLocationTerms : LegalModel.EnumerationMapping dumpLocations where
  entries := [("江河湖泊", [.riversAndLakes]), ("运河", [.canal]), ("渠道", [.channel]),
    ("水库", [.reservoir]),
    ("最高水位线以下的滩地和岸坡", [.belowHighWaterBeachAndBank]),
    ("法律法规规定的其他地点", [.otherStatutoryLocation])]

@[legal_model, legal_action] inductive DumpAction where
  | dump | stack | store
  deriving DecidableEq

@[legal_model] def dumpActions : LegalModel (List DumpAction) :=
  ⟨{ source := art164p2
     methods := [.literal]
     conclusion := "倾倒、堆放、贮存三种行为并列受禁。"
     scopeNote := "仅列明三种处分或放置行为，不判断行为是否造成实际污染。" },
   [.dump, .stack, .store]⟩

@[legal_model] def dumpActionTerms : LegalModel.EnumerationMapping dumpActions where
  entries := [("倾倒", [.dump]), ("堆放", [.stack]), ("贮存", [.store])]

@[legal_model] def dumpActionConcepts :
    LegalModel (DumpAction → List Shared.ActionVocabulary.Action) :=
  ⟨{ source := art164p2
     methods := [.literal]
     conclusion := "三种行为均是实施处分或放置污染物的行为方式。"
     scopeNote := "共享动作只作实施行为归类，不区分三种行为的要件或责任。" },
   fun _ => [.conduct]⟩

@[legal_model, legal_non_action] inductive DumpObject where
  | solidWaste | otherPollutant
  deriving DecidableEq

@[legal_model] def dumpObjects : LegalModel (List DumpObject) :=
  ⟨{ source := art164p2
     methods := [.literal]
     conclusion := "固体废物和其他污染物均属禁止对象；“其他污染物”的具体范围外部核定。"
     scopeNote := "不自行判断污染物危险属性或数量，亦不将对象限于固体废物。" },
   [.solidWaste, .otherPollutant]⟩

@[legal_model] def dumpObjectTerms : LegalModel.EnumerationMapping dumpObjects where
  entries := [("固体废物", [.solidWaste]), ("其他污染物", [.otherPollutant])]

@[legal_model] structure DumpingFacts where
  location : DumpLocation → FactStatus
  action : DumpAction → FactStatus
  substance : DumpObject → FactStatus

@[legal_model] def dumpLocationAny (f : DumpingFacts) : FactStatus :=
  (dumpLocations.expected.map f.location).foldr FactStatus.or .negated

@[legal_model] def dumpActionAny (f : DumpingFacts) : FactStatus :=
  (dumpActions.expected.map f.action).foldr FactStatus.or .negated

@[legal_model] def dumpObjectAny (f : DumpingFacts) : FactStatus :=
  (dumpObjects.expected.map f.substance).foldr FactStatus.or .negated

@[legal_model] def dumpingProhibitionStatus (f : DumpingFacts) : FactStatus :=
  (dumpLocationAny f).and ((dumpActionAny f).and (dumpObjectAny f))

@[legal_model] def dumpingProhibition : LegalModel (DumpingFacts → FactStatus) :=
  ⟨{ source := art164p2
     methods := [.literal, .systematic]
     conclusion := "向明列地点或其他法定地点倾倒、堆放、贮存固体废物或其他污染物的，落入第 2 款禁止；地点、行为、对象任一不符合或其任一要件被否定，不落入本款禁止。"
     scopeNote := "仅判断本款禁止是否触发，不判断污染物危险属性、数量、主观故意、行政处罚或其他地点保护规范；三个维度均指同一行为，是否属于法定地点或污染物由外部核定。"
     externalFacts := ["同一行为的地点类别、行为类别和对象类别。"] },
   dumpingProhibitionStatus⟩

theorem dumping_prohibition_iff (f : DumpingFacts) :
    dumpingProhibition.expected f = .established ↔
      (f.location .riversAndLakes = .established ∨
        f.location .canal = .established ∨
        f.location .channel = .established ∨
        f.location .reservoir = .established ∨
        f.location .belowHighWaterBeachAndBank = .established ∨
        f.location .otherStatutoryLocation = .established) ∧
      (f.action .dump = .established ∨
        f.action .stack = .established ∨
        f.action .store = .established) ∧
      (f.substance .solidWaste = .established ∨
        f.substance .otherPollutant = .established) := by
  change dumpingProhibitionStatus f = .established ↔ _
  unfold dumpingProhibitionStatus dumpLocationAny dumpActionAny dumpObjectAny
  simp only [dumpLocations, dumpActions, dumpObjects, List.map, List.foldr, or_negated_right,
    FactStatus.and_eq_established_iff, or_established_iff]

theorem dumping_store_reservoir (f : DumpingFacts)
    (hl : f.location .reservoir = .established)
    (ha : f.action .store = .established)
    (ho : f.substance .otherPollutant = .established) :
    dumpingProhibition.expected f = .established := by
  rw [dumping_prohibition_iff]
  refine ⟨Or.inr (Or.inr (Or.inr (Or.inl hl))),
    Or.inr (Or.inr ha), Or.inr ho⟩

theorem dumping_unknown :
    let f : DumpingFacts :=
      { location := fun l => if l = .riversAndLakes then .undetermined else .negated
        action := fun a => if a = .dump then .established else .negated
        substance := fun o => if o = .solidWaste then .undetermined else .negated }
    dumpingProhibition.expected f = .undetermined := by
  simp [dumpingProhibition, dumpingProhibitionStatus, dumpLocationAny, dumpActionAny,
    dumpObjectAny, dumpLocations, dumpActions, dumpObjects, FactStatus.or, FactStatus.and]

-- 固定源锚点，防止条文号在重构或生成时错移。
example :
    [art150, art151, art152, art157, art162p1, art162p2, art163, art164p1, art164p2].map
      (fun src => (src.provision.article, src.provision.paragraph)) =
    [(150, "1"), (151, "1"), (152, "1"), (157, "1"), (162, "1"), (162, "2"),
      (163, "1"), (164, "1"), (164, "2")] := by decide

end CnLaw.Semantics.Ecology.EcologicalCode.PollutionControlGeneral
