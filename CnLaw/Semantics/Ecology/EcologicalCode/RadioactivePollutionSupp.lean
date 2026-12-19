import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国生态环境法典》放射性污染防治补充规则（第 603–641 条未覆盖条款）

2026 年通过，2026-08-15 施行。语料锚点：
`lexifina/china-law@8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f`
`_verify_new/src/0603.md` 至 `0641.md`（放射性污染防治分编第 600–643 条中未被
既有 `RadioactivePollution` 专题覆盖的条款）。

本模块补充既有 `RadioactivePollution` 专题已覆盖的第 606、610、618、623、625、639、
642、643 条之外的实体义务与公权力职责。选取第 603、608、609、611、613、615、616、
617、619、621、624、626、627、628、629、631、632、633、634、635、636、637、638、
640、641 条中的可判定规则；纯原则、制度建设、纯授权、定义、程序协调或未设具体行为
要件的条款不编码为私人禁止或个别义务，并在映射文档逐条列明。

所有事实以 `FactStatus` 三值表示；未核定事实不推定为成立，也不推定为违法。各模型仅
判断本条直接触发的义务、禁令、违反状态或公权力职责，不判断行政管辖、裁量处罚、其他
法律责任或行政许可效力；条文中的技术标准、目录、规划、资质条件、审批结果、事故认定
与具体办法均由外部证据核定，本模块不自行设定数值阈值，也不将“等”封闭为列举。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.RadioactivePollutionSupp
open CnLaw CnLaw.Organization

/-! ## 三值逻辑辅助恒等式（非法律判断） -/

@[legal_auxiliary "三值逻辑恒等式：否定成立当且仅当原命题否定"]
private theorem fs_not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by cases a <;> decide

@[legal_auxiliary "三值逻辑恒等式：否定为否定当且仅当原命题成立"]
private theorem fs_not_eq_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by cases a <;> decide

@[legal_auxiliary "三值逻辑恒等式：析取成立当且仅当任一析取项成立"]
private theorem fs_or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑恒等式：合取为否定当且仅当任一合取项否定"]
private theorem fs_and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑恒等式：合取否定结果的化简"]
private theorem fs_and_negated_right (a : FactStatus) :
    a.and .negated = .negated := by cases a <;> rfl

@[legal_auxiliary "三值逻辑恒等式：合取否定结果的化简"]
private theorem fs_and_negated_left (b : FactStatus) :
    FactStatus.and .negated b = .negated := by cases b <;> rfl

@[legal_auxiliary "三值逻辑恒等式：析取成立的吸收律"]
private theorem fs_or_established_right (a : FactStatus) :
    a.or .established = .established := by cases a <;> rfl

@[legal_auxiliary "三值逻辑恒等式：析取成立的吸收律"]
private theorem fs_or_established_left (b : FactStatus) :
    FactStatus.or .established b = .established := by cases b <;> rfl

@[legal_auxiliary "三值逻辑恒等式：析取否定项的化简"]
private theorem fs_or_negated_left (b : FactStatus) :
    FactStatus.or .negated b = b := by cases b <;> rfl

@[legal_auxiliary "三值逻辑恒等式：析取否定项的化简"]
private theorem fs_or_negated_right (a : FactStatus) :
    a.or .negated = a := by cases a <;> rfl

@[legal_auxiliary "三值逻辑恒等式：合取成立项的化简"]
private theorem fs_established_and (a : FactStatus) :
    FactStatus.and .established a = a := FactStatus.established_and a

@[legal_auxiliary "三值逻辑恒等式：合取成立项的化简"]
private theorem fs_and_established (a : FactStatus) :
    a.and .established = a := FactStatus.and_established a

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

@[legal_auxiliary "三值合取成立条件的展开与重排"]
private theorem fs_and5_established_iff (a b c d e : FactStatus) :
    ((((a.and b).and c).and d).and e) = .established ↔
      a = .established ∧ b = .established ∧ c = .established ∧
        d = .established ∧ e = .established := by
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff]
  constructor
  · rintro ⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩; exact ⟨ha, hb, hc, hd, he⟩
  · rintro ⟨ha, hb, hc, hd, he⟩; exact ⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩

@[legal_auxiliary "三值合取成立条件的展开与重排"]
private theorem fs_and6_established_iff (a b c d e f : FactStatus) :
    (((((a.and b).and c).and d).and e).and f) = .established ↔
      a = .established ∧ b = .established ∧ c = .established ∧
        d = .established ∧ e = .established ∧ f = .established := by
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_established_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩, hf⟩; exact ⟨ha, hb, hc, hd, he, hf⟩
  · rintro ⟨ha, hb, hc, hd, he, hf⟩; exact ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩, hf⟩

@[legal_auxiliary "三值合取成立条件的展开与重排"]
private theorem fs_and7_established_iff (a b c d e f g : FactStatus) :
    ((((((a.and b).and c).and d).and e).and f).and g) = .established ↔
      a = .established ∧ b = .established ∧ c = .established ∧
        d = .established ∧ e = .established ∧ f = .established ∧ g = .established := by
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩, hf⟩, hg⟩
    exact ⟨ha, hb, hc, hd, he, hf, hg⟩
  · rintro ⟨ha, hb, hc, hd, he, hf, hg⟩
    exact ⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩, hf⟩, hg⟩

@[legal_auxiliary "三值合取左项不成立时，合取结果亦不成立"]
private theorem fs_and_ne_established (a b : FactStatus) (h : a ≠ .established) :
    a.and b ≠ .established := by
  cases a <;> cases b <;> simp_all [FactStatus.and]

/-! ## 第 603 条：放射性污染防治的一般预防义务与放射性物品活动合规 -/

@[legal_source] def art603p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 603, "1"⟩
  quotation := "核设施营运单位，核技术利用单位和其他生产经营者，铀（钍）矿和伴生放射性矿开发利用单位，专门从事放射性废物贮存、处理、处置的单位应当采取有效措施，防止、减少放射性污染，依法对其造成的放射性污染承担责任。"

@[legal_model] structure GeneralPreventionFacts where
  /-- 属于核设施营运单位。 -/
  nuclearFacilityOperator : FactStatus
  /-- 属于核技术利用单位和其他生产经营者。 -/
  nuclearTechUseUnitOrBusiness : FactStatus
  /-- 属于铀（钍）矿和伴生放射性矿开发利用单位。 -/
  uraniumOrAssociatedMineUnit : FactStatus
  /-- 属于专门从事放射性废物贮存、处理、处置的单位。 -/
  specializedWasteOperator : FactStatus
  /-- 已采取有效措施防止、减少放射性污染。 -/
  tookEffectiveMeasures : FactStatus

@[legal_auxiliary "三值事实组合：第603条第1款四类 Prevention 义务主体"]
def generalPreventionSubject (f : GeneralPreventionFacts) : FactStatus :=
  (((f.nuclearFacilityOperator.or f.nuclearTechUseUnitOrBusiness).or
    f.uraniumOrAssociatedMineUnit).or f.specializedWasteOperator)

@[legal_auxiliary "三值事实组合：第603条第1款未采取有效措施"]
def generalPreventionBreach (f : GeneralPreventionFacts) : FactStatus :=
  (generalPreventionSubject f).and f.tookEffectiveMeasures.not

@[legal_model] def generalPrevention :
    LegalModel (GeneralPreventionFacts → FactStatus) :=
  ⟨{ source := art603p1
     methods := [.literal]
     conclusion := "核设施营运单位、核技术利用单位和其他生产经营者、铀（钍）矿和伴生放射性矿开发利用单位、专门从事放射性废物贮存、处理、处置的单位，应采取有效措施防止、减少放射性污染；属于任一主体而未采取有效措施构成本款义务的违反状态。"
     scopeNote := "本模型仅判断第1款前列四类义务主体应采取有效措施的违反状态；“防止、减少”的充分性与“有效措施”由外部证据核定。第1款后句“依法对其造成的放射性污染承担责任”属于责任承担与赔偿分配，不由本模型代替判断；第2款另有独立模型。"
     assumptions := ["是否属于四类主体之一、是否采取有效措施由外部证据核定；同一主体同时符合多类时按析取处理。"]
     externalFacts := ["主体是否属于核设施营运单位、核技术利用单位和其他生产经营者、铀（钍）矿和伴生放射性矿开发利用单位或专门从事放射性废物贮存、处理、处置的单位；是否采取有效措施防止、减少放射性污染。"] },
   generalPreventionBreach⟩

theorem general_prevention_breach_iff (f : GeneralPreventionFacts) :
    generalPrevention.expected f = .established ↔
      (f.nuclearFacilityOperator = .established ∨
        f.nuclearTechUseUnitOrBusiness = .established ∨
        f.uraniumOrAssociatedMineUnit = .established ∨
        f.specializedWasteOperator = .established) ∧
      f.tookEffectiveMeasures = .negated := by
  change generalPreventionBreach f = .established ↔ _
  unfold generalPreventionBreach generalPreventionSubject
  simp only [FactStatus.and_eq_established_iff, fs_not_eq_established_iff,
    fs_or_eq_established_iff]
  grind

/-- 有效措施是否采取未核定时，不得推定违反成立。 -/
theorem general_prevention_unknown_measures (f : GeneralPreventionFacts)
    (hs : f.nuclearFacilityOperator = .established)
    (hm : f.tookEffectiveMeasures = .undetermined) :
    generalPrevention.expected f = .undetermined := by
  change generalPreventionBreach f = .undetermined
  unfold generalPreventionBreach generalPreventionSubject
  rw [hs, hm]
  simp [FactStatus.or, FactStatus.and, FactStatus.not]

/-- 已采取有效措施时，本款违反不成立。 -/
theorem general_prevention_compliant (f : GeneralPreventionFacts)
    (hs : f.nuclearFacilityOperator = .established)
    (hm : f.tookEffectiveMeasures = .established) :
    generalPrevention.expected f = .negated := by
  change generalPreventionBreach f = .negated
  unfold generalPreventionBreach generalPreventionSubject
  rw [hs, hm]
  simp [FactStatus.or, FactStatus.and, FactStatus.not]

/-- 不属于四类主体之一时，本款义务不触发。 -/
theorem general_prevention_non_subject_no_breach (f : GeneralPreventionFacts)
    (h1 : f.nuclearFacilityOperator = .negated)
    (h2 : f.nuclearTechUseUnitOrBusiness = .negated)
    (h3 : f.uraniumOrAssociatedMineUnit = .negated)
    (h4 : f.specializedWasteOperator = .negated) :
    generalPrevention.expected f = .negated := by
  change generalPreventionBreach f = .negated
  unfold generalPreventionBreach generalPreventionSubject
  rw [h1, h2, h3, h4]
  simp [FactStatus.or, FactStatus.and, FactStatus.not]

@[legal_source] def art603p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 603, "2"⟩
  quotation := "生产、贮存、运输、销售、使用、处置含有放射性物质的物品，应当遵守国家规定，防止污染环境。"

@[legal_model] structure RadioactiveItemActivityFacts where
  produces : FactStatus
  stores : FactStatus
  transports : FactStatus
  sells : FactStatus
  uses : FactStatus
  disposes : FactStatus
  /-- 从事上述活动时遵守国家规定并防止污染环境。 -/
  compliesWithStateRules : FactStatus

@[legal_auxiliary "三值事实组合：第603条第2款六类含有放射性物质的物品活动"]
def radioactiveItemActivity (f : RadioactiveItemActivityFacts) : FactStatus :=
  (((((f.produces.or f.stores).or f.transports).or f.sells).or f.uses).or f.disposes)

@[legal_auxiliary "三值事实组合：第603条第2款未遵守国家规定"]
def radioactiveItemActivityBreach (f : RadioactiveItemActivityFacts) : FactStatus :=
  (radioactiveItemActivity f).and f.compliesWithStateRules.not

@[legal_model] def radioactiveItemActivityModel :
    LegalModel (RadioactiveItemActivityFacts → FactStatus) :=
  ⟨{ source := art603p2
     methods := [.literal]
     conclusion := "生产、贮存、运输、销售、使用、处置含有放射性物质的物品，应遵守国家规定、防止污染环境；从事六类活动之一而未遵守国家规定构成本款义务的违反状态。"
     scopeNote := "六类活动为原文明列行为，任一成立即进入本款义务范围；“遵守国家规定，防止污染环境”作为整体合规要件由外部证据核定，不自行列出技术标准，也不将未从事六类活动者纳入本款。"
     assumptions := ["是否从事生产、贮存、运输、销售、使用、处置活动之一、是否遵守国家规定防止污染环境分别由外部证据核定。"]
     externalFacts := ["是否从事生产、贮存、运输、销售、使用或处置含有放射性物质的物品；是否遵守国家规定并防止污染环境。"] },
   radioactiveItemActivityBreach⟩

theorem radioactive_item_activity_breach_iff (f : RadioactiveItemActivityFacts) :
    radioactiveItemActivityModel.expected f = .established ↔
      (f.produces = .established ∨ f.stores = .established ∨
        f.transports = .established ∨ f.sells = .established ∨
        f.uses = .established ∨ f.disposes = .established) ∧
      f.compliesWithStateRules = .negated := by
  change radioactiveItemActivityBreach f = .established ↔ _
  unfold radioactiveItemActivityBreach radioactiveItemActivity
  simp only [FactStatus.and_eq_established_iff, fs_not_eq_established_iff,
    fs_or_eq_established_iff]
  grind

/-- 是否遵守国家规定未核定时，不得推定违反成立。 -/
theorem radioactive_item_activity_unknown_rules (f : RadioactiveItemActivityFacts)
    (ha : f.produces = .established)
    (hc : f.compliesWithStateRules = .undetermined) :
    radioactiveItemActivityModel.expected f = .undetermined := by
  change radioactiveItemActivityBreach f = .undetermined
  unfold radioactiveItemActivityBreach radioactiveItemActivity
  rw [ha, hc]
  simp [FactStatus.or, FactStatus.and, FactStatus.not]

/-- 已遵守国家规定防止污染环境时，本款违反不成立。 -/
theorem radioactive_item_activity_compliant (f : RadioactiveItemActivityFacts)
    (ha : f.produces = .established)
    (hc : f.compliesWithStateRules = .established) :
    radioactiveItemActivityModel.expected f = .negated := by
  change radioactiveItemActivityBreach f = .negated
  unfold radioactiveItemActivityBreach radioactiveItemActivity
  rw [ha, hc]
  simp [FactStatus.or, FactStatus.and, FactStatus.not]

/-- 未从事六类活动之一时，本款义务不触发。 -/
theorem radioactive_item_activity_non_activity_no_breach
    (f : RadioactiveItemActivityFacts)
    (h1 : f.produces = .negated) (h2 : f.stores = .negated)
    (h3 : f.transports = .negated) (h4 : f.sells = .negated)
    (h5 : f.uses = .negated) (h6 : f.disposes = .negated) :
    radioactiveItemActivityModel.expected f = .negated := by
  change radioactiveItemActivityBreach f = .negated
  unfold radioactiveItemActivityBreach radioactiveItemActivity
  rw [h1, h2, h3, h4, h5, h6]
  simp [FactStatus.or, FactStatus.and, FactStatus.not]

/-! ## 第 608 条：安全与防护措施、工作人员培训 -/

@[legal_source] def art608p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 608, "1"⟩
  quotation := "核设施营运单位，核技术利用单位和其他生产经营者，铀（钍）矿和伴生放射性矿开发利用单位，专门从事放射性废物贮存、处理、处置的单位应当采取安全与防护措施，预防发生可能导致放射性污染的各类事故，避免放射性污染危害。"

@[legal_model] structure SafetyProtectionFacts where
  nuclearFacilityOperator : FactStatus
  nuclearTechUseUnitOrBusiness : FactStatus
  uraniumOrAssociatedMineUnit : FactStatus
  specializedWasteOperator : FactStatus
  /-- 已采取安全与防护措施，预防可能导致放射性污染的事故并避免污染危害。 -/
  tookSafetyAndProtectionMeasures : FactStatus

@[legal_auxiliary "三值事实组合：第608条第1款四类义务主体"]
def safetyProtectionSubject (f : SafetyProtectionFacts) : FactStatus :=
  (((f.nuclearFacilityOperator.or f.nuclearTechUseUnitOrBusiness).or
    f.uraniumOrAssociatedMineUnit).or f.specializedWasteOperator)

@[legal_auxiliary "三值事实组合：第608条第1款未采取安全与防护措施"]
def safetyProtectionBreach (f : SafetyProtectionFacts) : FactStatus :=
  (safetyProtectionSubject f).and f.tookSafetyAndProtectionMeasures.not

@[legal_model] def safetyProtectionPrevention :
    LegalModel (SafetyProtectionFacts → FactStatus) :=
  ⟨{ source := art608p1
     methods := [.literal]
     conclusion := "四类主体应采取安全与防护措施，预防可能导致放射性污染的各类事故并避免放射性污染危害；属于任一主体而未采取该等措施构成本款义务的违反状态。"
     scopeNote := "仅判断第1款安全与防护措施的采取义务及违反状态；措施是否足以预防事故、避免危害由外部证据核定，不将“未发生事故”单独作为义务成立的替代条件。"
     assumptions := ["主体类别与是否采取安全与防护措施分别由外部证据核定。"]
     externalFacts := ["是否属于四类主体之一；是否采取安全与防护措施预防事故、避免放射性污染危害。"] },
   safetyProtectionBreach⟩

theorem safety_protection_breach_iff (f : SafetyProtectionFacts) :
    safetyProtectionPrevention.expected f = .established ↔
      (f.nuclearFacilityOperator = .established ∨
        f.nuclearTechUseUnitOrBusiness = .established ∨
        f.uraniumOrAssociatedMineUnit = .established ∨
        f.specializedWasteOperator = .established) ∧
      f.tookSafetyAndProtectionMeasures = .negated := by
  change safetyProtectionBreach f = .established ↔ _
  unfold safetyProtectionBreach safetyProtectionSubject
  simp only [FactStatus.and_eq_established_iff, fs_not_eq_established_iff,
    fs_or_eq_established_iff]
  grind

/-- 安全与防护措施是否采取未核定时，不得推定违反成立。 -/
theorem safety_protection_unknown_measures (f : SafetyProtectionFacts)
    (hs : f.nuclearFacilityOperator = .established)
    (hm : f.tookSafetyAndProtectionMeasures = .undetermined) :
    safetyProtectionPrevention.expected f = .undetermined := by
  change safetyProtectionBreach f = .undetermined
  unfold safetyProtectionBreach safetyProtectionSubject
  rw [hs, hm]
  simp [FactStatus.or, FactStatus.and, FactStatus.not]

/-- 已采取安全与防护措施时，本款违反不成立。 -/
theorem safety_protection_compliant (f : SafetyProtectionFacts)
    (hs : f.nuclearFacilityOperator = .established)
    (hm : f.tookSafetyAndProtectionMeasures = .established) :
    safetyProtectionPrevention.expected f = .negated := by
  change safetyProtectionBreach f = .negated
  unfold safetyProtectionBreach safetyProtectionSubject
  rw [hs, hm]
  simp [FactStatus.or, FactStatus.and, FactStatus.not]

/-- 不属于四类主体之一时，本款义务不触发。 -/
theorem safety_protection_non_subject_no_breach (f : SafetyProtectionFacts)
    (h1 : f.nuclearFacilityOperator = .negated)
    (h2 : f.nuclearTechUseUnitOrBusiness = .negated)
    (h3 : f.uraniumOrAssociatedMineUnit = .negated)
    (h4 : f.specializedWasteOperator = .negated) :
    safetyProtectionPrevention.expected f = .negated := by
  change safetyProtectionBreach f = .negated
  unfold safetyProtectionBreach safetyProtectionSubject
  rw [h1, h2, h3, h4]
  simp [FactStatus.or, FactStatus.and, FactStatus.not]

@[legal_source] def art608p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 608, "2"⟩
  quotation := "核设施营运单位，核技术利用单位和其他生产经营者，铀（钍）矿和伴生放射性矿开发利用单位，专门从事放射性废物贮存、处理、处置的单位应当对其工作人员进行放射性安全教育、培训，采取有效的防护安全措施。"

@[legal_model] structure WorkerSafetyTrainingFacts where
  nuclearFacilityOperator : FactStatus
  nuclearTechUseUnitOrBusiness : FactStatus
  uraniumOrAssociatedMineUnit : FactStatus
  specializedWasteOperator : FactStatus
  /-- 已对工作人员进行放射性安全教育、培训。 -/
  conductedSafetyEducationTraining : FactStatus
  /-- 已采取有效的防护安全措施。 -/
  tookEffectiveProtectiveSafetyMeasures : FactStatus

@[legal_auxiliary "三值事实组合：第608条第2款四类义务主体"]
def workerSafetySubject (f : WorkerSafetyTrainingFacts) : FactStatus :=
  (((f.nuclearFacilityOperator.or f.nuclearTechUseUnitOrBusiness).or
    f.uraniumOrAssociatedMineUnit).or f.specializedWasteOperator)

@[legal_auxiliary "三值事实组合：第608条第2款培训与防护安全措施合规要件"]
def workerSafetyCompliance (f : WorkerSafetyTrainingFacts) : FactStatus :=
  f.conductedSafetyEducationTraining.and f.tookEffectiveProtectiveSafetyMeasures

@[legal_auxiliary "三值事实组合：第608条第2款未完成培训或有效防护措施"]
def workerSafetyBreach (f : WorkerSafetyTrainingFacts) : FactStatus :=
  (workerSafetySubject f).and (workerSafetyCompliance f).not

@[legal_model] def workerSafetyTraining :
    LegalModel (WorkerSafetyTrainingFacts → FactStatus) :=
  ⟨{ source := art608p2
     methods := [.literal]
     conclusion := "四类主体应对其工作人员进行放射性安全教育、培训，并采取有效的防护安全措施；属于任一主体而未完成培训或未采取有效防护安全措施，构成本款义务的违反状态。"
     scopeNote := "两项义务分别作为合规要件，任一未满足即违反；教育培训内容、对象范围与防护措施有效性由外部证据核定。"
     assumptions := ["主体类别、是否进行培训、是否采取有效防护安全措施分别由外部证据核定。"]
     externalFacts := ["是否属于四类主体之一；是否对工作人员进行放射性安全教育、培训；是否采取有效的防护安全措施。"] },
   workerSafetyBreach⟩

theorem worker_safety_training_breach_iff (f : WorkerSafetyTrainingFacts) :
    workerSafetyTraining.expected f = .established ↔
      (f.nuclearFacilityOperator = .established ∨
        f.nuclearTechUseUnitOrBusiness = .established ∨
        f.uraniumOrAssociatedMineUnit = .established ∨
        f.specializedWasteOperator = .established) ∧
      (f.conductedSafetyEducationTraining = .negated ∨
        f.tookEffectiveProtectiveSafetyMeasures = .negated) := by
  change workerSafetyBreach f = .established ↔ _
  unfold workerSafetyBreach workerSafetySubject workerSafetyCompliance
  simp only [FactStatus.and_eq_established_iff, fs_not_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff]
  grind

/-- 培训情况未核定时，不得推定违反成立。 -/
theorem worker_safety_training_unknown_training (f : WorkerSafetyTrainingFacts)
    (hs : f.nuclearFacilityOperator = .established)
    (ht : f.conductedSafetyEducationTraining = .undetermined)
    (hp : f.tookEffectiveProtectiveSafetyMeasures = .established) :
    workerSafetyTraining.expected f = .undetermined := by
  change workerSafetyBreach f = .undetermined
  unfold workerSafetyBreach workerSafetySubject workerSafetyCompliance
  rw [hs, ht, hp]
  simp [FactStatus.or, FactStatus.and, FactStatus.not]

/-- 已进行培训并采取有效防护措施时，本款违反不成立。 -/
theorem worker_safety_training_compliant (f : WorkerSafetyTrainingFacts)
    (hs : f.nuclearFacilityOperator = .established)
    (ht : f.conductedSafetyEducationTraining = .established)
    (hp : f.tookEffectiveProtectiveSafetyMeasures = .established) :
    workerSafetyTraining.expected f = .negated := by
  change workerSafetyBreach f = .negated
  unfold workerSafetyBreach workerSafetySubject workerSafetyCompliance
  rw [hs, ht, hp]
  simp [FactStatus.or, FactStatus.and, FactStatus.not]

/-! ## 第 609 条：放射性物质运输污染防治措施 -/

@[legal_source] def art609p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 609, "1"⟩
  quotation := "运输放射性物质应当采取有效措施，防止放射性污染。具体办法由国务院制定。"

@[legal_model] structure RadioactiveTransportFacts where
  /-- 从事放射性物质运输活动。 -/
  transportsRadioactiveMaterial : FactStatus
  /-- 已采取有效措施防止放射性污染。 -/
  tookEffectiveMeasures : FactStatus

@[legal_auxiliary "三值事实组合：第609条运输放射性物质未采取有效措施"]
def radioactiveTransportBreach (f : RadioactiveTransportFacts) : FactStatus :=
  f.transportsRadioactiveMaterial.and f.tookEffectiveMeasures.not

@[legal_model] def radioactiveTransport :
    LegalModel (RadioactiveTransportFacts → FactStatus) :=
  ⟨{ source := art609p1
     methods := [.literal]
     conclusion := "运输放射性物质应采取有效措施防止放射性污染；从事运输而未采取有效措施构成本条义务的违反状态。"
     scopeNote := "仅判断第1句运输者采取有效措施的义务；具体运输办法由国务院制定，本模型不自行设定包装、剂量、路线或许可要求。未从事运输者不落入本句义务。"
     assumptions := ["是否运输放射性物质、是否采取有效措施分别由外部证据核定。"]
     externalFacts := ["是否从事放射性物质运输；是否采取有效措施防止放射性污染；国务院具体办法的适用内容。"] },
   radioactiveTransportBreach⟩

theorem radioactive_transport_breach_iff (f : RadioactiveTransportFacts) :
    radioactiveTransport.expected f = .established ↔
      f.transportsRadioactiveMaterial = .established ∧
      f.tookEffectiveMeasures = .negated := by
  change radioactiveTransportBreach f = .established ↔ _
  unfold radioactiveTransportBreach
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff]

/-- 是否采取有效措施未核定时，不得推定违反成立。 -/
theorem radioactive_transport_unknown_measures (f : RadioactiveTransportFacts)
    (ht : f.transportsRadioactiveMaterial = .established)
    (hm : f.tookEffectiveMeasures = .undetermined) :
    radioactiveTransport.expected f = .undetermined := by
  change radioactiveTransportBreach f = .undetermined
  unfold radioactiveTransportBreach
  rw [ht, hm]
  rfl

/-- 已采取有效措施时，本条违反不成立。 -/
theorem radioactive_transport_compliant (f : RadioactiveTransportFacts)
    (ht : f.transportsRadioactiveMaterial = .established)
    (hm : f.tookEffectiveMeasures = .established) :
    radioactiveTransport.expected f = .negated := by
  change radioactiveTransportBreach f = .negated
  unfold radioactiveTransportBreach
  rw [ht, hm]
  rfl

/-- 未从事放射性物质运输时，本句义务不触发。 -/
theorem radioactive_transport_non_transport_no_breach
    (f : RadioactiveTransportFacts)
    (ht : f.transportsRadioactiveMaterial = .negated) :
    radioactiveTransport.expected f = .negated := by
  change radioactiveTransportBreach f = .negated
  unfold radioactiveTransportBreach
  rw [ht]
  rfl

/-! ## 第 611 条：放射性污染监测机构资质条件、审查与许可范围 -/

@[legal_source] def art611p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 611, "2"⟩
  quotation := "从事放射性污染监测工作的机构，应当具备下列条件，经国务院生态环境主管部门依法审查合格，取得资质证书后，方可在资质许可范围内从事放射性污染监测工作：\n（一）有法人资格；\n（二）有与所开展监测工作相匹配的专业技术人员；\n（三）有满足相关标准规范要求的工作场所、实验条件、设施、设备；\n（四）有健全的质量管理体系。"

@[legal_model] structure MonitoringInstitutionFacts where
  /-- 从事放射性污染监测工作。 -/
  conductsRadioactivePollutionMonitoring : FactStatus
  /-- 具备法人资格（第二款第一项）。 -/
  hasLegalPersonStatus : FactStatus
  /-- 有与所开展监测工作相匹配的专业技术人员（第二款第二项）。 -/
  hasMatchingProfessionalStaff : FactStatus
  /-- 工作场所、实验条件、设施、设备满足相关标准规范要求（第二款第三项）。 -/
  hasCompliantWorkplaceAndFacilities : FactStatus
  /-- 有健全的质量管理体系（第二款第四项）。 -/
  hasSoundQualityManagementSystem : FactStatus
  /-- 经国务院生态环境主管部门依法审查合格。 -/
  passedDepartmentReview : FactStatus
  /-- 取得资质证书。 -/
  obtainedQualificationCertificate : FactStatus
  /-- 在资质许可范围内从事监测工作。 -/
  operatesWithinQualifiedScope : FactStatus

@[legal_auxiliary "三值事实组合：第611条第2款四项条件、审查合格、资质证书与许可范围"]
def monitoringInstitutionCompliance (f : MonitoringInstitutionFacts) : FactStatus :=
  ((((((f.hasLegalPersonStatus.and f.hasMatchingProfessionalStaff).and
      f.hasCompliantWorkplaceAndFacilities).and f.hasSoundQualityManagementSystem).and
      f.passedDepartmentReview).and f.obtainedQualificationCertificate).and
    f.operatesWithinQualifiedScope)

@[legal_auxiliary "三值事实组合：第611条第2款无资质、条件欠缺或超范围从事监测"]
def monitoringInstitutionBreach (f : MonitoringInstitutionFacts) : FactStatus :=
  f.conductsRadioactivePollutionMonitoring.and (monitoringInstitutionCompliance f).not

@[legal_model] def monitoringInstitutionQualification :
    LegalModel (MonitoringInstitutionFacts → FactStatus) :=
  ⟨{ source := art611p2
     methods := [.literal, .systematic]
     conclusion := "从事放射性污染监测工作的机构应同时具备法人资格、匹配专业技术人员、达标场所实验条件设施设备、健全质量管理体系四项条件，经国务院生态环境主管部门审查合格并取得资质证书后，方可在资质许可范围内从事监测工作；从事监测而不满足任一条件、未经审查合格、未取得证书或超出许可范围，构成本款义务的违反状态。"
     scopeNote := "第1款国家对专业人员实行资格管理、对监测机构实行资质管理属制度性规定，未另行编码为私人义务。本款条件、审查合格、资质证书与许可范围均为原文明列要件；各条件的具体标准、审查程序与许可范围由外部规范及证书核定。"
     assumptions := ["是否从事监测、四项条件是否具备、是否审查合格、是否取得资质证书、是否在许可范围内分别由外部证据核定。"]
     externalFacts := ["是否从事放射性污染监测工作；四项法定条件是否具备；国务院生态环境主管部门审查是否合格；是否取得资质证书；实际监测是否在资质许可范围内。"] },
   monitoringInstitutionBreach⟩

theorem monitoring_institution_breach_iff (f : MonitoringInstitutionFacts) :
    monitoringInstitutionQualification.expected f = .established ↔
      f.conductsRadioactivePollutionMonitoring = .established ∧
        (f.hasLegalPersonStatus = .negated ∨
          f.hasMatchingProfessionalStaff = .negated ∨
          f.hasCompliantWorkplaceAndFacilities = .negated ∨
          f.hasSoundQualityManagementSystem = .negated ∨
          f.passedDepartmentReview = .negated ∨
          f.obtainedQualificationCertificate = .negated ∨
          f.operatesWithinQualifiedScope = .negated) := by
  change monitoringInstitutionBreach f = .established ↔ _
  unfold monitoringInstitutionBreach monitoringInstitutionCompliance
  simp only [FactStatus.and_eq_established_iff, fs_not_eq_established_iff,
    fs_and_eq_negated_iff]
  grind

/-- 超出资质许可范围从事监测，即使其余要件具备，也构成本款违反。 -/
theorem monitoring_institution_out_of_scope_breach (f : MonitoringInstitutionFacts)
    (hc : f.conductsRadioactivePollutionMonitoring = .established)
    (h1 : f.hasLegalPersonStatus = .established)
    (h2 : f.hasMatchingProfessionalStaff = .established)
    (h3 : f.hasCompliantWorkplaceAndFacilities = .established)
    (h4 : f.hasSoundQualityManagementSystem = .established)
    (h5 : f.passedDepartmentReview = .established)
    (h6 : f.obtainedQualificationCertificate = .established)
    (h7 : f.operatesWithinQualifiedScope = .negated) :
    monitoringInstitutionQualification.expected f = .established := by
  change monitoringInstitutionBreach f = .established
  unfold monitoringInstitutionBreach monitoringInstitutionCompliance
  rw [hc, h1, h2, h3, h4, h5, h6, h7]
  simp [FactStatus.and, FactStatus.not]

/-- 某一法定条件未核定时，不得推定违反成立。 -/
theorem monitoring_institution_unknown_condition_open
    (f : MonitoringInstitutionFacts)
    (hc : f.conductsRadioactivePollutionMonitoring = .established)
    (h1 : f.hasLegalPersonStatus = .established)
    (h2 : f.hasMatchingProfessionalStaff = .undetermined)
    (h3 : f.hasCompliantWorkplaceAndFacilities = .established)
    (h4 : f.hasSoundQualityManagementSystem = .established)
    (h5 : f.passedDepartmentReview = .established)
    (h6 : f.obtainedQualificationCertificate = .established)
    (h7 : f.operatesWithinQualifiedScope = .established) :
    monitoringInstitutionQualification.expected f = .undetermined := by
  change monitoringInstitutionBreach f = .undetermined
  unfold monitoringInstitutionBreach monitoringInstitutionCompliance
  rw [hc, h1, h2, h3, h4, h5, h6, h7]
  simp [FactStatus.and, FactStatus.not]

/-- 已具备全部条件并持证在许可范围内监测时，本款违反不成立。 -/
theorem monitoring_institution_qualified_compliant (f : MonitoringInstitutionFacts)
    (hc : f.conductsRadioactivePollutionMonitoring = .established)
    (h1 : f.hasLegalPersonStatus = .established)
    (h2 : f.hasMatchingProfessionalStaff = .established)
    (h3 : f.hasCompliantWorkplaceAndFacilities = .established)
    (h4 : f.hasSoundQualityManagementSystem = .established)
    (h5 : f.passedDepartmentReview = .established)
    (h6 : f.obtainedQualificationCertificate = .established)
    (h7 : f.operatesWithinQualifiedScope = .established) :
    monitoringInstitutionQualification.expected f = .negated := by
  change monitoringInstitutionBreach f = .negated
  unfold monitoringInstitutionBreach monitoringInstitutionCompliance
  rw [hc, h1, h2, h3, h4, h5, h6, h7]
  simp [FactStatus.and, FactStatus.not]

/-- 未从事放射性污染监测工作时，本款资质义务不触发。 -/
theorem monitoring_institution_non_monitoring_no_breach
    (f : MonitoringInstitutionFacts)
    (hc : f.conductsRadioactivePollutionMonitoring = .negated) :
    monitoringInstitutionQualification.expected f = .negated := by
  change monitoringInstitutionBreach f = .negated
  unfold monitoringInstitutionBreach monitoringInstitutionCompliance
  rw [hc]
  exact fs_and_negated_left _

/-! ## 第 613 条：聚变装置（设施）建造的生态环境影响评价 -/

@[legal_source] def art613p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 613, "1"⟩
  quotation := "国家建立符合受控热核聚变特点、促进核聚变应用的放射性污染防治制度，对聚变燃料、聚变装置（设施）放射性污染防治实行分级分类管理。聚变装置（设施）建造等应当依法进行生态环境影响评价。"

@[legal_model] structure FusionFacilityEIAFacts where
  /-- 从事聚变装置（设施）建造等活动。 -/
  constructsFusionDeviceOrFacility : FactStatus
  /-- 已依法开展生态环境影响评价。 -/
  conductedEIA : FactStatus

@[legal_auxiliary "三值事实组合：第613条聚变装置（设施）建造未依法进行生态环境影响评价"]
def fusionFacilityEIABreach (f : FusionFacilityEIAFacts) : FactStatus :=
  f.constructsFusionDeviceOrFacility.and f.conductedEIA.not

@[legal_model] def fusionFacilityEIA :
    LegalModel (FusionFacilityEIAFacts → FactStatus) :=
  ⟨{ source := art613p1
     methods := [.literal, .systematic]
     conclusion := "聚变装置（设施）建造等应依法进行生态环境影响评价；从事建造等行为而未依法开展评价构成本句义务的违反状态。"
     scopeNote := "第1句国家建立聚变放射性污染防治制度、实行分级分类管理属制度与管理体制规定，未编码为个别私人义务。本模型仅判断第2句建造等活动的生态环境影响评价义务，不自行确定评价类别、审批机关或分级分类规则；“依法”的具体程序由外部规范核定。"
     assumptions := ["是否从事聚变装置（设施）建造等活动、是否依法进行生态环境影响评价分别由外部证据核定。"]
     externalFacts := ["是否属于聚变装置（设施）建造等活动；是否依法开展生态环境影响评价及评价类别。"] },
   fusionFacilityEIABreach⟩

theorem fusion_facility_eia_breach_iff (f : FusionFacilityEIAFacts) :
    fusionFacilityEIA.expected f = .established ↔
      f.constructsFusionDeviceOrFacility = .established ∧
      f.conductedEIA = .negated := by
  change fusionFacilityEIABreach f = .established ↔ _
  unfold fusionFacilityEIABreach
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff]

/-- 是否开展生态环境影响评价未核定时，不得推定违反成立。 -/
theorem fusion_facility_eia_unknown_open (f : FusionFacilityEIAFacts)
    (hc : f.constructsFusionDeviceOrFacility = .established)
    (he : f.conductedEIA = .undetermined) :
    fusionFacilityEIA.expected f = .undetermined := by
  change fusionFacilityEIABreach f = .undetermined
  unfold fusionFacilityEIABreach
  rw [hc, he]
  rfl

/-- 已依法开展生态环境影响评价时，本句违反不成立。 -/
theorem fusion_facility_eia_compliant (f : FusionFacilityEIAFacts)
    (hc : f.constructsFusionDeviceOrFacility = .established)
    (he : f.conductedEIA = .established) :
    fusionFacilityEIA.expected f = .negated := by
  change fusionFacilityEIABreach f = .negated
  unfold fusionFacilityEIABreach
  rw [hc, he]
  rfl

/-! ## 第 615 条：核设施选址、建造、运行、退役活动的安全许可申请 -/

@[legal_source] def art615p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 615, "1"⟩
  quotation := "核设施营运单位进行核设施选址、建造、运行、退役等活动，应当依法申请核设施安全许可。"

@[legal_model] structure NuclearFacilitySafetyLicenseFacts where
  /-- 主体为核设施营运单位。 -/
  nuclearFacilityOperator : FactStatus
  atSiteSelection : FactStatus
  atConstruction : FactStatus
  atOperation : FactStatus
  atDecommissioning : FactStatus
  /-- 已依法申请核设施安全许可。 -/
  appliedForSafetyLicense : FactStatus

@[legal_auxiliary "三值事实组合：第615条第1款四类核设施活动"]
def nuclearFacilityLicenseActivity (f : NuclearFacilitySafetyLicenseFacts) : FactStatus :=
  (((f.atSiteSelection.or f.atConstruction).or f.atOperation).or f.atDecommissioning)

@[legal_auxiliary "三值事实组合：第615条第1款营运单位从事核电设施活动但未申请安全许可"]
def nuclearFacilitySafetyLicenseBreach (f : NuclearFacilitySafetyLicenseFacts) : FactStatus :=
  ((f.nuclearFacilityOperator.and (nuclearFacilityLicenseActivity f)).and
    f.appliedForSafetyLicense.not)

@[legal_model] def nuclearFacilitySafetyLicense :
    LegalModel (NuclearFacilitySafetyLicenseFacts → FactStatus) :=
  ⟨{ source := art615p1
     methods := [.literal]
     conclusion := "核设施营运单位进行核设施选址、建造、运行、退役等活动，应依法申请核设施安全许可；营运单位从事四类活动之一而未申请安全许可，构成本款义务的违反状态。"
     scopeNote := "本模型仅判断第1款核设施营运单位申请安全许可的义务；第2款核设施定义属法定定义，未另行编码为行为规则。是否属于核设施、许可申请是否依法提出及许可决定由外部规范与证据核定；本模型不将“已申请”等同于“已获许可”。"
     assumptions := ["主体是否为核设施营运单位、是否处于选址建造运行退役活动之一、是否依法申请安全许可分别由外部证据核定。"]
     externalFacts := ["主体是否为核设施营运单位；是否从事选址、建造、运行或退役活动；是否依法提出核设施安全许可申请。"] },
   nuclearFacilitySafetyLicenseBreach⟩

theorem nuclear_facility_safety_license_breach_iff
    (f : NuclearFacilitySafetyLicenseFacts) :
    nuclearFacilitySafetyLicense.expected f = .established ↔
      f.nuclearFacilityOperator = .established ∧
      (f.atSiteSelection = .established ∨ f.atConstruction = .established ∨
        f.atOperation = .established ∨ f.atDecommissioning = .established) ∧
      f.appliedForSafetyLicense = .negated := by
  change nuclearFacilitySafetyLicenseBreach f = .established ↔ _
  unfold nuclearFacilitySafetyLicenseBreach nuclearFacilityLicenseActivity
  simp only [FactStatus.and_eq_established_iff, fs_not_eq_established_iff,
    fs_or_eq_established_iff]
  grind

/-- 是否申请安全许可未核定时，不得推定违反成立。 -/
theorem nuclear_facility_safety_license_unknown_open
    (f : NuclearFacilitySafetyLicenseFacts)
    (ho : f.nuclearFacilityOperator = .established)
    (hc : f.atConstruction = .established)
    (ha : f.appliedForSafetyLicense = .undetermined) :
    nuclearFacilitySafetyLicense.expected f = .undetermined := by
  change nuclearFacilitySafetyLicenseBreach f = .undetermined
  unfold nuclearFacilitySafetyLicenseBreach nuclearFacilityLicenseActivity
  rw [ho, hc, ha]
  simp only [fs_or_established_right, fs_or_established_left, fs_established_and,
    FactStatus.not]

/-- 已依法申请安全许可时，本款违反不成立。 -/
theorem nuclear_facility_safety_license_compliant
    (f : NuclearFacilitySafetyLicenseFacts)
    (ho : f.nuclearFacilityOperator = .established)
    (hc : f.atConstruction = .established)
    (ha : f.appliedForSafetyLicense = .established) :
    nuclearFacilitySafetyLicense.expected f = .negated := by
  change nuclearFacilitySafetyLicenseBreach f = .negated
  unfold nuclearFacilitySafetyLicenseBreach nuclearFacilityLicenseActivity
  rw [ho, hc, ha]
  simp only [fs_or_established_right, fs_or_established_left, fs_established_and,
    fs_and_negated_right, FactStatus.not]

/-- 非核设施营运单位不落入本款义务主体范围。 -/
theorem nuclear_facility_safety_license_non_operator_no_breach
    (f : NuclearFacilitySafetyLicenseFacts)
    (ho : f.nuclearFacilityOperator = .negated)
    (hc : f.atConstruction = .established)
    (ha : f.appliedForSafetyLicense = .negated) :
    nuclearFacilitySafetyLicense.expected f = .negated := by
  change nuclearFacilitySafetyLicenseBreach f = .negated
  unfold nuclearFacilitySafetyLicenseBreach nuclearFacilityLicenseActivity
  rw [ho, hc, ha]
  simp only [fs_or_established_right, fs_or_established_left, fs_and_negated_left,
    FactStatus.not]

/-! ## 第 616 条：核设施各环节的生态环境影响评价 -/

@[legal_source] def art616p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 616, "1"⟩
  quotation := "核设施营运单位应当按照国务院生态环境主管部门的规定在核设施建造、退役，以及选址、运行等环节开展生态环境影响评价。"

@[legal_model] structure NuclearFacilityEIAFacts where
  nuclearFacilityOperator : FactStatus
  atConstruction : FactStatus
  atDecommissioning : FactStatus
  atSiteSelection : FactStatus
  atOperation : FactStatus
  /-- 属于原文“等”所指其他依法应评价环节。 -/
  atOtherRegulatedStage : FactStatus
  /-- 已按国务院生态环境主管部门规定开展生态环境影响评价。 -/
  conductedEIA : FactStatus

@[legal_auxiliary "三值事实组合：第616条建造、退役、选址、运行及“等”环节"]
def nuclearFacilityEIAStage (f : NuclearFacilityEIAFacts) : FactStatus :=
  ((((f.atConstruction.or f.atDecommissioning).or f.atSiteSelection).or
    f.atOperation).or f.atOtherRegulatedStage)

@[legal_auxiliary "三值事实组合：第616条营运单位在应评价环节未开展环评"]
def nuclearFacilityEIABreach (f : NuclearFacilityEIAFacts) : FactStatus :=
  ((f.nuclearFacilityOperator.and (nuclearFacilityEIAStage f)).and
    f.conductedEIA.not)

@[legal_model] def nuclearFacilityEIA :
    LegalModel (NuclearFacilityEIAFacts → FactStatus) :=
  ⟨{ source := art616p1
     methods := [.literal, .systematic]
     conclusion := "核设施营运单位应按国务院生态环境主管部门规定，在建造、退役、选址、运行等环节开展生态环境影响评价；营运单位在任一列举环节或“等”所指其他应评价环节未开展环评，构成本条义务的违反状态。"
     scopeNote := "“等环节”保持开放范围，不封闭为建造、退役、选址、运行四项；何种其他环节依法应评价由外部规范核定。本模型仅判断营运单位开展环评的义务，不判断评价文件类别、审批程序及审批结果。"
     assumptions := ["是否属于核设施营运单位、是否处于列举或其他依法应评价环节、是否按主管部门规定开展环评分别由外部证据核定。"]
     externalFacts := ["是否属于核设施营运单位；是否处于建造、退役、选址、运行或“等”所指其他应评价环节；是否按国务院生态环境主管部门规定开展生态环境影响评价。"] },
   nuclearFacilityEIABreach⟩

theorem nuclear_facility_eia_breach_iff (f : NuclearFacilityEIAFacts) :
    nuclearFacilityEIA.expected f = .established ↔
      f.nuclearFacilityOperator = .established ∧
      (f.atConstruction = .established ∨ f.atDecommissioning = .established ∨
        f.atSiteSelection = .established ∨ f.atOperation = .established ∨
        f.atOtherRegulatedStage = .established) ∧
      f.conductedEIA = .negated := by
  change nuclearFacilityEIABreach f = .established ↔ _
  unfold nuclearFacilityEIABreach nuclearFacilityEIAStage
  simp only [FactStatus.and_eq_established_iff, fs_not_eq_established_iff,
    fs_or_eq_established_iff]
  grind

/-- “等”所指其他应评价环节亦落入本条范围。 -/
theorem nuclear_facility_eia_other_stage_covered (f : NuclearFacilityEIAFacts)
    (ho : f.nuclearFacilityOperator = .established)
    (h1 : f.atConstruction = .negated) (h2 : f.atDecommissioning = .negated)
    (h3 : f.atSiteSelection = .negated) (h4 : f.atOperation = .negated)
    (hov : f.atOtherRegulatedStage = .established)
    (he : f.conductedEIA = .negated) :
    nuclearFacilityEIA.expected f = .established := by
  change nuclearFacilityEIABreach f = .established
  unfold nuclearFacilityEIABreach nuclearFacilityEIAStage
  rw [ho, h1, h2, h3, h4, hov, he]
  simp [FactStatus.or, FactStatus.and, FactStatus.not]

/-- 是否开展环评未核定时，不得推定违反成立。 -/
theorem nuclear_facility_eia_unknown_open (f : NuclearFacilityEIAFacts)
    (ho : f.nuclearFacilityOperator = .established)
    (hc : f.atConstruction = .established)
    (he : f.conductedEIA = .undetermined) :
    nuclearFacilityEIA.expected f = .undetermined := by
  change nuclearFacilityEIABreach f = .undetermined
  unfold nuclearFacilityEIABreach nuclearFacilityEIAStage
  rw [ho, hc, he]
  simp [FactStatus.or, FactStatus.and, FactStatus.not]

/-- 已在应评价环节开展环评时，本条违反不成立。 -/
theorem nuclear_facility_eia_compliant (f : NuclearFacilityEIAFacts)
    (ho : f.nuclearFacilityOperator = .established)
    (hc : f.atConstruction = .established)
    (he : f.conductedEIA = .established) :
    nuclearFacilityEIA.expected f = .negated := by
  change nuclearFacilityEIABreach f = .negated
  unfold nuclearFacilityEIABreach nuclearFacilityEIAStage
  rw [ho, hc, he]
  simp [FactStatus.or, FactStatus.and, FactStatus.not]

/-! ## 第 617 条：进口核设施的标准符合与无国家标准时的指定标准 -/

@[legal_source] def art617 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 617, "1"⟩
  quotation := "进口核设施，应当符合国家放射性污染防治标准；没有相应的国家放射性污染防治标准的，采用国务院生态环境主管部门指定的相关标准。"

@[legal_model] structure ImportedNuclearFacilityFacts where
  /-- 进口核设施。 -/
  importsNuclearFacility : FactStatus
  /-- 存在相应的国家放射性污染防治标准。 -/
  hasNationalStandard : FactStatus
  /-- 符合相应的国家放射性污染防治标准。 -/
  meetsNationalStandard : FactStatus
  /-- 符合国务院生态环境主管部门指定的相关标准。 -/
  meetsDesignatedRelevantStandard : FactStatus

@[legal_auxiliary "三值事实组合：第617条有国家标准时符合国标，无国标时符合指定相关标准"]
def importedNuclearFacilityCompliance (f : ImportedNuclearFacilityFacts) : FactStatus :=
  (f.hasNationalStandard.and f.meetsNationalStandard).or
    ((f.hasNationalStandard.not).and f.meetsDesignatedRelevantStandard)

@[legal_auxiliary "三值事实组合：第617条进口核设施未符合应适用标准"]
def importedNuclearFacilityBreach (f : ImportedNuclearFacilityFacts) : FactStatus :=
  f.importsNuclearFacility.and (importedNuclearFacilityCompliance f).not

@[legal_model] def importedNuclearFacilityStandards :
    LegalModel (ImportedNuclearFacilityFacts → FactStatus) :=
  ⟨{ source := art617
     methods := [.literal, .systematic]
     conclusion := "进口核设施应符合国家放射性污染防治标准；没有相应国家标准的，采用国务院生态环境主管部门指定的相关标准。进口核设施不符合应适用标准构成本条义务的违反状态。"
     scopeNote := "两条标准路径按“有无相应国家标准”分工：有国家标准时以符合国标为合规，无国家标准时以符合国务院生态环境主管部门指定的相关标准为合规；国家标准是否存在及其具体内容由外部规范核定，本模型不自行列举标准编号。"
     assumptions := ["是否进口核设施、是否存在相应国家标准、是否符合国家标准或指定相关标准分别由外部证据核定。"]
     externalFacts := ["是否进口核设施；是否存在相应的国家放射性污染防治标准；是否符合国家标准；国务院生态环境主管部门指定的相关标准及符合性。"] },
   importedNuclearFacilityBreach⟩

/-- 存在相应国家标准时，未符合该国家标准即构成违反。 -/
theorem imported_national_standard_breach_iff (f : ImportedNuclearFacilityFacts)
    (hn : f.hasNationalStandard = .established) :
    importedNuclearFacilityStandards.expected f = .established ↔
      f.importsNuclearFacility = .established ∧
      f.meetsNationalStandard = .negated := by
  change importedNuclearFacilityBreach f = .established ↔ _
  unfold importedNuclearFacilityBreach
  have hcomp : importedNuclearFacilityCompliance f = f.meetsNationalStandard := by
    unfold importedNuclearFacilityCompliance
    rw [hn]
    have hnot : FactStatus.established.not = .negated := rfl
    rw [hnot, fs_established_and, fs_and_negated_left, fs_or_negated_right]
  rw [hcomp, FactStatus.and_eq_established_iff, fs_not_eq_established_iff]

/-- 没有相应国家标准时，不符合指定相关标准即构成违反。 -/
theorem imported_designated_standard_breach_iff (f : ImportedNuclearFacilityFacts)
    (hn : f.hasNationalStandard = .negated) :
    importedNuclearFacilityStandards.expected f = .established ↔
      f.importsNuclearFacility = .established ∧
      f.meetsDesignatedRelevantStandard = .negated := by
  change importedNuclearFacilityBreach f = .established ↔ _
  unfold importedNuclearFacilityBreach
  have hcomp : importedNuclearFacilityCompliance f = f.meetsDesignatedRelevantStandard := by
    unfold importedNuclearFacilityCompliance
    rw [hn]
    have hnot : FactStatus.negated.not = .established := rfl
    rw [hnot, fs_and_negated_left, fs_established_and, fs_or_negated_left]
  rw [hcomp, FactStatus.and_eq_established_iff, fs_not_eq_established_iff]

/-- 无国家标准而符合指定相关标准时，本条违反不成立。 -/
theorem imported_designated_standard_compliant (f : ImportedNuclearFacilityFacts)
    (hi : f.importsNuclearFacility = .established)
    (hn : f.hasNationalStandard = .negated)
    (hd : f.meetsDesignatedRelevantStandard = .established) :
    importedNuclearFacilityStandards.expected f = .negated := by
  change importedNuclearFacilityBreach f = .negated
  unfold importedNuclearFacilityBreach
  have hcomp : importedNuclearFacilityCompliance f = f.meetsDesignatedRelevantStandard := by
    unfold importedNuclearFacilityCompliance
    rw [hn]
    have hnot : FactStatus.negated.not = .established := rfl
    rw [hnot, fs_and_negated_left, fs_established_and, fs_or_negated_left]
  rw [hi, hcomp, hd]
  decide

/-- 是否存在国家标准未核定时，即使国标符合性被否定，仍不得推定为违反。 -/
theorem imported_unknown_standard_status_open (f : ImportedNuclearFacilityFacts)
    (hi : f.importsNuclearFacility = .established)
    (hn : f.hasNationalStandard = .undetermined)
    (hno : f.meetsNationalStandard = .negated)
    (hd : f.meetsDesignatedRelevantStandard = .established) :
    importedNuclearFacilityStandards.expected f = .undetermined := by
  change importedNuclearFacilityBreach f = .undetermined
  unfold importedNuclearFacilityBreach importedNuclearFacilityCompliance
  rw [hi, hn, hno, hd]
  decide

/-- 未进口核设施时，本条义务不触发。 -/
theorem imported_non_import_no_breach (f : ImportedNuclearFacilityFacts)
    (hi : f.importsNuclearFacility = .negated) :
    importedNuclearFacilityStandards.expected f = .negated := by
  change importedNuclearFacilityBreach f = .negated
  unfold importedNuclearFacilityBreach importedNuclearFacilityCompliance
  rw [hi]
  exact fs_and_negated_left _

/-! ## 第 619 条：核设施营运单位监测报告与主管部门监督性监测 -/

@[legal_source] def art619p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 619, "1"⟩
  quotation := "核设施营运单位应当对核设施周边环境中所含的放射性核素的种类、浓度以及核设施流出物中的放射性核素总量实施监测，并定期向国务院生态环境主管部门和所在地省级人民政府生态环境主管部门报告监测结果。"

@[legal_model] structure NuclearFacilityMonitoringFacts where
  nuclearFacilityOperator : FactStatus
  /-- 对周边环境放射性核素的种类、浓度实施监测。 -/
  monitorsSurroundingNuclideTypesAndConcentrations : FactStatus
  /-- 对核设施流出物中的放射性核素总量实施监测。 -/
  monitorsEffluentRadionuclideTotal : FactStatus
  /-- 定期向国务院生态环境主管部门和所在地省级人民政府生态环境主管部门报告监测结果。 -/
  reportsPeriodicallyToMinistryAndProvincial : FactStatus

@[legal_auxiliary "三值事实组合：第619条第1款监测与定期报告合规要件"]
def nuclearFacilityMonitoringCompliance (f : NuclearFacilityMonitoringFacts) : FactStatus :=
  ((f.monitorsSurroundingNuclideTypesAndConcentrations.and
    f.monitorsEffluentRadionuclideTotal).and f.reportsPeriodicallyToMinistryAndProvincial)

@[legal_auxiliary "三值事实组合：第619条第1款营运单位未完成监测或报告"]
def nuclearFacilityMonitoringBreach (f : NuclearFacilityMonitoringFacts) : FactStatus :=
  f.nuclearFacilityOperator.and (nuclearFacilityMonitoringCompliance f).not

@[legal_model] def nuclearFacilityMonitoring :
    LegalModel (NuclearFacilityMonitoringFacts → FactStatus) :=
  ⟨{ source := art619p1
     methods := [.literal]
     conclusion := "核设施营运单位应对周边环境放射性核素的种类、浓度以及流出物中放射性核素总量实施监测，并定期向国务院生态环境主管部门和所在地省级人民政府生态环境主管部门报告监测结果；营运单位未完成任一监测内容或未定期报告，构成本款义务的违反状态。"
     scopeNote := "第1款两项监测对象与一项报告义务均作为合规要件，任一未满足即违反；“定期”的具体周期、监测方法与报告格式由外部规范核定，本模型不自行设定数值期限。第2款主管部门监督性监测由另一模型判断。"
     assumptions := ["是否属于核设施营运单位、两项监测是否实施、是否定期向两主管部门报告分别由外部证据核定。"]
     externalFacts := ["是否属于核设施营运单位；是否监测周边环境放射性核素种类浓度；是否监测流出物放射性核素总量；是否定期向国务院生态环境主管部门和所在地省级生态环境主管部门报告。"] },
   nuclearFacilityMonitoringBreach⟩

theorem nuclear_facility_monitoring_breach_iff (f : NuclearFacilityMonitoringFacts) :
    nuclearFacilityMonitoring.expected f = .established ↔
      f.nuclearFacilityOperator = .established ∧
        (f.monitorsSurroundingNuclideTypesAndConcentrations = .negated ∨
          f.monitorsEffluentRadionuclideTotal = .negated ∨
          f.reportsPeriodicallyToMinistryAndProvincial = .negated) := by
  change nuclearFacilityMonitoringBreach f = .established ↔ _
  unfold nuclearFacilityMonitoringBreach nuclearFacilityMonitoringCompliance
  simp only [FactStatus.and_eq_established_iff, fs_not_eq_established_iff,
    fs_and_eq_negated_iff]
  grind

/-- 监测结果未核定时，不得推定监测义务违反成立。 -/
theorem nuclear_facility_monitoring_unknown_open (f : NuclearFacilityMonitoringFacts)
    (ho : f.nuclearFacilityOperator = .established)
    (ht : f.monitorsSurroundingNuclideTypesAndConcentrations = .undetermined)
    (htot : f.monitorsEffluentRadionuclideTotal = .established)
    (hr : f.reportsPeriodicallyToMinistryAndProvincial = .established) :
    nuclearFacilityMonitoring.expected f = .undetermined := by
  change nuclearFacilityMonitoringBreach f = .undetermined
  unfold nuclearFacilityMonitoringBreach nuclearFacilityMonitoringCompliance
  rw [ho, ht, htot, hr]
  decide

/-- 未定期报告监测结果即构成本款违反。 -/
theorem nuclear_facility_monitoring_reporting_breach (f : NuclearFacilityMonitoringFacts)
    (ho : f.nuclearFacilityOperator = .established)
    (ht : f.monitorsSurroundingNuclideTypesAndConcentrations = .established)
    (htot : f.monitorsEffluentRadionuclideTotal = .established)
    (hr : f.reportsPeriodicallyToMinistryAndProvincial = .negated) :
    nuclearFacilityMonitoring.expected f = .established := by
  change nuclearFacilityMonitoringBreach f = .established
  unfold nuclearFacilityMonitoringBreach nuclearFacilityMonitoringCompliance
  rw [ho, ht, htot, hr]
  decide

/-- 已实施两项监测并定期报告时，本款违反不成立。 -/
theorem nuclear_facility_monitoring_compliant (f : NuclearFacilityMonitoringFacts)
    (ho : f.nuclearFacilityOperator = .established)
    (ht : f.monitorsSurroundingNuclideTypesAndConcentrations = .established)
    (htot : f.monitorsEffluentRadionuclideTotal = .established)
    (hr : f.reportsPeriodicallyToMinistryAndProvincial = .established) :
    nuclearFacilityMonitoring.expected f = .negated := by
  change nuclearFacilityMonitoringBreach f = .negated
  unfold nuclearFacilityMonitoringBreach nuclearFacilityMonitoringCompliance
  rw [ho, ht, htot, hr]
  decide

/-- 非核设施营运单位不落入本款义务主体。 -/
theorem nuclear_facility_monitoring_non_operator_no_breach
    (f : NuclearFacilityMonitoringFacts)
    (ho : f.nuclearFacilityOperator = .negated) :
    nuclearFacilityMonitoring.expected f = .negated := by
  change nuclearFacilityMonitoringBreach f = .negated
  unfold nuclearFacilityMonitoringBreach nuclearFacilityMonitoringCompliance
  rw [ho]
  rfl

@[legal_source] def art619p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 619, "2"⟩
  quotation := "国务院生态环境主管部门负责对核动力厂等重要核设施实施监督性监测，并根据实际需要对其他核设施的流出物实施监测。监督性监测系统的建设、运行、维护费用由财政预算安排。"

@[legal_model] structure MinistrySupervisoryMonitoringFacts where
  /-- 主体为国务院生态环境主管部门。 -/
  stateCouncilEcologyDept : FactStatus
  /-- 属于核动力厂等重要核设施。 -/
  keyNuclearFacility : FactStatus
  /-- 已对重要核设施实施监督性监测。 -/
  conductsSupervisoryMonitoring : FactStatus
  /-- 属于其他核设施。 -/
  otherNuclearFacility : FactStatus
  /-- 根据实际需要应监测其他核设施流出物。 -/
  actualNeedForOtherMonitoring : FactStatus
  /-- 已对其他核设施流出物实施监测。 -/
  conductsOtherEffluentMonitoring : FactStatus

@[legal_auxiliary "三值事实组合：第619条第2款重要核设施监督性监测义务"]
def keyFacilitySupervisoryDuty (f : MinistrySupervisoryMonitoringFacts) : FactStatus :=
  f.stateCouncilEcologyDept.and f.keyNuclearFacility

@[legal_auxiliary "三值事实组合：第619条第2款重要核设施监督性监测违反"]
def keyFacilitySupervisoryBreach (f : MinistrySupervisoryMonitoringFacts) : FactStatus :=
  (keyFacilitySupervisoryDuty f).and f.conductsSupervisoryMonitoring.not

@[legal_auxiliary "三值事实组合：第619条第2款其他核设施实际需要监测义务"]
def otherFacilityMonitoringDuty (f : MinistrySupervisoryMonitoringFacts) : FactStatus :=
  ((f.stateCouncilEcologyDept.and f.otherNuclearFacility).and
    f.actualNeedForOtherMonitoring)

@[legal_auxiliary "三值事实组合：第619条第2款其他核设施流出物监测违反"]
def otherFacilityMonitoringBreach (f : MinistrySupervisoryMonitoringFacts) : FactStatus :=
  (otherFacilityMonitoringDuty f).and f.conductsOtherEffluentMonitoring.not

@[legal_auxiliary "三值事实组合：第619条第2款任一监督性监测职责违反"]
def supervisoryMonitoringBreach (f : MinistrySupervisoryMonitoringFacts) : FactStatus :=
  (keyFacilitySupervisoryBreach f).or (otherFacilityMonitoringBreach f)

@[legal_model] def ministrySupervisoryMonitoring :
    LegalModel (MinistrySupervisoryMonitoringFacts → FactStatus) :=
  ⟨{ source := art619p2
     methods := [.literal, .systematic]
     conclusion := "国务院生态环境主管部门负责对核动力厂等重要核设施实施监督性监测，并根据实际需要对其他核设施流出物实施监测；主管部门对重要核设施未实施监督性监测，或对根据实际需要应监测的其他核设施流出物未实施监测，构成相应职责的违反状态。"
     scopeNote := "本模型仅编码第2款前句两项监督性监测职责：重要核设施为强制监督性监测对象，其他核设施以“根据实际需要”为条件。后句监督性监测系统建设、运行、维护费用由财政预算安排属财政保障规定，未编码为个别行为义务。"
     assumptions := ["是否属于国务院生态环境主管部门、是否属于重要核设施或其他核设施、是否存在实际监测需要、是否实施监测分别由外部证据核定。"]
     externalFacts := ["主体是否为国务院生态环境主管部门；是否属于核动力厂等重要核设施；是否属于其他核设施；是否存在实际监测需要；是否对相关流出物实施监测。"] },
   supervisoryMonitoringBreach⟩

theorem ministry_supervisory_monitoring_breach_iff
    (f : MinistrySupervisoryMonitoringFacts) :
    ministrySupervisoryMonitoring.expected f = .established ↔
      (f.stateCouncilEcologyDept = .established ∧
        f.keyNuclearFacility = .established ∧
        f.conductsSupervisoryMonitoring = .negated) ∨
      (f.stateCouncilEcologyDept = .established ∧
        f.otherNuclearFacility = .established ∧
        f.actualNeedForOtherMonitoring = .established ∧
        f.conductsOtherEffluentMonitoring = .negated) := by
  change supervisoryMonitoringBreach f = .established ↔ _
  unfold supervisoryMonitoringBreach keyFacilitySupervisoryBreach
    keyFacilitySupervisoryDuty otherFacilityMonitoringBreach
    otherFacilityMonitoringDuty
  simp only [fs_or_eq_established_iff, FactStatus.and_eq_established_iff,
    fs_not_eq_established_iff]
  grind

/-- 重要核设施监督性监测情况未核定时，不得推定职责违反成立。 -/
theorem ministry_supervisory_monitoring_unknown_key_facility
    (f : MinistrySupervisoryMonitoringFacts)
    (hd : f.stateCouncilEcologyDept = .established)
    (hk : f.keyNuclearFacility = .established)
    (hm : f.conductsSupervisoryMonitoring = .undetermined)
    (ho : f.otherNuclearFacility = .negated)
    (hn : f.actualNeedForOtherMonitoring = .negated)
    (hmo : f.conductsOtherEffluentMonitoring = .negated) :
    ministrySupervisoryMonitoring.expected f = .undetermined := by
  change supervisoryMonitoringBreach f = .undetermined
  unfold supervisoryMonitoringBreach keyFacilitySupervisoryBreach
    keyFacilitySupervisoryDuty otherFacilityMonitoringBreach
    otherFacilityMonitoringDuty
  rw [hd, hk, hm, ho, hn, hmo]
  decide

/-- 已对重要核设施实施监督性监测且无其他监测职责时，职责违反不成立。 -/
theorem ministry_supervisory_monitoring_key_facility_compliant
    (f : MinistrySupervisoryMonitoringFacts)
    (hd : f.stateCouncilEcologyDept = .established)
    (hk : f.keyNuclearFacility = .established)
    (hm : f.conductsSupervisoryMonitoring = .established)
    (ho : f.otherNuclearFacility = .negated)
    (hn : f.actualNeedForOtherMonitoring = .negated)
    (hmo : f.conductsOtherEffluentMonitoring = .negated) :
    ministrySupervisoryMonitoring.expected f = .negated := by
  change supervisoryMonitoringBreach f = .negated
  unfold supervisoryMonitoringBreach keyFacilitySupervisoryBreach
    keyFacilitySupervisoryDuty otherFacilityMonitoringBreach
    otherFacilityMonitoringDuty
  rw [hd, hk, hm, ho, hn, hmo]
  decide

/-- 其他核设施存在实际监测需要而未监测时，职责违反成立。 -/
theorem ministry_supervisory_monitoring_other_facility_breach
    (f : MinistrySupervisoryMonitoringFacts)
    (hd : f.stateCouncilEcologyDept = .established)
    (hk : f.keyNuclearFacility = .negated)
    (hm : f.conductsSupervisoryMonitoring = .established)
    (ho : f.otherNuclearFacility = .established)
    (hn : f.actualNeedForOtherMonitoring = .established)
    (hmo : f.conductsOtherEffluentMonitoring = .negated) :
    ministrySupervisoryMonitoring.expected f = .established := by
  change supervisoryMonitoringBreach f = .established
  unfold supervisoryMonitoringBreach keyFacilitySupervisoryBreach
    keyFacilitySupervisoryDuty otherFacilityMonitoringBreach
    otherFacilityMonitoringDuty
  rw [hd, hk, hm, ho, hn, hmo]
  decide

/-! ## 第 621 条：核设施退役计划与退役、放射性废物处置费用预提 -/

@[legal_source] def art621p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 621, "1"⟩
  quotation := "核设施营运单位应当制定核设施退役计划。"

@[legal_model] structure DecommissioningPlanFacts where
  nuclearFacilityOperator : FactStatus
  formulatedDecommissioningPlan : FactStatus

@[legal_auxiliary "三值事实组合：第621条第1款营运单位未制定退役计划"]
def decommissioningPlanBreach (f : DecommissioningPlanFacts) : FactStatus :=
  f.nuclearFacilityOperator.and f.formulatedDecommissioningPlan.not

@[legal_model] def decommissioningPlan :
    LegalModel (DecommissioningPlanFacts → FactStatus) :=
  ⟨{ source := art621p1
     methods := [.literal]
     conclusion := "核设施营运单位应制定核设施退役计划；营运单位未制定构成本款义务的违反状态。"
     scopeNote := "仅判断第1款退役计划的制定义务，不自行规定计划内容、审批程序或时限；计划是否满足技术规范由外部证据核定。"
     assumptions := ["是否属于核设施营运单位、是否制定退役计划由外部证据核定。"]
     externalFacts := ["是否属于核设施营运单位；是否已制定核设施退役计划。"] },
   decommissioningPlanBreach⟩

theorem decommissioning_plan_breach_iff (f : DecommissioningPlanFacts) :
    decommissioningPlan.expected f = .established ↔
      f.nuclearFacilityOperator = .established ∧
      f.formulatedDecommissioningPlan = .negated := by
  change decommissioningPlanBreach f = .established ↔ _
  unfold decommissioningPlanBreach
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff]

/-- 退役计划是否制定未核定时，不得推定违反成立。 -/
theorem decommissioning_plan_unknown_open (f : DecommissioningPlanFacts)
    (ho : f.nuclearFacilityOperator = .established)
    (hp : f.formulatedDecommissioningPlan = .undetermined) :
    decommissioningPlan.expected f = .undetermined := by
  change decommissioningPlanBreach f = .undetermined
  unfold decommissioningPlanBreach
  rw [ho, hp]
  rfl

/-- 已制定退役计划时，本款违反不成立。 -/
theorem decommissioning_plan_compliant (f : DecommissioningPlanFacts)
    (ho : f.nuclearFacilityOperator = .established)
    (hp : f.formulatedDecommissioningPlan = .established) :
    decommissioningPlan.expected f = .negated := by
  change decommissioningPlanBreach f = .negated
  unfold decommissioningPlanBreach
  rw [ho, hp]
  rfl

@[legal_source] def art621p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 621, "2"⟩
  quotation := "核设施的退役费用和放射性废物处置费用应当预提，列入投资概算或者生产成本，专门用于核设施退役、放射性废物处置。核设施的退役费用和放射性废物处置费用的提取和管理办法，由国务院财政部门、价格主管部门会同国务院生态环境主管部门、核工业主管部门和能源主管部门制定。"

@[legal_model] structure NuclearFacilityFundingFacts where
  nuclearFacilityOperator : FactStatus
  /-- 已预提核设施退役费用和放射性废物处置费用。 -/
  preAccruedDecommissioningAndDisposalCosts : FactStatus
  /-- 已列入投资概算。 -/
  includedInInvestmentEstimate : FactStatus
  /-- 已列入生产成本。 -/
  includedInProductionCost : FactStatus
  /-- 专门用于核设施退役、放射性废物处置。 -/
  usedExclusivelyForDecommissioningAndDisposal : FactStatus

@[legal_auxiliary "三值事实组合：第621条第2款列入投资概算或生产成本"]
def fundingIncluded (f : NuclearFacilityFundingFacts) : FactStatus :=
  f.includedInInvestmentEstimate.or f.includedInProductionCost

@[legal_auxiliary "三值事实组合：第621条第2款预提、列入与专款专用合规要件"]
def nuclearFacilityFundingCompliance (f : NuclearFacilityFundingFacts) : FactStatus :=
  ((f.preAccruedDecommissioningAndDisposalCosts.and (fundingIncluded f)).and
    f.usedExclusivelyForDecommissioningAndDisposal)

@[legal_auxiliary "三值事实组合：第621条第2款营运单位未预提、未列入或未专款专用"]
def nuclearFacilityFundingBreach (f : NuclearFacilityFundingFacts) : FactStatus :=
  f.nuclearFacilityOperator.and (nuclearFacilityFundingCompliance f).not

@[legal_model] def nuclearFacilityFunding :
    LegalModel (NuclearFacilityFundingFacts → FactStatus) :=
  ⟨{ source := art621p2
     methods := [.literal]
     conclusion := "核设施的退役费用和放射性废物处置费用应预提，列入投资概算或者生产成本，并专门用于核设施退役、放射性废物处置；营运单位未预提、未列入投资概算或生产成本，或未专款专用，构成本款义务的违反状态。"
     scopeNote := "本模型仅编码第2款前句预提、列入与专款专用义务；后句有关部门制定费用提取和管理办法属授权立法，未编码为私人义务。具体费用数额、预提比例、会计科目与投资概算或生产成本认定由外部规范核定。"
     assumptions := ["是否属于核设施营运单位、是否预提、是否列入投资概算或生产成本、是否专款专用分别由外部证据核定。"]
     externalFacts := ["是否属于核设施营运单位；是否预提退役费用和放射性废物处置费用；是否列入投资概算或生产成本；是否专门用于核设施退役和放射性废物处置。"] },
   nuclearFacilityFundingBreach⟩

theorem nuclear_facility_funding_breach_iff (f : NuclearFacilityFundingFacts) :
    nuclearFacilityFunding.expected f = .established ↔
      f.nuclearFacilityOperator = .established ∧
        (f.preAccruedDecommissioningAndDisposalCosts = .negated ∨
          (f.includedInInvestmentEstimate = .negated ∧
            f.includedInProductionCost = .negated) ∨
          f.usedExclusivelyForDecommissioningAndDisposal = .negated) := by
  change nuclearFacilityFundingBreach f = .established ↔ _
  unfold nuclearFacilityFundingBreach nuclearFacilityFundingCompliance fundingIncluded
  simp only [FactStatus.and_eq_established_iff, fs_not_eq_established_iff,
    fs_and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

/-- 经费是否专款专用未核定时，不得推定违反成立。 -/
theorem nuclear_facility_funding_unknown_dedication (f : NuclearFacilityFundingFacts)
    (ho : f.nuclearFacilityOperator = .established)
    (hp : f.preAccruedDecommissioningAndDisposalCosts = .established)
    (he : f.includedInInvestmentEstimate = .established)
    (hc : f.includedInProductionCost = .negated)
    (hd : f.usedExclusivelyForDecommissioningAndDisposal = .undetermined) :
    nuclearFacilityFunding.expected f = .undetermined := by
  change nuclearFacilityFundingBreach f = .undetermined
  unfold nuclearFacilityFundingBreach nuclearFacilityFundingCompliance fundingIncluded
  rw [ho, hp, he, hc, hd]
  decide

/-- 已预提并列入投资概算、专款专用时，即使未列入生产成本，也不违反。 -/
theorem nuclear_facility_funding_estimate_path_compliant
    (f : NuclearFacilityFundingFacts)
    (ho : f.nuclearFacilityOperator = .established)
    (hp : f.preAccruedDecommissioningAndDisposalCosts = .established)
    (he : f.includedInInvestmentEstimate = .established)
    (hc : f.includedInProductionCost = .negated)
    (hd : f.usedExclusivelyForDecommissioningAndDisposal = .established) :
    nuclearFacilityFunding.expected f = .negated := by
  change nuclearFacilityFundingBreach f = .negated
  unfold nuclearFacilityFundingBreach nuclearFacilityFundingCompliance fundingIncluded
  rw [ho, hp, he, hc, hd]
  decide

/-- 已预提并列入生产成本、专款专用时，即使未列入投资概算，也不违反。 -/
theorem nuclear_facility_funding_production_cost_path_compliant
    (f : NuclearFacilityFundingFacts)
    (ho : f.nuclearFacilityOperator = .established)
    (hp : f.preAccruedDecommissioningAndDisposalCosts = .established)
    (he : f.includedInInvestmentEstimate = .negated)
    (hc : f.includedInProductionCost = .established)
    (hd : f.usedExclusivelyForDecommissioningAndDisposal = .established) :
    nuclearFacilityFunding.expected f = .negated := by
  change nuclearFacilityFundingBreach f = .negated
  unfold nuclearFacilityFundingBreach nuclearFacilityFundingCompliance fundingIncluded
  rw [ho, hp, he, hc, hd]
  decide

/-! ## 第 624 条：申请许可证前取得环评批准文件或办理登记表备案 -/

@[legal_source] def art624p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 624, "1"⟩
  quotation := "生产、销售、使用放射性同位素和射线装置的单位和其他生产经营者，应当在申请许可证前依法取得生态环境影响报告书、生态环境影响报告表批准文件或者已经办理生态环境影响登记表备案手续。"

@[legal_model] structure PreLicenseEIAFacts where
  /-- 属于生产、销售、使用放射性同位素和射线装置的单位和其他生产经营者，并申请许可证。 -/
  appliesForLicense : FactStatus
  /-- 申请许可证前已取得生态环境影响报告书批准文件。 -/
  obtainedReportBookApprovalBeforeApplication : FactStatus
  /-- 申请许可证前已取得生态环境影响报告表批准文件。 -/
  obtainedReportTableApprovalBeforeApplication : FactStatus
  /-- 申请许可证前已办理生态环境影响登记表备案手续。 -/
  completedRegistrationFilingBeforeApplication : FactStatus

@[legal_auxiliary "三值事实组合：第624条第1款三种申请前环评手续"]
def preLicenseEIACompliance (f : PreLicenseEIAFacts) : FactStatus :=
  ((f.obtainedReportBookApprovalBeforeApplication.or
    f.obtainedReportTableApprovalBeforeApplication).or
    f.completedRegistrationFilingBeforeApplication)

@[legal_auxiliary "三值事实组合：第624条第1款申请许可证前未取得任何环评手续"]
def preLicenseEIABreach (f : PreLicenseEIAFacts) : FactStatus :=
  f.appliesForLicense.and (preLicenseEIACompliance f).not

@[legal_model] def preLicenseEIA :
    LegalModel (PreLicenseEIAFacts → FactStatus) :=
  ⟨{ source := art624p1
     methods := [.literal, .systematic]
     conclusion := "生产、销售、使用放射性同位素和射线装置的单位和其他生产经营者，应在申请许可证前依法取得生态环境影响报告书批准文件、生态环境影响报告表批准文件，或者已经办理生态环境影响登记表备案手续；申请许可证前三种手续均未具备，构成本款义务的违反状态。"
     scopeNote := "第1款要求申请许可证前完成三类环评手续之一，三者按“或者”并列；具体项目应编制报告书、报告表还是登记表由分类管理规范核定。第2款国家建立放射性同位素备案制度及国务院具体办法属制度建设与授权，未编码为私人义务。"
     assumptions := ["是否申请许可证、申请前是否分别取得报告书批准文件、报告表批准文件或办理登记表备案分别由外部证据核定。"]
     externalFacts := ["是否属于生产、销售、使用放射性同位素和射线装置的单位或其他生产经营者并申请许可证；申请前是否取得报告书或报告表批准文件；申请前是否办理登记表备案手续。"] },
   preLicenseEIABreach⟩

theorem pre_license_eia_breach_iff (f : PreLicenseEIAFacts) :
    preLicenseEIA.expected f = .established ↔
      f.appliesForLicense = .established ∧
        f.obtainedReportBookApprovalBeforeApplication = .negated ∧
        f.obtainedReportTableApprovalBeforeApplication = .negated ∧
        f.completedRegistrationFilingBeforeApplication = .negated := by
  change preLicenseEIABreach f = .established ↔ _
  unfold preLicenseEIABreach preLicenseEIACompliance
  simp only [FactStatus.and_eq_established_iff, fs_not_eq_established_iff,
    FactStatus.or_eq_negated_iff]
  grind

/-- 申请前已取得报告书批准文件时，即使未取得报告表批准或未办理登记表备案，也不违反。 -/
theorem pre_license_eia_report_book_path_compliant (f : PreLicenseEIAFacts)
    (ha : f.appliesForLicense = .established)
    (hb : f.obtainedReportBookApprovalBeforeApplication = .established)
    (ht : f.obtainedReportTableApprovalBeforeApplication = .negated)
    (hf : f.completedRegistrationFilingBeforeApplication = .negated) :
    preLicenseEIA.expected f = .negated := by
  change preLicenseEIABreach f = .negated
  unfold preLicenseEIABreach preLicenseEIACompliance
  rw [ha, hb, ht, hf]
  decide

/-- 前两种批准文件均未取得且登记表备案未核定时，不得推定违反成立。 -/
theorem pre_license_eia_unknown_filing_open (f : PreLicenseEIAFacts)
    (ha : f.appliesForLicense = .established)
    (hb : f.obtainedReportBookApprovalBeforeApplication = .negated)
    (ht : f.obtainedReportTableApprovalBeforeApplication = .negated)
    (hf : f.completedRegistrationFilingBeforeApplication = .undetermined) :
    preLicenseEIA.expected f = .undetermined := by
  change preLicenseEIABreach f = .undetermined
  unfold preLicenseEIABreach preLicenseEIACompliance
  rw [ha, hb, ht, hf]
  decide

/-- 未申请许可证时，本条义务不触发。 -/
theorem pre_license_eia_no_application_no_breach (f : PreLicenseEIAFacts)
    (ha : f.appliesForLicense = .negated) :
    preLicenseEIA.expected f = .negated := by
  change preLicenseEIABreach f = .negated
  unfold preLicenseEIABreach preLicenseEIACompliance
  rw [ha]
  rfl

/-! ## 第 626 条：放射性废物收集包装贮存与废旧放射源回收交回 -/

@[legal_source] def art626p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 626, "1"⟩
  quotation := "生产、使用放射性同位素和射线装置的单位和其他生产经营者，应当按照国务院生态环境主管部门的规定对其产生的放射性废物进行收集、包装、贮存。"

@[legal_model] structure WasteCollectionStorageFacts where
  /-- 属于生产、使用放射性同位素和射线装置的单位和其他生产经营者。 -/
  producesOrUsesIsotopeOrRayDevice : FactStatus
  /-- 已按规定收集放射性废物。 -/
  collectsRadioactiveWaste : FactStatus
  /-- 已按规定包装放射性废物。 -/
  packagesRadioactiveWaste : FactStatus
  /-- 已按规定贮存放射性废物。 -/
  storesRadioactiveWaste : FactStatus

@[legal_auxiliary "三值事实组合：第626条第1款收集、包装、贮存合规要件"]
def wasteCollectionStorageCompliance (f : WasteCollectionStorageFacts) : FactStatus :=
  ((f.collectsRadioactiveWaste.and f.packagesRadioactiveWaste).and
    f.storesRadioactiveWaste)

@[legal_auxiliary "三值事实组合：第626条第1款未完成收集、包装或贮存"]
def wasteCollectionStorageBreach (f : WasteCollectionStorageFacts) : FactStatus :=
  f.producesOrUsesIsotopeOrRayDevice.and (wasteCollectionStorageCompliance f).not

@[legal_model] def wasteCollectionStorage :
    LegalModel (WasteCollectionStorageFacts → FactStatus) :=
  ⟨{ source := art626p1
     methods := [.literal]
     conclusion := "生产、使用放射性同位素和射线装置的单位和其他生产经营者，应按国务院生态环境主管部门规定对其产生的放射性废物进行收集、包装、贮存；未完成收集、包装、贮存任一环节构成本款义务的违反状态。"
     scopeNote := "收集、包装、贮存三项均为原文明列环节，任一未满足即违反；具体技术规范与设施要求由国务院生态环境主管部门规定及外部证据核定。"
     assumptions := ["是否属于生产、使用放射性同位素和射线装置的单位或其他生产经营者、是否完成收集包装贮存分别由外部证据核定。"]
     externalFacts := ["是否属于生产、使用放射性同位素和射线装置的单位或其他生产经营者；是否按规定收集、包装、贮存其产生的放射性废物。"] },
   wasteCollectionStorageBreach⟩

theorem waste_collection_storage_breach_iff (f : WasteCollectionStorageFacts) :
    wasteCollectionStorage.expected f = .established ↔
      f.producesOrUsesIsotopeOrRayDevice = .established ∧
        (f.collectsRadioactiveWaste = .negated ∨
          f.packagesRadioactiveWaste = .negated ∨
          f.storesRadioactiveWaste = .negated) := by
  change wasteCollectionStorageBreach f = .established ↔ _
  unfold wasteCollectionStorageBreach wasteCollectionStorageCompliance
  simp only [FactStatus.and_eq_established_iff, fs_not_eq_established_iff,
    fs_and_eq_negated_iff]
  grind

/-- 包装情况未核定时，不得推定违反成立。 -/
theorem waste_collection_storage_unknown_packaging (f : WasteCollectionStorageFacts)
    (hs : f.producesOrUsesIsotopeOrRayDevice = .established)
    (hc : f.collectsRadioactiveWaste = .established)
    (hp : f.packagesRadioactiveWaste = .undetermined)
    (hst : f.storesRadioactiveWaste = .established) :
    wasteCollectionStorage.expected f = .undetermined := by
  change wasteCollectionStorageBreach f = .undetermined
  unfold wasteCollectionStorageBreach wasteCollectionStorageCompliance
  rw [hs, hc, hp, hst]
  decide

/-- 已按规定收集、包装、贮存时，本款违反不成立。 -/
theorem waste_collection_storage_compliant (f : WasteCollectionStorageFacts)
    (hs : f.producesOrUsesIsotopeOrRayDevice = .established)
    (hc : f.collectsRadioactiveWaste = .established)
    (hp : f.packagesRadioactiveWaste = .established)
    (hst : f.storesRadioactiveWaste = .established) :
    wasteCollectionStorage.expected f = .negated := by
  change wasteCollectionStorageBreach f = .negated
  unfold wasteCollectionStorageBreach wasteCollectionStorageCompliance
  rw [hs, hc, hp, hst]
  decide

/-- 非生产、使用放射性同位素和射线装置的主体不落入本款义务。 -/
theorem waste_collection_storage_non_subject_no_breach
    (f : WasteCollectionStorageFacts)
    (hs : f.producesOrUsesIsotopeOrRayDevice = .negated) :
    wasteCollectionStorage.expected f = .negated := by
  change wasteCollectionStorageBreach f = .negated
  unfold wasteCollectionStorageBreach wasteCollectionStorageCompliance
  rw [hs]
  rfl

@[legal_source] def art626p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 626, "2"⟩
  quotation := "生产放射源的单位和其他生产经营者，应当按照国务院生态环境主管部门的规定回收和利用废旧放射源；使用放射源的单位和其他生产经营者，应当按照国务院生态环境主管部门的规定将废旧放射源交回生产放射源的单位和其他生产经营者或者送交专门从事放射性废物贮存、处理、处置的单位。"

@[legal_model] structure SpentSourceProducerFacts where
  /-- 属于生产放射源的单位和其他生产经营者。 -/
  producesRadioactiveSource : FactStatus
  /-- 已按规定回收和利用废旧放射源。 -/
  recoversAndUtilizesSpentSources : FactStatus

@[legal_auxiliary "三值事实组合：第626条第2款生产单位未回收利用废旧放射源"]
def spentSourceProducerBreach (f : SpentSourceProducerFacts) : FactStatus :=
  f.producesRadioactiveSource.and f.recoversAndUtilizesSpentSources.not

@[legal_model] def spentSourceProducer :
    LegalModel (SpentSourceProducerFacts → FactStatus) :=
  ⟨{ source := art626p2
     methods := [.literal]
     conclusion := "生产放射源的单位和其他生产经营者，应按国务院生态环境主管部门规定回收和利用废旧放射源；未回收和利用构成本句义务的违反状态。"
     scopeNote := "本模型仅判断生产放射源单位回收和利用废旧放射源的义务；“回收和利用”作为原文明列复合要求，具体技术要求由国务院生态环境主管部门规定核定。"
     assumptions := ["是否属于生产放射源的单位或其他生产经营者、是否按规定回收和利用废旧放射源分别由外部证据核定。"]
     externalFacts := ["是否属于生产放射源的单位和其他生产经营者；是否按规定回收和利用废旧放射源。"] },
   spentSourceProducerBreach⟩

@[legal_model] structure SpentSourceUserFacts where
  /-- 属于使用放射源的单位和其他生产经营者。 -/
  usesRadioactiveSource : FactStatus
  /-- 已将废旧放射源交回生产放射源的单位和其他生产经营者。 -/
  returnsSpentSourceToProducer : FactStatus
  /-- 已将废旧放射源送交专门从事放射性废物贮存、处理、处置的单位。 -/
  sendsSpentSourceToSpecializedUnit : FactStatus

@[legal_auxiliary "三值事实组合：第626条第2款使用单位交回或送交废旧放射源"]
def spentSourceUserCompliance (f : SpentSourceUserFacts) : FactStatus :=
  f.returnsSpentSourceToProducer.or f.sendsSpentSourceToSpecializedUnit

@[legal_auxiliary "三值事实组合：第626条第2款使用单位未交回且未送交废旧放射源"]
def spentSourceUserBreach (f : SpentSourceUserFacts) : FactStatus :=
  f.usesRadioactiveSource.and (spentSourceUserCompliance f).not

@[legal_model] def spentSourceUser :
    LegalModel (SpentSourceUserFacts → FactStatus) :=
  ⟨{ source := art626p2
     methods := [.literal, .systematic]
     conclusion := "使用放射源的单位和其他生产经营者，应按国务院生态环境主管部门规定将废旧放射源交回生产放射源的单位和其他生产经营者，或者送交专门从事放射性废物贮存、处理、处置的单位；两条路径均未完成构成本句义务的违反状态。"
     scopeNote := "使用放射源单位的义务以交回原生产单位或送交专门单位两条替代路径之一为合规，不要求同时完成；“专门从事放射性废物贮存、处理、处置的单位”资质由外部证据及第642条另行核定。"
     assumptions := ["是否属于使用放射源的单位或其他生产经营者、是否交回生产单位或送交专门单位分别由外部证据核定。"]
     externalFacts := ["是否属于使用放射源的单位和其他生产经营者；是否将废旧放射源交回生产放射源的单位或其他生产经营者；是否送交专门从事放射性废物贮存、处理、处置的单位。"] },
   spentSourceUserBreach⟩

theorem spent_source_producer_breach_iff (f : SpentSourceProducerFacts) :
    spentSourceProducer.expected f = .established ↔
      f.producesRadioactiveSource = .established ∧
      f.recoversAndUtilizesSpentSources = .negated := by
  change spentSourceProducerBreach f = .established ↔ _
  unfold spentSourceProducerBreach
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff]

/-- 回收利用情况未核定时，不得推定生产单位违反成立。 -/
theorem spent_source_producer_unknown_open (f : SpentSourceProducerFacts)
    (hs : f.producesRadioactiveSource = .established)
    (hr : f.recoversAndUtilizesSpentSources = .undetermined) :
    spentSourceProducer.expected f = .undetermined := by
  change spentSourceProducerBreach f = .undetermined
  unfold spentSourceProducerBreach
  rw [hs, hr]
  rfl

/-- 生产单位已按规定回收和利用废旧放射源时，违反不成立。 -/
theorem spent_source_producer_compliant (f : SpentSourceProducerFacts)
    (hs : f.producesRadioactiveSource = .established)
    (hr : f.recoversAndUtilizesSpentSources = .established) :
    spentSourceProducer.expected f = .negated := by
  change spentSourceProducerBreach f = .negated
  unfold spentSourceProducerBreach
  rw [hs, hr]
  rfl

theorem spent_source_user_breach_iff (f : SpentSourceUserFacts) :
    spentSourceUser.expected f = .established ↔
      f.usesRadioactiveSource = .established ∧
      f.returnsSpentSourceToProducer = .negated ∧
      f.sendsSpentSourceToSpecializedUnit = .negated := by
  change spentSourceUserBreach f = .established ↔ _
  unfold spentSourceUserBreach spentSourceUserCompliance
  simp only [FactStatus.and_eq_established_iff, fs_not_eq_established_iff,
    FactStatus.or_eq_negated_iff]

/-- 将废旧放射源交回生产单位时，即使未送交专门单位，也不违反。 -/
theorem spent_source_user_return_path_compliant (f : SpentSourceUserFacts)
    (hu : f.usesRadioactiveSource = .established)
    (hr : f.returnsSpentSourceToProducer = .established)
    (hs : f.sendsSpentSourceToSpecializedUnit = .negated) :
    spentSourceUser.expected f = .negated := by
  change spentSourceUserBreach f = .negated
  unfold spentSourceUserBreach spentSourceUserCompliance
  rw [hu, hr, hs]
  decide

/-- 将废旧放射源送交专门单位时，即使未交回生产单位，也不违反。 -/
theorem spent_source_user_send_path_compliant (f : SpentSourceUserFacts)
    (hu : f.usesRadioactiveSource = .established)
    (hr : f.returnsSpentSourceToProducer = .negated)
    (hs : f.sendsSpentSourceToSpecializedUnit = .established) :
    spentSourceUser.expected f = .negated := by
  change spentSourceUserBreach f = .negated
  unfold spentSourceUserBreach spentSourceUserCompliance
  rw [hu, hr, hs]
  decide

/-- 送交专门单位情况未核定时，不得推定违反成立。 -/
theorem spent_source_user_unknown_send_open (f : SpentSourceUserFacts)
    (hu : f.usesRadioactiveSource = .established)
    (hr : f.returnsSpentSourceToProducer = .negated)
    (hs : f.sendsSpentSourceToSpecializedUnit = .undetermined) :
    spentSourceUser.expected f = .undetermined := by
  change spentSourceUserBreach f = .undetermined
  unfold spentSourceUserBreach spentSourceUserCompliance
  rw [hu, hr, hs]
  decide

/-! ## 第 627 条：使用高危害放射源场所、同位素生产场所与射线装置的退役 -/

@[legal_source] def art627 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 627, "1"⟩
  quotation := "使用对人体健康、生态环境潜在危害程度较高的放射源的场所和生产放射性同位素的场所，以及终结运行后产生放射性污染的射线装置，应当依法实施退役。具体办法由国务院制定。"

@[legal_model] structure DecommissioningScopeFacts where
  /-- 属于使用对人体健康、生态环境潜在危害程度较高放射源的场所。 -/
  usesHigherHazardSourceSite : FactStatus
  /-- 属于生产放射性同位素的场所。 -/
  producesIsotopeSite : FactStatus
  /-- 属于终结运行后产生放射性污染的射线装置。 -/
  rayDevicePollutesAfterOperationEnd : FactStatus
  /-- 已依法实施退役。 -/
  implementedDecommissioning : FactStatus

@[legal_auxiliary "三值事实组合：第627条三类应退役对象"]
def decommissioningObjectScope (f : DecommissioningScopeFacts) : FactStatus :=
  ((f.usesHigherHazardSourceSite.or f.producesIsotopeSite).or
    f.rayDevicePollutesAfterOperationEnd)

@[legal_auxiliary "三值事实组合：第627条应退役对象未依法实施退役"]
def decommissioningScopeBreach (f : DecommissioningScopeFacts) : FactStatus :=
  (decommissioningObjectScope f).and f.implementedDecommissioning.not

@[legal_model] def decommissioningScope :
    LegalModel (DecommissioningScopeFacts → FactStatus) :=
  ⟨{ source := art627
     methods := [.literal, .systematic]
     conclusion := "使用对人体健康、生态环境潜在危害程度较高放射源的场所、生产放射性同位素的场所，以及终结运行后产生放射性污染的射线装置，应依法实施退役；属于三类对象之一而未依法实施退役，构成本条义务的违反状态。"
     scopeNote := "三类应退役对象为原文明列范围；“对人体健康、生态环境潜在危害程度较高”的认定、退役标准与具体办法由国务院规定及外部证据核定，本模型不自行设定危害等级阈值。"
     assumptions := ["是否属于三类应退役对象之一、是否依法实施退役分别由外部证据核定。"]
     externalFacts := ["是否属于使用较高危害程度放射源的场所、生产放射性同位素的场所或终结运行后产生放射性污染的射线装置；是否依法实施退役及国务院具体办法要求。"] },
   decommissioningScopeBreach⟩

theorem decommissioning_scope_breach_iff (f : DecommissioningScopeFacts) :
    decommissioningScope.expected f = .established ↔
      (f.usesHigherHazardSourceSite = .established ∨
        f.producesIsotopeSite = .established ∨
        f.rayDevicePollutesAfterOperationEnd = .established) ∧
      f.implementedDecommissioning = .negated := by
  change decommissioningScopeBreach f = .established ↔ _
  unfold decommissioningScopeBreach decommissioningObjectScope
  simp only [FactStatus.and_eq_established_iff, fs_not_eq_established_iff,
    fs_or_eq_established_iff]
  grind

/-- 退役实施情况未核定时，不得推定违反成立。 -/
theorem decommissioning_scope_unknown_open (f : DecommissioningScopeFacts)
    (hs : f.usesHigherHazardSourceSite = .established)
    (hi : f.producesIsotopeSite = .negated)
    (hr : f.rayDevicePollutesAfterOperationEnd = .negated)
    (hd : f.implementedDecommissioning = .undetermined) :
    decommissioningScope.expected f = .undetermined := by
  change decommissioningScopeBreach f = .undetermined
  unfold decommissioningScopeBreach decommissioningObjectScope
  rw [hs, hi, hr, hd]
  decide

/-- 已依法实施退役时，本条违反不成立。 -/
theorem decommissioning_scope_compliant (f : DecommissioningScopeFacts)
    (hs : f.usesHigherHazardSourceSite = .established)
    (hi : f.producesIsotopeSite = .negated)
    (hr : f.rayDevicePollutesAfterOperationEnd = .negated)
    (hd : f.implementedDecommissioning = .established) :
    decommissioningScope.expected f = .negated := by
  change decommissioningScopeBreach f = .negated
  unfold decommissioningScopeBreach decommissioningObjectScope
  rw [hs, hi, hr, hd]
  decide

/-- 不属于三类应退役对象时，本条义务不触发。 -/
theorem decommissioning_scope_out_of_scope_no_breach
    (f : DecommissioningScopeFacts)
    (h1 : f.usesHigherHazardSourceSite = .negated)
    (h2 : f.producesIsotopeSite = .negated)
    (h3 : f.rayDevicePollutesAfterOperationEnd = .negated)
    (hd : f.implementedDecommissioning = .negated) :
    decommissioningScope.expected f = .negated := by
  change decommissioningScopeBreach f = .negated
  unfold decommissioningScopeBreach decommissioningObjectScope
  rw [h1, h2, h3, hd]
  decide

/-! ## 第 628 条：放射源安全保卫、事故应急与主管部门及地方政府处置 -/

@[legal_source] def art628p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 628, "1"⟩
  quotation := "生产、贮存、销售、使用放射源的单位和其他生产经营者，应当建立健全安全保卫制度，指定专人负责，落实安全责任制，制定必要的事故应急措施。发生放射源丢失、被盗和放射性污染事故时，有关单位和个人应当立即采取应急措施，并向公安机关、卫生健康主管部门和生态环境主管部门报告。"

@[legal_model] structure SourceSafetyPreparednessFacts where
  producesRadioactiveSource : FactStatus
  storesRadioactiveSource : FactStatus
  sellsRadioactiveSource : FactStatus
  usesRadioactiveSource : FactStatus
  /-- 已建立健全安全保卫制度。 -/
  establishedSecuritySystem : FactStatus
  /-- 已指定专人负责。 -/
  designatedResponsiblePerson : FactStatus
  /-- 已落实安全责任制。 -/
  implementedSafetyResponsibilitySystem : FactStatus
  /-- 已制定必要的事故应急措施。 -/
  formulatedNecessaryEmergencyMeasures : FactStatus

@[legal_auxiliary "三值事实组合：第628条第1款生产、贮存、销售、使用放射源的主体"]
def sourceActivitySubject (f : SourceSafetyPreparednessFacts) : FactStatus :=
  (((f.producesRadioactiveSource.or f.storesRadioactiveSource).or
    f.sellsRadioactiveSource).or f.usesRadioactiveSource)

@[legal_auxiliary "三值事实组合：第628条第1款安全保卫四项准备义务合规要件"]
def sourceSafetyPreparednessCompliance (f : SourceSafetyPreparednessFacts) : FactStatus :=
  (((f.establishedSecuritySystem.and f.designatedResponsiblePerson).and
    f.implementedSafetyResponsibilitySystem).and f.formulatedNecessaryEmergencyMeasures)

@[legal_auxiliary "三值事实组合：第628条第1款安全保卫准备义务违反"]
def sourceSafetyPreparednessBreach (f : SourceSafetyPreparednessFacts) : FactStatus :=
  (sourceActivitySubject f).and (sourceSafetyPreparednessCompliance f).not

@[legal_model] def sourceSafetyPreparedness :
    LegalModel (SourceSafetyPreparednessFacts → FactStatus) :=
  ⟨{ source := art628p1
     methods := [.literal]
     conclusion := "生产、贮存、销售、使用放射源的单位和其他生产经营者，应建立健全安全保卫制度、指定专人负责、落实安全责任制、制定必要的事故应急措施；属于任一主体而未完成任一准备义务，构成本句义务的违反状态。"
     scopeNote := "本模型仅编码第1款前句四项安全保卫与应急准备义务，四项均为原文明列要求，任一欠缺即违反；制度是否健全、专人是否适任、责任制是否落实及应急措施是否必要由外部证据核定。第1款后句事故应急与报告、第2款主管部门与地方政府应急处置另设模型。"
     assumptions := ["是否属于生产、贮存、销售、使用放射源的主体、四项安全保卫准备义务是否完成分别由外部证据核定。"]
     externalFacts := ["是否属于生产、贮存、销售、使用放射源的单位或其他生产经营者；是否建立健全安全保卫制度；是否指定专人负责；是否落实安全责任制；是否制定必要的事故应急措施。"] },
   sourceSafetyPreparednessBreach⟩

theorem source_safety_preparedness_breach_iff
    (f : SourceSafetyPreparednessFacts) :
    sourceSafetyPreparedness.expected f = .established ↔
      (f.producesRadioactiveSource = .established ∨
        f.storesRadioactiveSource = .established ∨
        f.sellsRadioactiveSource = .established ∨
        f.usesRadioactiveSource = .established) ∧
      (f.establishedSecuritySystem = .negated ∨
        f.designatedResponsiblePerson = .negated ∨
        f.implementedSafetyResponsibilitySystem = .negated ∨
        f.formulatedNecessaryEmergencyMeasures = .negated) := by
  change sourceSafetyPreparednessBreach f = .established ↔ _
  unfold sourceSafetyPreparednessBreach sourceActivitySubject
    sourceSafetyPreparednessCompliance
  simp only [FactStatus.and_eq_established_iff, fs_not_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff]
  grind

/-- 指定专人负责情况未核定时，不得推定违反成立。 -/
theorem source_safety_preparedness_unknown_person_open
    (f : SourceSafetyPreparednessFacts)
    (hs : f.producesRadioactiveSource = .established)
    (h1 : f.establishedSecuritySystem = .established)
    (h2 : f.designatedResponsiblePerson = .undetermined)
    (h3 : f.implementedSafetyResponsibilitySystem = .established)
    (h4 : f.formulatedNecessaryEmergencyMeasures = .established) :
    sourceSafetyPreparedness.expected f = .undetermined := by
  change sourceSafetyPreparednessBreach f = .undetermined
  unfold sourceSafetyPreparednessBreach sourceActivitySubject
    sourceSafetyPreparednessCompliance
  rw [hs, h1, h2, h3, h4]
  simp only [fs_or_established_left]
  decide

/-- 四项安全保卫准备义务均完成时，本句违反不成立。 -/
theorem source_safety_preparedness_compliant
    (f : SourceSafetyPreparednessFacts)
    (hs : f.producesRadioactiveSource = .established)
    (h1 : f.establishedSecuritySystem = .established)
    (h2 : f.designatedResponsiblePerson = .established)
    (h3 : f.implementedSafetyResponsibilitySystem = .established)
    (h4 : f.formulatedNecessaryEmergencyMeasures = .established) :
    sourceSafetyPreparedness.expected f = .negated := by
  change sourceSafetyPreparednessBreach f = .negated
  unfold sourceSafetyPreparednessBreach sourceActivitySubject
    sourceSafetyPreparednessCompliance
  rw [hs, h1, h2, h3, h4]
  simp only [fs_or_established_left]
  decide

/-- 非生产、贮存、销售、使用放射源的主体不落入本句义务。 -/
theorem source_safety_preparedness_non_subject_no_breach
    (f : SourceSafetyPreparednessFacts)
    (h1 : f.producesRadioactiveSource = .negated)
    (h2 : f.storesRadioactiveSource = .negated)
    (h3 : f.sellsRadioactiveSource = .negated)
    (h4 : f.usesRadioactiveSource = .negated)
    (h5 : f.establishedSecuritySystem = .negated)
    (h6 : f.designatedResponsiblePerson = .negated)
    (h7 : f.implementedSafetyResponsibilitySystem = .negated)
    (h8 : f.formulatedNecessaryEmergencyMeasures = .negated) :
    sourceSafetyPreparedness.expected f = .negated := by
  change sourceSafetyPreparednessBreach f = .negated
  unfold sourceSafetyPreparednessBreach sourceActivitySubject
    sourceSafetyPreparednessCompliance
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  decide

@[legal_model] structure SourceIncidentResponseFacts where
  /-- 发生放射源丢失、被盗或放射性污染事故。 -/
  sourceLostStolenOrPollutionAccident : FactStatus
  /-- 有关单位和个人已立即采取应急措施。 -/
  immediatelyTookEmergencyMeasures : FactStatus
  /-- 已向公安机关报告。 -/
  reportedToPublicSecurityAuthority : FactStatus
  /-- 已向卫生健康主管部门报告。 -/
  reportedToHealthAuthority : FactStatus
  /-- 已向生态环境主管部门报告。 -/
  reportedToEcologyAuthority : FactStatus

@[legal_auxiliary "三值事实组合：第628条第1款向三主管部门报告合规要件"]
def incidentReportCompliance (f : SourceIncidentResponseFacts) : FactStatus :=
  ((f.reportedToPublicSecurityAuthority.and f.reportedToHealthAuthority).and
    f.reportedToEcologyAuthority)

@[legal_auxiliary "三值事实组合：第628条第1款事故应急与报告合规要件"]
def sourceIncidentCompliance (f : SourceIncidentResponseFacts) : FactStatus :=
  f.immediatelyTookEmergencyMeasures.and (incidentReportCompliance f)

@[legal_auxiliary "三值事实组合：第628条第1款事故应急措施或报告义务违反"]
def sourceIncidentResponseBreach (f : SourceIncidentResponseFacts) : FactStatus :=
  f.sourceLostStolenOrPollutionAccident.and (sourceIncidentCompliance f).not

@[legal_model] def sourceIncidentResponse :
    LegalModel (SourceIncidentResponseFacts → FactStatus) :=
  ⟨{ source := art628p1
     methods := [.literal]
     conclusion := "发生放射源丢失、被盗和放射性污染事故时，有关单位和个人应立即采取应急措施，并向公安机关、卫生健康主管部门和生态环境主管部门报告；事故发生时未立即采取应急措施或未向任一主管部门报告，构成本句义务的违反状态。"
     scopeNote := "本模型仅编码第1款后句事故发生时的立即应急与向公安机关、卫生健康主管部门、生态环境主管部门报告义务；三项报告对象均为例示明列，任一未报告即违反。事故是否发生、措施是否立即与报告是否送达由外部证据核定。"
     assumptions := ["是否发生放射源丢失、被盗或放射性污染事故、是否立即采取应急措施、是否向三主管部门报告分别由外部证据核定。"]
     externalFacts := ["是否发生放射源丢失、被盗或放射性污染事故；是否立即采取应急措施；是否向公安机关、卫生健康主管部门和生态环境主管部门报告。"] },
   sourceIncidentResponseBreach⟩

theorem source_incident_response_breach_iff (f : SourceIncidentResponseFacts) :
    sourceIncidentResponse.expected f = .established ↔
      f.sourceLostStolenOrPollutionAccident = .established ∧
      (f.immediatelyTookEmergencyMeasures = .negated ∨
        f.reportedToPublicSecurityAuthority = .negated ∨
        f.reportedToHealthAuthority = .negated ∨
        f.reportedToEcologyAuthority = .negated) := by
  change sourceIncidentResponseBreach f = .established ↔ _
  unfold sourceIncidentResponseBreach sourceIncidentCompliance incidentReportCompliance
  simp only [FactStatus.and_eq_established_iff, fs_not_eq_established_iff,
    fs_and_eq_negated_iff]
  grind

/-- 是否立即采取应急措施未核定时，即使报告情况未定，不得推定违反成立。 -/
theorem source_incident_response_unknown_measures_open
    (f : SourceIncidentResponseFacts)
    (hi : f.sourceLostStolenOrPollutionAccident = .established)
    (hm : f.immediatelyTookEmergencyMeasures = .undetermined)
    (h1 : f.reportedToPublicSecurityAuthority = .established)
    (h2 : f.reportedToHealthAuthority = .established)
    (h3 : f.reportedToEcologyAuthority = .established) :
    sourceIncidentResponse.expected f = .undetermined := by
  change sourceIncidentResponseBreach f = .undetermined
  unfold sourceIncidentResponseBreach sourceIncidentCompliance incidentReportCompliance
  rw [hi, hm, h1, h2, h3]
  decide

/-- 未向卫生健康主管部门报告即构成事故报告义务违反。 -/
theorem source_incident_response_missing_health_report_breach
    (f : SourceIncidentResponseFacts)
    (hi : f.sourceLostStolenOrPollutionAccident = .established)
    (hm : f.immediatelyTookEmergencyMeasures = .established)
    (h1 : f.reportedToPublicSecurityAuthority = .established)
    (h2 : f.reportedToHealthAuthority = .negated)
    (h3 : f.reportedToEcologyAuthority = .established) :
    sourceIncidentResponse.expected f = .established := by
  change sourceIncidentResponseBreach f = .established
  unfold sourceIncidentResponseBreach sourceIncidentCompliance incidentReportCompliance
  rw [hi, hm, h1, h2, h3]
  decide

/-- 已立即采取应急措施并向三主管部门报告时，本句违反不成立。 -/
theorem source_incident_response_compliant (f : SourceIncidentResponseFacts)
    (hi : f.sourceLostStolenOrPollutionAccident = .established)
    (hm : f.immediatelyTookEmergencyMeasures = .established)
    (h1 : f.reportedToPublicSecurityAuthority = .established)
    (h2 : f.reportedToHealthAuthority = .established)
    (h3 : f.reportedToEcologyAuthority = .established) :
    sourceIncidentResponse.expected f = .negated := by
  change sourceIncidentResponseBreach f = .negated
  unfold sourceIncidentResponseBreach sourceIncidentCompliance incidentReportCompliance
  rw [hi, hm, h1, h2, h3]
  decide

/-- 未发生事故时，事故应急与报告义务不触发。 -/
theorem source_incident_response_no_incident_no_breach
    (f : SourceIncidentResponseFacts)
    (hi : f.sourceLostStolenOrPollutionAccident = .negated)
    (hm : f.immediatelyTookEmergencyMeasures = .negated)
    (h1 : f.reportedToPublicSecurityAuthority = .negated)
    (h2 : f.reportedToHealthAuthority = .negated)
    (h3 : f.reportedToEcologyAuthority = .negated) :
    sourceIncidentResponse.expected f = .negated := by
  change sourceIncidentResponseBreach f = .negated
  unfold sourceIncidentResponseBreach sourceIncidentCompliance incidentReportCompliance
  rw [hi, hm, h1, h2, h3]
  decide

@[legal_source] def art628p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 628, "2"⟩
  quotation := "公安机关、卫生健康主管部门和生态环境主管部门接到放射源丢失、被盗和放射性污染事故报告后，应当报告本级人民政府，并在各自职责范围内立即组织采取有效措施，防止放射性污染蔓延，减少事故损失。当地人民政府应当及时将有关情况告知公众，并做好事故的调查、处理工作。"

@[legal_model] structure AuthorityIncidentResponseFacts where
  /-- 公安机关、卫生健康主管部门或生态环境主管部门接到事故报告。 -/
  authorityReceivedReport : FactStatus
  /-- 已报告本级人民政府。 -/
  reportedToLocalPeopleGovernment : FactStatus
  /-- 已在各自职责范围内立即组织采取有效措施防止污染蔓延、减少损失。 -/
  organizedEffectiveMeasuresWithinDuties : FactStatus

@[legal_auxiliary "三值事实组合：第628条第2款主管部门报告人民政府与组织有效措施合规要件"]
def authorityIncidentCompliance (f : AuthorityIncidentResponseFacts) : FactStatus :=
  f.reportedToLocalPeopleGovernment.and f.organizedEffectiveMeasuresWithinDuties

@[legal_auxiliary "三值事实组合：第628条第2款主管部门未报告或未组织有效措施"]
def authorityIncidentResponseBreach (f : AuthorityIncidentResponseFacts) : FactStatus :=
  f.authorityReceivedReport.and (authorityIncidentCompliance f).not

@[legal_model] def authorityIncidentResponse :
    LegalModel (AuthorityIncidentResponseFacts → FactStatus) :=
  ⟨{ source := art628p2
     methods := [.literal, .systematic]
     conclusion := "公安机关、卫生健康主管部门和生态环境主管部门接到放射源丢失、被盗和放射性污染事故报告后，应报告本级人民政府，并在各自职责范围内立即组织采取有效措施防止放射性污染蔓延、减少事故损失；接报部门未报告本级人民政府或未组织有效措施，构成相应职责的违反状态。"
     scopeNote := "本模型仅判断第2款前句接报主管部门的报告本级人民政府与组织有效措施职责，并以“接到报告”为触发条件；“在各自职责范围内”由外部组织法规范核定，不扩张为超出职责的措施义务，也不判断措施是否实际防止蔓延的结果责任。当地人民政府告知公众与调查处理义务另设模型。"
     assumptions := ["是否接报、是否报告本级人民政府、是否在职责范围内立即组织有效措施分别由外部证据核定。"]
     externalFacts := ["公安机关、卫生健康主管部门或生态环境主管部门是否接到事故报告；是否报告本级人民政府；是否在各自职责范围内立即组织采取有效措施。"] },
   authorityIncidentResponseBreach⟩

theorem authority_incident_response_breach_iff (f : AuthorityIncidentResponseFacts) :
    authorityIncidentResponse.expected f = .established ↔
      f.authorityReceivedReport = .established ∧
      (f.reportedToLocalPeopleGovernment = .negated ∨
        f.organizedEffectiveMeasuresWithinDuties = .negated) := by
  change authorityIncidentResponseBreach f = .established ↔ _
  unfold authorityIncidentResponseBreach authorityIncidentCompliance
  simp only [FactStatus.and_eq_established_iff, fs_not_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 是否组织有效措施未核定时，不得推定主管部门职责违反成立。 -/
theorem authority_incident_response_unknown_open
    (f : AuthorityIncidentResponseFacts)
    (hr : f.authorityReceivedReport = .established)
    (hg : f.reportedToLocalPeopleGovernment = .established)
    (hm : f.organizedEffectiveMeasuresWithinDuties = .undetermined) :
    authorityIncidentResponse.expected f = .undetermined := by
  change authorityIncidentResponseBreach f = .undetermined
  unfold authorityIncidentResponseBreach authorityIncidentCompliance
  rw [hr, hg, hm]
  decide

/-- 已报告本级人民政府并在职责范围内组织有效措施时，职责违反不成立。 -/
theorem authority_incident_response_compliant (f : AuthorityIncidentResponseFacts)
    (hr : f.authorityReceivedReport = .established)
    (hg : f.reportedToLocalPeopleGovernment = .established)
    (hm : f.organizedEffectiveMeasuresWithinDuties = .established) :
    authorityIncidentResponse.expected f = .negated := by
  change authorityIncidentResponseBreach f = .negated
  unfold authorityIncidentResponseBreach authorityIncidentCompliance
  rw [hr, hg, hm]
  decide

@[legal_model] structure LocalGovernmentIncidentResponseFacts where
  /-- 主体为当地人民政府。 -/
  localPeopleGovernment : FactStatus
  /-- 已及时将有关情况告知公众。 -/
  informedPublicTimely : FactStatus
  /-- 已做好事故调查、处理工作。 -/
  investigatedAndHandled : FactStatus

@[legal_auxiliary "三值事实组合：第628条第2款当地政府告知公众与调查处理合规要件"]
def localGovernmentIncidentCompliance (f : LocalGovernmentIncidentResponseFacts) :
    FactStatus :=
  f.informedPublicTimely.and f.investigatedAndHandled

@[legal_auxiliary "三值事实组合：第628条第2款当地政府未告知公众或未调查处理"]
def localGovernmentIncidentBreach (f : LocalGovernmentIncidentResponseFacts) : FactStatus :=
  f.localPeopleGovernment.and (localGovernmentIncidentCompliance f).not

@[legal_model] def localGovernmentIncidentResponse :
    LegalModel (LocalGovernmentIncidentResponseFacts → FactStatus) :=
  ⟨{ source := art628p2
     methods := [.literal, .systematic]
     conclusion := "当地人民政府应及时将事故情况告知公众，并做好事故的调查、处理工作；未及时告知公众或未做好调查处理，构成相应职责的违反状态。"
     scopeNote := "本模型仅判断第2款后句当地人民政府的告知公众与调查处理职责；“及时”“做好”的合理时限与调查处理标准由外部规定及个案证据核定。"
     assumptions := ["主体是否为当地人民政府、是否及时告知公众、是否做好调查处理分别由外部证据核定。"]
     externalFacts := ["是否属于当地人民政府；是否及时将放射源丢失、被盗或放射性污染事故情况告知公众；是否做好事故调查、处理工作。"] },
   localGovernmentIncidentBreach⟩

theorem local_government_incident_breach_iff
    (f : LocalGovernmentIncidentResponseFacts) :
    localGovernmentIncidentResponse.expected f = .established ↔
      f.localPeopleGovernment = .established ∧
      (f.informedPublicTimely = .negated ∨
        f.investigatedAndHandled = .negated) := by
  change localGovernmentIncidentBreach f = .established ↔ _
  unfold localGovernmentIncidentBreach localGovernmentIncidentCompliance
  simp only [FactStatus.and_eq_established_iff, fs_not_eq_established_iff,
    fs_and_eq_negated_iff]

/-- 调查处理情况未核定时，不得推定当地政府职责违反成立。 -/
theorem local_government_incident_unknown_open
    (f : LocalGovernmentIncidentResponseFacts)
    (hg : f.localPeopleGovernment = .established)
    (hi : f.informedPublicTimely = .established)
    (hd : f.investigatedAndHandled = .undetermined) :
    localGovernmentIncidentResponse.expected f = .undetermined := by
  change localGovernmentIncidentBreach f = .undetermined
  unfold localGovernmentIncidentBreach localGovernmentIncidentCompliance
  rw [hg, hi, hd]
  decide

/-- 已及时告知公众并做好调查处理时，当地政府职责违反不成立。 -/
theorem local_government_incident_compliant
    (f : LocalGovernmentIncidentResponseFacts)
    (hg : f.localPeopleGovernment = .established)
    (hi : f.informedPublicTimely = .established)
    (hd : f.investigatedAndHandled = .established) :
    localGovernmentIncidentResponse.expected f = .negated := by
  change localGovernmentIncidentBreach f = .negated
  unfold localGovernmentIncidentBreach localGovernmentIncidentCompliance
  rw [hg, hi, hd]
  decide

/-! ## 第 629 条：铀（钍）矿与伴生放射性矿开发利用的环评审批 -/

@[legal_source] def art629p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 629, "1"⟩
  quotation := "开发利用或者关闭铀（钍）矿的单位，应当在开工建设或者办理退役审批手续前编制生态环境影响报告书、生态环境影响报告表，报国务院生态环境主管部门审查批准。"

@[legal_model] structure UraniumMineEIAFacts where
  /-- 主体为开发利用或者关闭铀（钍）矿的单位。 -/
  uraniumMineDevelopmentOrClosureUnit : FactStatus
  /-- 处于开工建设或者办理退役审批手续前。 -/
  beforeConstructionOrDecommissionApproval : FactStatus
  /-- 已编制生态环境影响报告书、生态环境影响报告表。 -/
  compiledEIAReport: FactStatus
  /-- 已报国务院生态环境主管部门审查批准。 -/
  submittedToStateCouncilEcologyDept : FactStatus
  /-- 已获国务院生态环境主管部门审查批准。 -/
  approvedByStateCouncilEcologyDept : FactStatus

@[legal_auxiliary "三值事实组合：第629条第1款铀（钍）矿环评编制、报送与批准合规要件"]
def uraniumMineEIACompliance (f : UraniumMineEIAFacts) : FactStatus :=
  ((f.compiledEIAReport.and f.submittedToStateCouncilEcologyDept).and
    f.approvedByStateCouncilEcologyDept)

@[legal_auxiliary "三值事实组合：第629条第1款铀（钍）矿单位在建设或退役前未完成环评审批"]
def uraniumMineEIABreach (f : UraniumMineEIAFacts) : FactStatus :=
  ((f.uraniumMineDevelopmentOrClosureUnit.and
    f.beforeConstructionOrDecommissionApproval).and
    (uraniumMineEIACompliance f).not)

@[legal_model] def uraniumMineEIA :
    LegalModel (UraniumMineEIAFacts → FactStatus) :=
  ⟨{ source := art629p1
     methods := [.literal]
     conclusion := "开发利用或者关闭铀（钍）矿的单位，应在开工建设或者办理退役审批手续前编制生态环境影响报告书、生态环境影响报告表，报国务院生态环境主管部门审查批准；在建设或退役审批前未编制、未报送或未获批准，构成本款义务的违反状态。"
     scopeNote := "本模型判断第1款铀（钍）矿单位在开工建设或办理退役审批手续前的环评编制、报送与批准义务，审批机关限定为国务院生态环境主管部门。报告书或报告表的具体类别、编制内容与审批程序由外部规范核定。"
     assumptions := ["是否属于开发利用或关闭铀（钍）矿的单位、是否处于开工建设或退役审批前、是否编制报送并获批准分别由外部证据核定。"]
     externalFacts := ["是否属于开发利用或者关闭铀（钍）矿的单位；是否处于开工建设或办理退役审批手续前；是否编制生态环境影响报告书或报告表；是否报国务院生态环境主管部门审查批准。"] },
   uraniumMineEIABreach⟩

theorem uranium_mine_eia_breach_iff (f : UraniumMineEIAFacts) :
    uraniumMineEIA.expected f = .established ↔
      f.uraniumMineDevelopmentOrClosureUnit = .established ∧
      f.beforeConstructionOrDecommissionApproval = .established ∧
      (f.compiledEIAReport = .negated ∨
        f.submittedToStateCouncilEcologyDept = .negated ∨
        f.approvedByStateCouncilEcologyDept = .negated) := by
  change uraniumMineEIABreach f = .established ↔ _
  unfold uraniumMineEIABreach uraniumMineEIACompliance
  simp only [FactStatus.and_eq_established_iff, fs_not_eq_established_iff,
    fs_and_eq_negated_iff]
  grind

/-- 审批结果未核定时，不得推定铀（钍）矿环评义务违反成立。 -/
theorem uranium_mine_eia_unknown_approval_open (f : UraniumMineEIAFacts)
    (hu : f.uraniumMineDevelopmentOrClosureUnit = .established)
    (hb : f.beforeConstructionOrDecommissionApproval = .established)
    (hc : f.compiledEIAReport = .established)
    (hs : f.submittedToStateCouncilEcologyDept = .established)
    (ha : f.approvedByStateCouncilEcologyDept = .undetermined) :
    uraniumMineEIA.expected f = .undetermined := by
  change uraniumMineEIABreach f = .undetermined
  unfold uraniumMineEIABreach uraniumMineEIACompliance
  rw [hu, hb, hc, hs, ha]
  decide

/-- 已编制、报送并获国务院生态环境主管部门批准时，本款义务不违反。 -/
theorem uranium_mine_eia_compliant (f : UraniumMineEIAFacts)
    (hu : f.uraniumMineDevelopmentOrClosureUnit = .established)
    (hb : f.beforeConstructionOrDecommissionApproval = .established)
    (hc : f.compiledEIAReport = .established)
    (hs : f.submittedToStateCouncilEcologyDept = .established)
    (ha : f.approvedByStateCouncilEcologyDept = .established) :
    uraniumMineEIA.expected f = .negated := by
  change uraniumMineEIABreach f = .negated
  unfold uraniumMineEIABreach uraniumMineEIACompliance
  rw [hu, hb, hc, hs, ha]
  decide

/-- 非铀（钍）矿开发利用或关闭单位不落入本款义务。 -/
theorem uranium_mine_eia_non_unit_no_breach (f : UraniumMineEIAFacts)
    (hu : f.uraniumMineDevelopmentOrClosureUnit = .negated)
    (hb : f.beforeConstructionOrDecommissionApproval = .established)
    (hc : f.compiledEIAReport = .negated)
    (hs : f.submittedToStateCouncilEcologyDept = .negated)
    (ha : f.approvedByStateCouncilEcologyDept = .negated) :
    uraniumMineEIA.expected f = .negated := by
  change uraniumMineEIABreach f = .negated
  unfold uraniumMineEIABreach uraniumMineEIACompliance
  rw [hu, hb, hc, hs, ha]
  decide

@[legal_source] def art629p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 629, "2"⟩
  quotation := "开发利用伴生放射性矿的单位，应当在开工建设或者退役前编制生态环境影响报告书、生态环境影响报告表，报省级以上人民政府生态环境主管部门审查批准。"

@[legal_model] structure AssociatedMineEIAFacts where
  /-- 主体为开发利用伴生放射性矿的单位。 -/
  associatedRadioactiveMineDevelopmentUnit : FactStatus
  /-- 处于开工建设或者退役前。 -/
  beforeConstructionOrDecommission : FactStatus
  /-- 已编制生态环境影响报告书、生态环境影响报告表。 -/
  compiledEIAReport : FactStatus
  /-- 已报省级以上人民政府生态环境主管部门审查批准。 -/
  submittedToProvincialOrHigherEcologyDept : FactStatus
  /-- 已获省级以上人民政府生态环境主管部门审查批准。 -/
  approvedByProvincialOrHigherEcologyDept : FactStatus

@[legal_auxiliary "三值事实组合：第629条第2款伴生放射性矿环评编制、报送与批准合规要件"]
def associatedMineEIACompliance (f : AssociatedMineEIAFacts) : FactStatus :=
  ((f.compiledEIAReport.and f.submittedToProvincialOrHigherEcologyDept).and
    f.approvedByProvincialOrHigherEcologyDept)

@[legal_auxiliary "三值事实组合：第629条第2款伴生放射性矿单位在建设或退役前未完成环评审批"]
def associatedMineEIABreach (f : AssociatedMineEIAFacts) : FactStatus :=
  ((f.associatedRadioactiveMineDevelopmentUnit.and
    f.beforeConstructionOrDecommission).and
    (associatedMineEIACompliance f).not)

@[legal_model] def associatedMineEIA :
    LegalModel (AssociatedMineEIAFacts → FactStatus) :=
  ⟨{ source := art629p2
     methods := [.literal]
     conclusion := "开发利用伴生放射性矿的单位，应在开工建设或者退役前编制生态环境影响报告书、生态环境影响报告表，报省级以上人民政府生态环境主管部门审查批准；在建设或退役前未编制、未报送或未获批准，构成本款义务的违反状态。"
     scopeNote := "本模型判断第2款伴生放射性矿单位在开工建设或退役前的环评编制、报送与批准义务，审批机关限定为省级以上人民政府生态环境主管部门，与第1款国务院生态环境主管部门审批层级区分。第3款伴生放射性矿定义未另行编码为行为规则；是否列入管理名录及属于伴生放射性矿由外部规范核定。"
     assumptions := ["是否属于开发利用伴生放射性矿的单位、是否处于开工建设或退役前、是否编制报送并获省级以上主管部门批准分别由外部证据核定。"]
     externalFacts := ["是否属于开发利用伴生放射性矿的单位；是否处于开工建设或退役前；是否编制生态环境影响报告书或报告表；是否报省级以上人民政府生态环境主管部门审查批准。"] },
   associatedMineEIABreach⟩

theorem associated_mine_eia_breach_iff (f : AssociatedMineEIAFacts) :
    associatedMineEIA.expected f = .established ↔
      f.associatedRadioactiveMineDevelopmentUnit = .established ∧
      f.beforeConstructionOrDecommission = .established ∧
      (f.compiledEIAReport = .negated ∨
        f.submittedToProvincialOrHigherEcologyDept = .negated ∨
        f.approvedByProvincialOrHigherEcologyDept = .negated) := by
  change associatedMineEIABreach f = .established ↔ _
  unfold associatedMineEIABreach associatedMineEIACompliance
  simp only [FactStatus.and_eq_established_iff, fs_not_eq_established_iff,
    fs_and_eq_negated_iff]
  grind

/-- 省级以上主管部门审批结果未核定时，不得推定违反成立。 -/
theorem associated_mine_eia_unknown_approval_open (f : AssociatedMineEIAFacts)
    (hu : f.associatedRadioactiveMineDevelopmentUnit = .established)
    (hb : f.beforeConstructionOrDecommission = .established)
    (hc : f.compiledEIAReport = .established)
    (hs : f.submittedToProvincialOrHigherEcologyDept = .established)
    (ha : f.approvedByProvincialOrHigherEcologyDept = .undetermined) :
    associatedMineEIA.expected f = .undetermined := by
  change associatedMineEIABreach f = .undetermined
  unfold associatedMineEIABreach associatedMineEIACompliance
  rw [hu, hb, hc, hs, ha]
  decide

/-- 已编制、报送并获省级以上主管部门批准时，本款义务不违反。 -/
theorem associated_mine_eia_compliant (f : AssociatedMineEIAFacts)
    (hu : f.associatedRadioactiveMineDevelopmentUnit = .established)
    (hb : f.beforeConstructionOrDecommission = .established)
    (hc : f.compiledEIAReport = .established)
    (hs : f.submittedToProvincialOrHigherEcologyDept = .established)
    (ha : f.approvedByProvincialOrHigherEcologyDept = .established) :
    associatedMineEIA.expected f = .negated := by
  change associatedMineEIABreach f = .negated
  unfold associatedMineEIABreach associatedMineEIACompliance
  rw [hu, hb, hc, hs, ha]
  decide

/-- 非伴生放射性矿开发利用单位不落入本款义务。 -/
theorem associated_mine_eia_non_unit_no_breach (f : AssociatedMineEIAFacts)
    (hu : f.associatedRadioactiveMineDevelopmentUnit = .negated)
    (hb : f.beforeConstructionOrDecommission = .established)
    (hc : f.compiledEIAReport = .negated)
    (hs : f.submittedToProvincialOrHigherEcologyDept = .negated)
    (ha : f.approvedByProvincialOrHigherEcologyDept = .negated) :
    associatedMineEIA.expected f = .negated := by
  change associatedMineEIABreach f = .negated
  unfold associatedMineEIABreach associatedMineEIACompliance
  rw [hu, hb, hc, hs, ha]
  decide

/-! ## 第 631 条：伴生放射性矿开发利用单位排污许可证记载事项 -/

@[legal_source] def art631 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 631, "1"⟩
  quotation := "实行排污许可管理的伴生放射性矿开发利用单位的排污许可证中应当记载排放废液中放射性核素的种类、浓度、排放量，伴生放射性固体废物的类别、物理性状、产生环节、去向，伴生放射性固体废物自行贮存、利用、处置及相关设施等信息。"

@[legal_model] structure AssociatedMinePermitRecordFacts where
  /-- 属于实行排污许可管理的伴生放射性矿开发利用单位。 -/
  associatedMineSubjectToPollutantPermit : FactStatus
  /-- 排污许可证已记载排放废液中放射性核素的种类、浓度、排放量。 -/
  recordsLiquidRadionuclideInfo : FactStatus
  /-- 排污许可证已记载伴生放射性固体废物的类别、物理性状、产生环节、去向。 -/
  recordsSolidWasteInfo : FactStatus
  /-- 排污许可证已记载自行贮存、利用、处置及相关设施信息。 -/
  recordsStorageUtilizationDisposalFacilityInfo : FactStatus

@[legal_auxiliary "三值事实组合：第631条排污许可证三类记载事项合规要件"]
def associatedMinePermitRecordCompliance (f : AssociatedMinePermitRecordFacts) :
    FactStatus :=
  ((f.recordsLiquidRadionuclideInfo.and f.recordsSolidWasteInfo).and
    f.recordsStorageUtilizationDisposalFacilityInfo)

@[legal_auxiliary "三值事实组合：第631条排污许可证未记载任一类应记载事项"]
def associatedMinePermitRecordBreach (f : AssociatedMinePermitRecordFacts) : FactStatus :=
  f.associatedMineSubjectToPollutantPermit.and
    (associatedMinePermitRecordCompliance f).not

@[legal_model] def associatedMinePermitRecord :
    LegalModel (AssociatedMinePermitRecordFacts → FactStatus) :=
  ⟨{ source := art631
     methods := [.literal]
     conclusion := "实行排污许可管理的伴生放射性矿开发利用单位的排污许可证，应记载废液中放射性核素种类浓度排放量、伴生放射性固体废物类别物理性状产生环节去向，以及自行贮存利用处置及相关设施等信息；未记载任一明列信息构成义务违反。"
     scopeNote := "三类记载事项为原文明列内容，任一欠缺即违反；各信息项的具体填写口径、监测方法与核发程序由排污许可规范及外部证据核定。本模型仅判断许可证记载义务，不判断排污许可本身是否应核发或排放是否达标。"
     assumptions := ["是否属于实行排污许可管理的伴生放射性矿开发利用单位、许可证是否记载三类信息分别由外部证据核定。"]
     externalFacts := ["是否属于实行排污许可管理的伴生放射性矿开发利用单位；许可证是否记载第一类液体放射性核素信息、第二类固体废物信息、第三类自行贮存利用处置及设施信息。"] },
   associatedMinePermitRecordBreach⟩

theorem associated_mine_permit_record_breach_iff
    (f : AssociatedMinePermitRecordFacts) :
    associatedMinePermitRecord.expected f = .established ↔
      f.associatedMineSubjectToPollutantPermit = .established ∧
      (f.recordsLiquidRadionuclideInfo = .negated ∨
        f.recordsSolidWasteInfo = .negated ∨
        f.recordsStorageUtilizationDisposalFacilityInfo = .negated) := by
  change associatedMinePermitRecordBreach f = .established ↔ _
  unfold associatedMinePermitRecordBreach associatedMinePermitRecordCompliance
  simp only [FactStatus.and_eq_established_iff, fs_not_eq_established_iff,
    fs_and_eq_negated_iff]
  grind

/-- 设施信息记载情况未核定时，不得推定违反成立。 -/
theorem associated_mine_permit_record_unknown_facility_info
    (f : AssociatedMinePermitRecordFacts)
    (hs : f.associatedMineSubjectToPollutantPermit = .established)
    (h1 : f.recordsLiquidRadionuclideInfo = .established)
    (h2 : f.recordsSolidWasteInfo = .established)
    (h3 : f.recordsStorageUtilizationDisposalFacilityInfo = .undetermined) :
    associatedMinePermitRecord.expected f = .undetermined := by
  change associatedMinePermitRecordBreach f = .undetermined
  unfold associatedMinePermitRecordBreach associatedMinePermitRecordCompliance
  rw [hs, h1, h2, h3]
  decide

/-- 许可证已记载全部三类事项时，义务不违反。 -/
theorem associated_mine_permit_record_compliant (f : AssociatedMinePermitRecordFacts)
    (hs : f.associatedMineSubjectToPollutantPermit = .established)
    (h1 : f.recordsLiquidRadionuclideInfo = .established)
    (h2 : f.recordsSolidWasteInfo = .established)
    (h3 : f.recordsStorageUtilizationDisposalFacilityInfo = .established) :
    associatedMinePermitRecord.expected f = .negated := by
  change associatedMinePermitRecordBreach f = .negated
  unfold associatedMinePermitRecordBreach associatedMinePermitRecordCompliance
  rw [hs, h1, h2, h3]
  decide

/-- 不属于实行排污许可管理的伴生放射性矿开发利用单位时，本条义务不触发。 -/
theorem associated_mine_permit_record_non_subject_no_breach
    (f : AssociatedMinePermitRecordFacts)
    (hs : f.associatedMineSubjectToPollutantPermit = .negated) :
    associatedMinePermitRecord.expected f = .negated := by
  change associatedMinePermitRecordBreach f = .negated
  unfold associatedMinePermitRecordBreach associatedMinePermitRecordCompliance
  rw [hs]
  rfl

/-! ## 第 632 条：铀（钍）矿开发利用单位流出物与周边环境监测报告 -/

@[legal_source] def art632 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 632, "1"⟩
  quotation := "铀（钍）矿开发利用单位应当对铀（钍）矿的流出物和周边环境实施监测，并定期向国务院生态环境主管部门和所在地省级人民政府生态环境主管部门报告监测结果。"

@[legal_model] structure UraniumMineMonitoringFacts where
  uraniumMineUnit : FactStatus
  /-- 已对铀（钍）矿流出物和周边环境实施监测。 -/
  monitorsEffluentAndSurroundingEnvironment : FactStatus
  /-- 已定期向国务院生态环境主管部门报告监测结果。 -/
  reportsToMinistry : FactStatus
  /-- 已定期向所在地省级人民政府生态环境主管部门报告监测结果。 -/
  reportsToProvincialAuthority : FactStatus

@[legal_auxiliary "三值事实组合：第632条监测与向两主管部门定期报告合规要件"]
def uraniumMineMonitoringCompliance (f : UraniumMineMonitoringFacts) : FactStatus :=
  ((f.monitorsEffluentAndSurroundingEnvironment.and f.reportsToMinistry).and
    f.reportsToProvincialAuthority)

@[legal_auxiliary "三值事实组合：第632条铀（钍）矿单位未监测或未向任一主管部门报告"]
def uraniumMineMonitoringBreach (f : UraniumMineMonitoringFacts) : FactStatus :=
  f.uraniumMineUnit.and (uraniumMineMonitoringCompliance f).not

@[legal_model] def uraniumMineMonitoring :
    LegalModel (UraniumMineMonitoringFacts → FactStatus) :=
  ⟨{ source := art632
     methods := [.literal]
     conclusion := "铀（钍）矿开发利用单位应对铀（钍）矿流出物和周边环境实施监测，并定期向国务院生态环境主管部门和所在地省级人民政府生态环境主管部门报告监测结果；未监测或未向任一主管部门定期报告构成本条义务的违反状态。"
     scopeNote := "监测对象为流出物和周边环境，报告对象为国务院生态环境主管部门与所在地省级人民政府生态环境主管部门；两项报告对象均为明文要求，缺一即违反。“定期”周期与监测方法由外部规范核定。"
     assumptions := ["是否属于铀（钍）矿开发利用单位、是否监测流出物与周边环境、是否定期向两主管部门报告分别由外部证据核定。"]
     externalFacts := ["是否属于铀（钍）矿开发利用单位；是否对流出物和周边环境实施监测；是否定期向国务院生态环境主管部门和所在地省级人民政府生态环境主管部门报告。"] },
   uraniumMineMonitoringBreach⟩

theorem uranium_mine_monitoring_breach_iff (f : UraniumMineMonitoringFacts) :
    uraniumMineMonitoring.expected f = .established ↔
      f.uraniumMineUnit = .established ∧
      (f.monitorsEffluentAndSurroundingEnvironment = .negated ∨
        f.reportsToMinistry = .negated ∨
        f.reportsToProvincialAuthority = .negated) := by
  change uraniumMineMonitoringBreach f = .established ↔ _
  unfold uraniumMineMonitoringBreach uraniumMineMonitoringCompliance
  simp only [FactStatus.and_eq_established_iff, fs_not_eq_established_iff,
    fs_and_eq_negated_iff]
  grind

/-- 省级主管部门报告情况未核定时，不得推定违反成立。 -/
theorem uranium_mine_monitoring_unknown_provincial_report
    (f : UraniumMineMonitoringFacts)
    (hu : f.uraniumMineUnit = .established)
    (hm : f.monitorsEffluentAndSurroundingEnvironment = .established)
    (h1 : f.reportsToMinistry = .established)
    (h2 : f.reportsToProvincialAuthority = .undetermined) :
    uraniumMineMonitoring.expected f = .undetermined := by
  change uraniumMineMonitoringBreach f = .undetermined
  unfold uraniumMineMonitoringBreach uraniumMineMonitoringCompliance
  rw [hu, hm, h1, h2]
  decide

/-- 已监测并定期向两主管部门报告时，本条义务不违反。 -/
theorem uranium_mine_monitoring_compliant (f : UraniumMineMonitoringFacts)
    (hu : f.uraniumMineUnit = .established)
    (hm : f.monitorsEffluentAndSurroundingEnvironment = .established)
    (h1 : f.reportsToMinistry = .established)
    (h2 : f.reportsToProvincialAuthority = .established) :
    uraniumMineMonitoring.expected f = .negated := by
  change uraniumMineMonitoringBreach f = .negated
  unfold uraniumMineMonitoringBreach uraniumMineMonitoringCompliance
  rw [hu, hm, h1, h2]
  decide

/-- 非铀（钍）矿开发利用单位不落入本条义务。 -/
theorem uranium_mine_monitoring_non_unit_no_breach
    (f : UraniumMineMonitoringFacts)
    (hu : f.uraniumMineUnit = .negated) :
    uraniumMineMonitoring.expected f = .negated := by
  change uraniumMineMonitoringBreach f = .negated
  unfold uraniumMineMonitoringBreach uraniumMineMonitoringCompliance
  rw [hu]
  rfl

/-! ## 第 633 条：铀（钍）矿和伴生放射性矿尾矿等放射性固体废物的尾矿库设施 -/

@[legal_source] def art633 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 633, "1"⟩
  quotation := "对铀（钍）矿和伴生放射性矿开发利用过程中产生的尾矿等放射性固体废物，应当建造尾矿库等设施进行贮存、处置；建造的尾矿库等设施应当符合放射性污染防治的要求。"

@[legal_model] structure MiningTailingsFacilityFacts where
  /-- 铀（钍）矿和伴生放射性矿开发利用过程中产生尾矿等放射性固体废物。 -/
  generatesMiningRadioactiveSolidWaste : FactStatus
  /-- 已建造尾矿库等设施进行贮存、处置。 -/
  builtTailingsPondOrFacilities : FactStatus
  /-- 建造的尾矿库等设施符合放射性污染防治要求。 -/
  facilitiesMeetRadioactivePollutionPreventionRequirements : FactStatus

@[legal_auxiliary "三值事实组合：第633条未建造尾矿库等贮存处置设施"]
def tailingsFacilityBuildBreach (f : MiningTailingsFacilityFacts) : FactStatus :=
  f.generatesMiningRadioactiveSolidWaste.and f.builtTailingsPondOrFacilities.not

/-- 已建设施合规条件：未建设施时本句不要求其符合要求；已建设施时须符合要求。 -/
@[legal_auxiliary "三值事实组合：第633条已建设施符合放射性污染防治要求"]
def tailingsFacilityAdequacyCompliant (f : MiningTailingsFacilityFacts) : FactStatus :=
  f.builtTailingsPondOrFacilities.not.or
    f.facilitiesMeetRadioactivePollutionPreventionRequirements

@[legal_auxiliary "三值事实组合：第633条已建设施不符合放射性污染防治要求"]
def tailingsFacilityAdequacyBreach (f : MiningTailingsFacilityFacts) : FactStatus :=
  f.generatesMiningRadioactiveSolidWaste.and (tailingsFacilityAdequacyCompliant f).not

@[legal_model] structure TailingsFacilityOutcome where
  buildBreach : FactStatus
  adequacyBreach : FactStatus

@[legal_model] def miningTailingsFacilities :
    LegalModel (MiningTailingsFacilityFacts → TailingsFacilityOutcome) :=
  ⟨{ source := art633
     methods := [.literal, .systematic]
     conclusion := "对铀（钍）矿和伴生放射性矿开发利用产生的尾矿等放射性固体废物，应建造尾矿库等设施贮存、处置；建造的尾矿库等设施应符合放射性污染防治要求。产生废物而未建造设施构成建造义务违反，已建设施不符合要求构成合规义务违反。"
     scopeNote := "两项义务分别判断：未建造设施时落入建造义务违反；已建设施时才判断其是否符合放射性污染防治要求。设施类型包括尾矿库等，具体类别、设计标准与监测要求由外部规范核定。"
     assumptions := ["是否产生尾矿等放射性固体废物、是否建造尾矿库等设施、已建设施是否符合放射性污染防治要求分别由外部证据核定。"]
     externalFacts := ["铀（钍）矿或伴生放射性矿开发利用是否产生尾矿等放射性固体废物；是否建造尾矿库等设施贮存处置；已建设施是否符合放射性污染防治要求。"] },
   fun f => ⟨tailingsFacilityBuildBreach f, tailingsFacilityAdequacyBreach f⟩⟩

theorem tailings_facility_build_breach_iff (f : MiningTailingsFacilityFacts) :
    (miningTailingsFacilities.expected f).buildBreach = .established ↔
      f.generatesMiningRadioactiveSolidWaste = .established ∧
      f.builtTailingsPondOrFacilities = .negated := by
  change tailingsFacilityBuildBreach f = .established ↔ _
  unfold tailingsFacilityBuildBreach
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff]

theorem tailings_facility_adequacy_breach_iff (f : MiningTailingsFacilityFacts) :
    (miningTailingsFacilities.expected f).adequacyBreach = .established ↔
      f.generatesMiningRadioactiveSolidWaste = .established ∧
      f.builtTailingsPondOrFacilities = .established ∧
      f.facilitiesMeetRadioactivePollutionPreventionRequirements = .negated := by
  change tailingsFacilityAdequacyBreach f = .established ↔ _
  unfold tailingsFacilityAdequacyBreach tailingsFacilityAdequacyCompliant
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff,
    FactStatus.or_eq_negated_iff, fs_not_eq_negated_iff]

/-- 是否建造设施未核定时，不得推定建造义务违反成立。 -/
theorem tailings_facility_unknown_build_open (f : MiningTailingsFacilityFacts)
    (hg : f.generatesMiningRadioactiveSolidWaste = .established)
    (hb : f.builtTailingsPondOrFacilities = .undetermined) :
    (miningTailingsFacilities.expected f).buildBreach = .undetermined := by
  change tailingsFacilityBuildBreach f = .undetermined
  unfold tailingsFacilityBuildBreach
  rw [hg, hb]
  decide

/-- 已建设施是否符合要求未核定时，不得推定设施合规义务违反成立。 -/
theorem tailings_facility_unknown_adequacy_open (f : MiningTailingsFacilityFacts)
    (hg : f.generatesMiningRadioactiveSolidWaste = .established)
    (hb : f.builtTailingsPondOrFacilities = .established)
    (hm : f.facilitiesMeetRadioactivePollutionPreventionRequirements = .undetermined) :
    (miningTailingsFacilities.expected f).adequacyBreach = .undetermined := by
  change tailingsFacilityAdequacyBreach f = .undetermined
  unfold tailingsFacilityAdequacyBreach tailingsFacilityAdequacyCompliant
  rw [hg, hb, hm]
  decide

/-- 已建造设施并符合放射性污染防治要求时，两项义务均不违反。 -/
theorem tailings_facility_compliant (f : MiningTailingsFacilityFacts)
    (hg : f.generatesMiningRadioactiveSolidWaste = .established)
    (hb : f.builtTailingsPondOrFacilities = .established)
    (hm : f.facilitiesMeetRadioactivePollutionPreventionRequirements = .established) :
    (miningTailingsFacilities.expected f).buildBreach = .negated ∧
      (miningTailingsFacilities.expected f).adequacyBreach = .negated := by
  constructor
  · change tailingsFacilityBuildBreach f = .negated
    unfold tailingsFacilityBuildBreach
    rw [hg, hb]
    decide
  · change tailingsFacilityAdequacyBreach f = .negated
    unfold tailingsFacilityAdequacyBreach tailingsFacilityAdequacyCompliant
    rw [hg, hb, hm]
    decide

/-- 未产生尾矿等放射性固体废物时，两项义务均不触发。 -/
theorem tailings_facility_non_generator_no_breach (f : MiningTailingsFacilityFacts)
    (hg : f.generatesMiningRadioactiveSolidWaste = .negated)
    (hb : f.builtTailingsPondOrFacilities = .negated)
    (hm : f.facilitiesMeetRadioactivePollutionPreventionRequirements = .negated) :
    (miningTailingsFacilities.expected f).buildBreach = .negated ∧
      (miningTailingsFacilities.expected f).adequacyBreach = .negated := by
  constructor
  · change tailingsFacilityBuildBreach f = .negated
    unfold tailingsFacilityBuildBreach
    rw [hg, hb]
    decide
  · change tailingsFacilityAdequacyBreach f = .negated
    unfold tailingsFacilityAdequacyBreach tailingsFacilityAdequacyCompliant
    rw [hg, hb, hm]
    decide

/-! ## 第 634 条：铀（钍）矿退役计划 -/

@[legal_source] def art634p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 634, "1"⟩
  quotation := "铀（钍）矿开发利用单位应当制定铀（钍）矿退役计划。铀矿退役和监护费用由国家财政预算安排。"

@[legal_model] structure UraniumMineDecommissionPlanFacts where
  uraniumMineDevelopmentUnit : FactStatus
  formulatedDecommissioningPlan : FactStatus

@[legal_auxiliary "三值事实组合：第634条铀（钍）矿单位未制定退役计划"]
def uraniumMineDecommissionPlanBreach (f : UraniumMineDecommissionPlanFacts) :
    FactStatus :=
  f.uraniumMineDevelopmentUnit.and f.formulatedDecommissioningPlan.not

@[legal_model] def uraniumMineDecommissionPlan :
    LegalModel (UraniumMineDecommissionPlanFacts → FactStatus) :=
  ⟨{ source := art634p1
     methods := [.literal]
     conclusion := "铀（钍）矿开发利用单位应制定铀（钍）矿退役计划；属于该单位而未制定构成本句义务的违反状态。"
     scopeNote := "本模型仅判断第1句退役计划制定这一私人义务；第2句铀矿退役和监护费用由国家财政预算安排属财政保障安排，未编码为私人义务，也不排除其他条款的资金责任。"
     assumptions := ["是否属于铀（钍）矿开发利用单位、是否制定退役计划分别由外部证据核定。"]
     externalFacts := ["是否属于铀（钍）矿开发利用单位；是否制定铀（钍）矿退役计划。"] },
   uraniumMineDecommissionPlanBreach⟩

theorem uranium_mine_decommission_plan_breach_iff
    (f : UraniumMineDecommissionPlanFacts) :
    uraniumMineDecommissionPlan.expected f = .established ↔
      f.uraniumMineDevelopmentUnit = .established ∧
      f.formulatedDecommissioningPlan = .negated := by
  change uraniumMineDecommissionPlanBreach f = .established ↔ _
  unfold uraniumMineDecommissionPlanBreach
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff]

/-- 退役计划是否制定未核定时，不得推定违反成立。 -/
theorem uranium_mine_decommission_plan_unknown_open
    (f : UraniumMineDecommissionPlanFacts)
    (hu : f.uraniumMineDevelopmentUnit = .established)
    (hp : f.formulatedDecommissioningPlan = .undetermined) :
    uraniumMineDecommissionPlan.expected f = .undetermined := by
  change uraniumMineDecommissionPlanBreach f = .undetermined
  unfold uraniumMineDecommissionPlanBreach
  rw [hu, hp]
  rfl

/-- 已制定退役计划时，本句义务不违反。 -/
theorem uranium_mine_decommission_plan_compliant
    (f : UraniumMineDecommissionPlanFacts)
    (hu : f.uraniumMineDevelopmentUnit = .established)
    (hp : f.formulatedDecommissioningPlan = .established) :
    uraniumMineDecommissionPlan.expected f = .negated := by
  change uraniumMineDecommissionPlanBreach f = .negated
  unfold uraniumMineDecommissionPlanBreach
  rw [hu, hp]
  rfl

/-! ## 第 635 条：源头减量、先进工艺设备与放射性废物产生量控制 -/

@[legal_source] def art635p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 635, "1"⟩
  quotation := "核设施营运单位、核技术利用单位和其他生产经营者、铀（钍）矿和伴生放射性矿开发利用单位，应当合理选择和利用原材料，采用先进的生产工艺和设备，尽量减少放射性废物的产生量。"

@[legal_model] structure WasteMinimizationFacts where
  nuclearFacilityOperator : FactStatus
  nuclearTechUseUnitOrBusiness : FactStatus
  uraniumOrAssociatedMineUnit : FactStatus
  /-- 已合理选择和利用原材料。 -/
  rationallySelectedAndUsedRawMaterials : FactStatus
  /-- 已采用先进的生产工艺和设备。 -/
  adoptedAdvancedProcessesAndEquipment : FactStatus
  /-- 已尽量减少放射性废物产生量。 -/
  minimizedRadioactiveWasteGeneration : FactStatus

@[legal_auxiliary "三值事实组合：第635条第1款三类源头减量义务主体"]
def wasteMinimizationSubject (f : WasteMinimizationFacts) : FactStatus :=
  ((f.nuclearFacilityOperator.or f.nuclearTechUseUnitOrBusiness).or
    f.uraniumOrAssociatedMineUnit)

@[legal_auxiliary "三值事实组合：第635条第1款三项源头减量合规要件"]
def wasteMinimizationCompliance (f : WasteMinimizationFacts) : FactStatus :=
  ((f.rationallySelectedAndUsedRawMaterials.and
    f.adoptedAdvancedProcessesAndEquipment).and
    f.minimizedRadioactiveWasteGeneration)

@[legal_auxiliary "三值事实组合：第635条第1款未完成任一源头减量义务"]
def wasteMinimizationBreach (f : WasteMinimizationFacts) : FactStatus :=
  (wasteMinimizationSubject f).and (wasteMinimizationCompliance f).not

@[legal_model] def wasteMinimization :
    LegalModel (WasteMinimizationFacts → FactStatus) :=
  ⟨{ source := art635p1
     methods := [.literal, .systematic]
     conclusion := "核设施营运单位、核技术利用单位和其他生产经营者、铀（钍）矿和伴生放射性矿开发利用单位，应合理选择和利用原材料、采用先进生产工艺和设备、尽量减少放射性废物产生量；属于任一主体而未完成任一义务构成本款义务的违反状态。"
     scopeNote := "三项要求均为原文明列义务，任一未完成即违反；“先进”“尽量减少”的合理判断标准与可行技术条件由外部证据核定，本模型不自行设定减排比例或数值阈值。第2款放射性废物定义及清洁解控办法授权未另行编码为行为规则。"
     assumptions := ["是否属于三类主体之一、是否合理选择利用原材料、是否采用先进工艺设备、是否尽量减少废物产生量分别由外部证据核定。"]
     externalFacts := ["是否属于核设施营运单位、核技术利用单位和其他生产经营者或铀（钍）矿和伴生放射性矿开发利用单位；是否合理选择和利用原材料；是否采用先进生产工艺和设备；是否尽量减少放射性废物产生量。"] },
   wasteMinimizationBreach⟩

theorem waste_minimization_breach_iff (f : WasteMinimizationFacts) :
    wasteMinimization.expected f = .established ↔
      (f.nuclearFacilityOperator = .established ∨
        f.nuclearTechUseUnitOrBusiness = .established ∨
        f.uraniumOrAssociatedMineUnit = .established) ∧
      (f.rationallySelectedAndUsedRawMaterials = .negated ∨
        f.adoptedAdvancedProcessesAndEquipment = .negated ∨
        f.minimizedRadioactiveWasteGeneration = .negated) := by
  change wasteMinimizationBreach f = .established ↔ _
  unfold wasteMinimizationBreach wasteMinimizationSubject wasteMinimizationCompliance
  simp only [FactStatus.and_eq_established_iff, fs_not_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff]
  grind

/-- 废物产生量是否尽量减少未核定时，不得推定违反成立。 -/
theorem waste_minimization_unknown_generation_open (f : WasteMinimizationFacts)
    (hs : f.nuclearFacilityOperator = .established)
    (h1 : f.rationallySelectedAndUsedRawMaterials = .established)
    (h2 : f.adoptedAdvancedProcessesAndEquipment = .established)
    (h3 : f.minimizedRadioactiveWasteGeneration = .undetermined) :
    wasteMinimization.expected f = .undetermined := by
  change wasteMinimizationBreach f = .undetermined
  unfold wasteMinimizationBreach wasteMinimizationSubject wasteMinimizationCompliance
  rw [hs, h1, h2, h3]
  simp only [fs_or_established_left]
  decide

/-- 三项源头减量义务均完成时，本款违反不成立。 -/
theorem waste_minimization_compliant (f : WasteMinimizationFacts)
    (hs : f.nuclearFacilityOperator = .established)
    (h1 : f.rationallySelectedAndUsedRawMaterials = .established)
    (h2 : f.adoptedAdvancedProcessesAndEquipment = .established)
    (h3 : f.minimizedRadioactiveWasteGeneration = .established) :
    wasteMinimization.expected f = .negated := by
  change wasteMinimizationBreach f = .negated
  unfold wasteMinimizationBreach wasteMinimizationSubject wasteMinimizationCompliance
  rw [hs, h1, h2, h3]
  simp only [fs_or_established_left]
  decide

/-- 不属于三类主体之一时，本款义务不触发。 -/
theorem waste_minimization_non_subject_no_breach (f : WasteMinimizationFacts)
    (h1 : f.nuclearFacilityOperator = .negated)
    (h2 : f.nuclearTechUseUnitOrBusiness = .negated)
    (h3 : f.uraniumOrAssociatedMineUnit = .negated)
    (h4 : f.rationallySelectedAndUsedRawMaterials = .negated)
    (h5 : f.adoptedAdvancedProcessesAndEquipment = .negated)
    (h6 : f.minimizedRadioactiveWasteGeneration = .negated) :
    wasteMinimization.expected f = .negated := by
  change wasteMinimizationBreach f = .negated
  unfold wasteMinimizationBreach wasteMinimizationSubject wasteMinimizationCompliance
  rw [h1, h2, h3, h4, h5, h6]
  decide

/-! ## 第 636 条：放射性废气、废液排放符合规定和标准 -/

@[legal_source] def art636 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 636, "1"⟩
  quotation := "排放放射性废气、废液，应当符合国家放射性污染防治的规定和标准。"

@[legal_model] structure RadioactiveWasteGasLiquidDischargeFacts where
  /-- 排放放射性废气、废液。 -/
  dischargesRadioactiveWasteGasOrLiquid : FactStatus
  /-- 排放符合国家放射性污染防治的规定和标准。 -/
  compliesWithNationalRulesAndStandards : FactStatus

@[legal_auxiliary "三值事实组合：第636条排放放射性废气废液不符合国家规定和标准"]
def radioactiveWasteGasLiquidDischargeBreach
    (f : RadioactiveWasteGasLiquidDischargeFacts) : FactStatus :=
  f.dischargesRadioactiveWasteGasOrLiquid.and f.compliesWithNationalRulesAndStandards.not

@[legal_model] def radioactiveWasteGasLiquidDischarge :
    LegalModel (RadioactiveWasteGasLiquidDischargeFacts → FactStatus) :=
  ⟨{ source := art636
     methods := [.literal]
     conclusion := "排放放射性废气、废液应符合国家放射性污染防治的规定和标准；排放而不符合规定和标准构成本条义务的违反状态。"
     scopeNote := "本模型仅判断排放行为与符合国家规定、标准这一合规要件；具体排放限值、监测方法和达标判定由外部标准规范核定，本模型不自行设定数值阈值。未排放者不落入本条义务。"
     assumptions := ["是否排放放射性废气或废液、排放是否符合国家放射性污染防治规定和标准分别由外部证据核定。"]
     externalFacts := ["是否排放放射性废气、废液；排放是否符合国家放射性污染防治的规定和标准。"] },
   radioactiveWasteGasLiquidDischargeBreach⟩

theorem radioactive_waste_gas_liquid_discharge_breach_iff
    (f : RadioactiveWasteGasLiquidDischargeFacts) :
    radioactiveWasteGasLiquidDischarge.expected f = .established ↔
      f.dischargesRadioactiveWasteGasOrLiquid = .established ∧
      f.compliesWithNationalRulesAndStandards = .negated := by
  change radioactiveWasteGasLiquidDischargeBreach f = .established ↔ _
  unfold radioactiveWasteGasLiquidDischargeBreach
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff]

/-- 是否符合国家规定和标准未核定时，不得推定违反成立。 -/
theorem radioactive_waste_gas_liquid_discharge_unknown_open
    (f : RadioactiveWasteGasLiquidDischargeFacts)
    (hd : f.dischargesRadioactiveWasteGasOrLiquid = .established)
    (hc : f.compliesWithNationalRulesAndStandards = .undetermined) :
    radioactiveWasteGasLiquidDischarge.expected f = .undetermined := by
  change radioactiveWasteGasLiquidDischargeBreach f = .undetermined
  unfold radioactiveWasteGasLiquidDischargeBreach
  rw [hd, hc]
  rfl

/-- 排放符合国家规定和标准时，本条违反不成立。 -/
theorem radioactive_waste_gas_liquid_discharge_compliant
    (f : RadioactiveWasteGasLiquidDischargeFacts)
    (hd : f.dischargesRadioactiveWasteGasOrLiquid = .established)
    (hc : f.compliesWithNationalRulesAndStandards = .established) :
    radioactiveWasteGasLiquidDischarge.expected f = .negated := by
  change radioactiveWasteGasLiquidDischargeBreach f = .negated
  unfold radioactiveWasteGasLiquidDischargeBreach
  rw [hd, hc]
  rfl

/-- 未排放放射性废气、废液时，本条义务不触发。 -/
theorem radioactive_waste_gas_liquid_discharge_non_discharge_no_breach
    (f : RadioactiveWasteGasLiquidDischargeFacts)
    (hd : f.dischargesRadioactiveWasteGasOrLiquid = .negated) :
    radioactiveWasteGasLiquidDischarge.expected f = .negated := by
  change radioactiveWasteGasLiquidDischargeBreach f = .negated
  unfold radioactiveWasteGasLiquidDischargeBreach
  rw [hd]
  rfl

/-! ## 第 637 条：放射性核素排放量申请与排放计量结果定期报告 -/

@[legal_source] def art637 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 637, "1"⟩
  quotation := "产生放射性废气、废液的单位排放符合国家放射性污染防治的规定和标准的放射性废气、废液，应当向审批生态环境影响报告书、生态环境影响报告表的生态环境主管部门申请放射性核素排放量，并定期报告排放计量结果。"

@[legal_model] structure RadionuclideDischargeFacts where
  /-- 属于产生放射性废气、废液的单位。 -/
  producesRadioactiveWasteGasOrLiquid : FactStatus
  /-- 排放符合国家放射性污染防治规定和标准的放射性废气、废液。 -/
  dischargeMeetsNationalRulesAndStandards : FactStatus
  /-- 已向审批环评报告书、报告表的生态环境主管部门申请放射性核素排放量。 -/
  appliedForRadionuclideDischargeAmount : FactStatus
  /-- 已定期报告排放计量结果。 -/
  reportsMeasurementResultsPeriodically : FactStatus

@[legal_auxiliary "三值事实组合：第637条产生单位排放达标废气废液的触发要件"]
def radionuclideDischargeDuty (f : RadionuclideDischargeFacts) : FactStatus :=
  f.producesRadioactiveWasteGasOrLiquid.and
    f.dischargeMeetsNationalRulesAndStandards

@[legal_auxiliary "三值事实组合：第637条申请排放量与定期报告合规要件"]
def radionuclideDischargeCompliance (f : RadionuclideDischargeFacts) : FactStatus :=
  f.appliedForRadionuclideDischargeAmount.and
    f.reportsMeasurementResultsPeriodically

@[legal_auxiliary "三值事实组合：第637条未申请排放量或未定期报告计量结果"]
def radionuclideDischargeBreach (f : RadionuclideDischargeFacts) : FactStatus :=
  (radionuclideDischargeDuty f).and (radionuclideDischargeCompliance f).not

@[legal_model] def radionuclideDischarge :
    LegalModel (RadionuclideDischargeFacts → FactStatus) :=
  ⟨{ source := art637
     methods := [.literal, .systematic]
     conclusion := "产生放射性废气、废液的单位排放符合国家放射性污染防治规定和标准的放射性废气、废液，应向审批生态环境影响报告书、报告表的生态环境主管部门申请放射性核素排放量，并定期报告排放计量结果；未申请排放量或未定期报告计量结果构成本条义务的违反状态。"
     scopeNote := "本模型按原文条件，将“排放符合国家放射性污染防治的规定和标准”作为本句申请与报告义务的触发要件；排放不符合规定或标准的情形不触发本句义务，但可能适用第636、638条等其他条款，故不表示非达标排放不受规制。申请机关限定为审批报告书、报告表的生态环境主管部门；具体申请程序和报告周期由外部规范核定。"
     assumptions := ["是否产生放射性废气废液、排放是否符合国家规定和标准、是否申请排放量、是否定期报告计量结果分别由外部证据核定。"]
     externalFacts := ["是否属于产生放射性废气、废液的单位；排放是否符合国家放射性污染防治的规定和标准；是否向审批环评报告书或报告表的生态环境主管部门申请放射性核素排放量；是否定期报告排放计量结果。"] },
   radionuclideDischargeBreach⟩

theorem radionuclide_discharge_breach_iff (f : RadionuclideDischargeFacts) :
    radionuclideDischarge.expected f = .established ↔
      f.producesRadioactiveWasteGasOrLiquid = .established ∧
      f.dischargeMeetsNationalRulesAndStandards = .established ∧
      (f.appliedForRadionuclideDischargeAmount = .negated ∨
        f.reportsMeasurementResultsPeriodically = .negated) := by
  change radionuclideDischargeBreach f = .established ↔ _
  unfold radionuclideDischargeBreach radionuclideDischargeDuty radionuclideDischargeCompliance
  simp only [FactStatus.and_eq_established_iff, fs_not_eq_established_iff,
    fs_and_eq_negated_iff]
  grind

/-- 按原文条件，非达标排放不触发本句申请与报告义务；其他条款责任另行判断。 -/
theorem radionuclide_discharge_noncompliant_discharge_not_triggered
    (f : RadionuclideDischargeFacts)
    (hp : f.producesRadioactiveWasteGasOrLiquid = .established)
    (hc : f.dischargeMeetsNationalRulesAndStandards = .negated)
    (ha : f.appliedForRadionuclideDischargeAmount = .negated)
    (hr : f.reportsMeasurementResultsPeriodically = .negated) :
    radionuclideDischarge.expected f = .negated := by
  change radionuclideDischargeBreach f = .negated
  unfold radionuclideDischargeBreach radionuclideDischargeDuty radionuclideDischargeCompliance
  rw [hp, hc, ha, hr]
  decide

/-- 排放是否符合国家规定和标准未核定时，本句义务是否触发及违反均保持未定。 -/
theorem radionuclide_discharge_unknown_compliance_open (f : RadionuclideDischargeFacts)
    (hp : f.producesRadioactiveWasteGasOrLiquid = .established)
    (hc : f.dischargeMeetsNationalRulesAndStandards = .undetermined)
    (ha : f.appliedForRadionuclideDischargeAmount = .established)
    (hr : f.reportsMeasurementResultsPeriodically = .undetermined) :
    radionuclideDischarge.expected f = .undetermined := by
  change radionuclideDischargeBreach f = .undetermined
  unfold radionuclideDischargeBreach radionuclideDischargeDuty radionuclideDischargeCompliance
  rw [hp, hc, ha, hr]
  decide

/-- 定期报告计量结果情况未核定时，不得推定违反成立。 -/
theorem radionuclide_discharge_unknown_report_open (f : RadionuclideDischargeFacts)
    (hp : f.producesRadioactiveWasteGasOrLiquid = .established)
    (hc : f.dischargeMeetsNationalRulesAndStandards = .established)
    (ha : f.appliedForRadionuclideDischargeAmount = .established)
    (hr : f.reportsMeasurementResultsPeriodically = .undetermined) :
    radionuclideDischarge.expected f = .undetermined := by
  change radionuclideDischargeBreach f = .undetermined
  unfold radionuclideDischargeBreach radionuclideDischargeDuty radionuclideDischargeCompliance
  rw [hp, hc, ha, hr]
  decide

/-- 已申请排放量并定期报告计量结果时，本条义务不违反。 -/
theorem radionuclide_discharge_compliant (f : RadionuclideDischargeFacts)
    (hp : f.producesRadioactiveWasteGasOrLiquid = .established)
    (hc : f.dischargeMeetsNationalRulesAndStandards = .established)
    (ha : f.appliedForRadionuclideDischargeAmount = .established)
    (hr : f.reportsMeasurementResultsPeriodically = .established) :
    radionuclideDischarge.expected f = .negated := by
  change radionuclideDischargeBreach f = .negated
  unfold radionuclideDischargeBreach radionuclideDischargeDuty radionuclideDischargeCompliance
  rw [hp, hc, ha, hr]
  decide

/-! ## 第 638 条：放射性废液处理贮存、转化为固体废物、排放方式与禁止方式 -/

@[legal_source] def art638p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 638, "1"⟩
  quotation := "产生放射性废液的单位，应当按照国家放射性污染防治的规定和标准的要求，对不得排放的放射性废液进行处理或者贮存。不能经净化或者贮存衰变达到国家放射性污染防治的规定和标准要求的放射性废液，应当使其转变为符合处置要求的稳定的、标准化的放射性固体废物。"

@[legal_model] structure WasteLiquidTreatmentFacts where
  /-- 属于产生放射性废液的单位。 -/
  producesRadioactiveWasteLiquid : FactStatus
  /-- 产生不得排放的放射性废液。 -/
  wasteLiquidNotPermittedToDischarge : FactStatus
  /-- 已按国家规定和标准要求对不得排放的放射性废液进行处理或者贮存。 -/
  treatedOrStoredNonDischargeableWasteLiquid : FactStatus
  /-- 废液不能经净化或者贮存衰变达到国家规定和标准要求。 -/
  cannotMeetStandardsByPurificationOrStorageDecay : FactStatus
  /-- 已使其转变为符合处置要求的稳定的、标准化的放射性固体废物。 -/
  convertedToStableStandardizedSolidWaste : FactStatus

@[legal_auxiliary "三值事实组合：第638条第1款前句不得排放废液未处理或贮存"]
def wasteLiquidTreatmentBreach (f : WasteLiquidTreatmentFacts) : FactStatus :=
  ((f.producesRadioactiveWasteLiquid.and f.wasteLiquidNotPermittedToDischarge).and
    f.treatedOrStoredNonDischargeableWasteLiquid.not)

@[legal_auxiliary "三值事实组合：第638条第1款后句不能达标废液未转化为稳定标准化固体废物"]
def wasteLiquidConversionBreach (f : WasteLiquidTreatmentFacts) : FactStatus :=
  ((f.producesRadioactiveWasteLiquid.and
    f.cannotMeetStandardsByPurificationOrStorageDecay).and
    f.convertedToStableStandardizedSolidWaste.not)

@[legal_model] def wasteLiquidTreatment :
    LegalModel (WasteLiquidTreatmentFacts → FactStatus) :=
  ⟨{ source := art638p1
     methods := [.literal]
     conclusion := "产生放射性废液的单位，应按照国家放射性污染防治规定和标准的要求，对不得排放的放射性废液进行处理或者贮存；产生不得排放废液而未处理或贮存，构成本句义务的违反状态。"
     scopeNote := "本模型仅编码第1款前句对不得排放废液的处理或者贮存义务；“处理或者贮存”为原文并列路径，具体技术标准和何种废液不得排放由外部规范核定。第1款后句转化义务另设模型。"
     assumptions := ["是否产生放射性废液、是否属于不得排放的废液、是否已处理或贮存分别由外部证据核定。"]
     externalFacts := ["是否产生放射性废液；是否属于不得排放的放射性废液；是否按国家规定和标准要求进行处理或贮存。"] },
   wasteLiquidTreatmentBreach⟩

@[legal_model] def wasteLiquidConversion :
    LegalModel (WasteLiquidTreatmentFacts → FactStatus) :=
  ⟨{ source := art638p1
     methods := [.literal]
     conclusion := "不能经净化或者贮存衰变达到国家放射性污染防治规定和标准要求的放射性废液，应使其转变为符合处置要求的稳定的、标准化的放射性固体废物；未完成转化构成本句义务的违反状态。"
     scopeNote := "本模型仅编码第1款后句不能达标废液的转化义务；“符合处置要求的稳定的、标准化”的具体指标由外部规范核定，不自行设定数值。前句处理贮存义务另设模型。"
     assumptions := ["是否产生放射性废液、是否不能经净化或贮存衰变达标、是否转化为稳定标准化固体废物分别由外部证据核定。"]
     externalFacts := ["是否产生放射性废液；是否不能经净化或贮存衰变达到国家规定和标准要求；是否使其转变为符合处置要求的稳定的、标准化的放射性固体废物。"] },
   wasteLiquidConversionBreach⟩

theorem waste_liquid_treatment_breach_iff (f : WasteLiquidTreatmentFacts) :
    wasteLiquidTreatment.expected f = .established ↔
      f.producesRadioactiveWasteLiquid = .established ∧
      f.wasteLiquidNotPermittedToDischarge = .established ∧
      f.treatedOrStoredNonDischargeableWasteLiquid = .negated := by
  change wasteLiquidTreatmentBreach f = .established ↔ _
  unfold wasteLiquidTreatmentBreach
  simp only [fs_and3_established_iff, fs_not_eq_established_iff]

/-- 处理或者贮存情况未核定时，不得推定前句义务违反成立。 -/
theorem waste_liquid_treatment_unknown_open (f : WasteLiquidTreatmentFacts)
    (hp : f.producesRadioactiveWasteLiquid = .established)
    (hn : f.wasteLiquidNotPermittedToDischarge = .established)
    (ht : f.treatedOrStoredNonDischargeableWasteLiquid = .undetermined) :
    wasteLiquidTreatment.expected f = .undetermined := by
  change wasteLiquidTreatmentBreach f = .undetermined
  unfold wasteLiquidTreatmentBreach
  rw [hp, hn, ht]
  decide

/-- 已对不得排放废液处理或者贮存时，前句义务不违反。 -/
theorem waste_liquid_treatment_compliant (f : WasteLiquidTreatmentFacts)
    (hp : f.producesRadioactiveWasteLiquid = .established)
    (hn : f.wasteLiquidNotPermittedToDischarge = .established)
    (ht : f.treatedOrStoredNonDischargeableWasteLiquid = .established) :
    wasteLiquidTreatment.expected f = .negated := by
  change wasteLiquidTreatmentBreach f = .negated
  unfold wasteLiquidTreatmentBreach
  rw [hp, hn, ht]
  decide

/-- 不属于不得排放废液时，前句义务不触发。 -/
theorem waste_liquid_treatment_dischargeable_no_breach (f : WasteLiquidTreatmentFacts)
    (hp : f.producesRadioactiveWasteLiquid = .established)
    (hn : f.wasteLiquidNotPermittedToDischarge = .negated)
    (ht : f.treatedOrStoredNonDischargeableWasteLiquid = .negated) :
    wasteLiquidTreatment.expected f = .negated := by
  change wasteLiquidTreatmentBreach f = .negated
  unfold wasteLiquidTreatmentBreach
  rw [hp, hn, ht]
  decide

theorem waste_liquid_conversion_breach_iff (f : WasteLiquidTreatmentFacts) :
    wasteLiquidConversion.expected f = .established ↔
      f.producesRadioactiveWasteLiquid = .established ∧
      f.cannotMeetStandardsByPurificationOrStorageDecay = .established ∧
      f.convertedToStableStandardizedSolidWaste = .negated := by
  change wasteLiquidConversionBreach f = .established ↔ _
  unfold wasteLiquidConversionBreach
  simp only [fs_and3_established_iff, fs_not_eq_established_iff]

/-- 转化为稳定标准化固体废物情况未核定时，不得推定后句义务违反成立。 -/
theorem waste_liquid_conversion_unknown_open (f : WasteLiquidTreatmentFacts)
    (hp : f.producesRadioactiveWasteLiquid = .established)
    (hc : f.cannotMeetStandardsByPurificationOrStorageDecay = .established)
    (hv : f.convertedToStableStandardizedSolidWaste = .undetermined) :
    wasteLiquidConversion.expected f = .undetermined := by
  change wasteLiquidConversionBreach f = .undetermined
  unfold wasteLiquidConversionBreach
  rw [hp, hc, hv]
  decide

/-- 已完成稳定标准化固体废物转化时，后句义务不违反。 -/
theorem waste_liquid_conversion_compliant (f : WasteLiquidTreatmentFacts)
    (hp : f.producesRadioactiveWasteLiquid = .established)
    (hc : f.cannotMeetStandardsByPurificationOrStorageDecay = .established)
    (hv : f.convertedToStableStandardizedSolidWaste = .established) :
    wasteLiquidConversion.expected f = .negated := by
  change wasteLiquidConversionBreach f = .negated
  unfold wasteLiquidConversionBreach
  rw [hp, hc, hv]
  decide

/-- 能够经净化或者贮存衰变达标时，不触发后句转化义务。 -/
theorem waste_liquid_conversion_can_meet_no_breach (f : WasteLiquidTreatmentFacts)
    (hp : f.producesRadioactiveWasteLiquid = .established)
    (hc : f.cannotMeetStandardsByPurificationOrStorageDecay = .negated)
    (hv : f.convertedToStableStandardizedSolidWaste = .negated) :
    wasteLiquidConversion.expected f = .negated := by
  change wasteLiquidConversionBreach f = .negated
  unfold wasteLiquidConversionBreach
  rw [hp, hc, hv]
  decide

@[legal_source] def art638p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 638, "2"⟩
  quotation := "产生放射性废液的单位，排放符合国家放射性污染防治的规定和标准的放射性废液，应当采用符合国务院生态环境主管部门规定的排放方式。"

@[legal_model] structure WasteLiquidDischargeMethodFacts where
  producesRadioactiveWasteLiquid : FactStatus
  /-- 排放符合国家放射性污染防治规定和标准的放射性废液。 -/
  dischargesCompliantRadioactiveWasteLiquid : FactStatus
  /-- 采用符合国务院生态环境主管部门规定的排放方式。 -/
  usesMinistryPrescribedDischargeMethod : FactStatus

@[legal_auxiliary "三值事实组合：第638条第2款达标排放废液未采用规定排放方式"]
def wasteLiquidDischargeMethodBreach (f : WasteLiquidDischargeMethodFacts) : FactStatus :=
  f.dischargesCompliantRadioactiveWasteLiquid.and
    f.usesMinistryPrescribedDischargeMethod.not

@[legal_model] def wasteLiquidDischargeMethod :
    LegalModel (WasteLiquidDischargeMethodFacts → FactStatus) :=
  ⟨{ source := art638p2
     methods := [.literal, .systematic]
     conclusion := "产生放射性废液的单位排放符合国家放射性污染防治规定和标准的放射性废液，应采用符合国务院生态环境主管部门规定的排放方式；达标排放而未采用规定排放方式构成本款义务的违反状态。"
     scopeNote := "本模型按原文条件，以排放符合国家规定和标准的放射性废液为触发要件；排放方式由国务院生态环境主管部门规定，本模型不自行设定方式类型。前款处理贮存转化义务与第3款禁止方式另设模型。"
     assumptions := ["是否产生放射性废液、是否排放符合国家规定和标准的废液、是否采用主管部门规定排放方式分别由外部证据核定。"]
     externalFacts := ["是否产生放射性废液；是否排放符合国家放射性污染防治规定和标准的放射性废液；是否采用国务院生态环境主管部门规定的排放方式。"] },
   wasteLiquidDischargeMethodBreach⟩

theorem waste_liquid_discharge_method_breach_iff
    (f : WasteLiquidDischargeMethodFacts) :
    wasteLiquidDischargeMethod.expected f = .established ↔
      f.dischargesCompliantRadioactiveWasteLiquid = .established ∧
      f.usesMinistryPrescribedDischargeMethod = .negated := by
  change wasteLiquidDischargeMethodBreach f = .established ↔ _
  unfold wasteLiquidDischargeMethodBreach
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff]

/-- 排放方式是否符合主管部门规定未核定时，不得推定违反成立。 -/
theorem waste_liquid_discharge_method_unknown_open
    (f : WasteLiquidDischargeMethodFacts)
    (hd : f.dischargesCompliantRadioactiveWasteLiquid = .established)
    (hm : f.usesMinistryPrescribedDischargeMethod = .undetermined) :
    wasteLiquidDischargeMethod.expected f = .undetermined := by
  change wasteLiquidDischargeMethodBreach f = .undetermined
  unfold wasteLiquidDischargeMethodBreach
  rw [hd, hm]
  rfl

/-- 已采用规定排放方式时，本款义务不违反。 -/
theorem waste_liquid_discharge_method_compliant
    (f : WasteLiquidDischargeMethodFacts)
    (hd : f.dischargesCompliantRadioactiveWasteLiquid = .established)
    (hm : f.usesMinistryPrescribedDischargeMethod = .established) :
    wasteLiquidDischargeMethod.expected f = .negated := by
  change wasteLiquidDischargeMethodBreach f = .negated
  unfold wasteLiquidDischargeMethodBreach
  rw [hd, hm]
  rfl

@[legal_source] def art638p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 638, "3"⟩
  quotation := "禁止通过渗井、渗坑、天然裂隙、溶洞或者国家禁止的其他方式排放放射性废液。"

@[legal_model] structure ProhibitedWasteLiquidDischargeFacts where
  throughSeepageWell : FactStatus
  throughSeepagePit : FactStatus
  throughNaturalFissure : FactStatus
  throughCave : FactStatus
  /-- 通过国家禁止的其他方式排放放射性废液。 -/
  throughOtherStateProhibitedMethod : FactStatus

@[legal_auxiliary "三值事实组合：第638条第3款四类明列方式及“国家禁止的其他方式”"]
def prohibitedWasteLiquidDischarge (f : ProhibitedWasteLiquidDischargeFacts) : FactStatus :=
  ((((f.throughSeepageWell.or f.throughSeepagePit).or f.throughNaturalFissure).or
    f.throughCave).or f.throughOtherStateProhibitedMethod)

@[legal_model] def prohibitedWasteLiquidDischargeModel :
    LegalModel (ProhibitedWasteLiquidDischargeFacts → FactStatus) :=
  ⟨{ source := art638p3
     methods := [.literal, .systematic]
     conclusion := "禁止通过渗井、渗坑、天然裂隙、溶洞或者国家禁止的其他方式排放放射性废液；实施任一明列方式或国家禁止的其他方式即构成禁止违反。"
     scopeNote := "渗井、渗坑、天然裂隙、溶洞四类方式为原文明列，“国家禁止的其他方式”为开放兜底，本模型单列该事实以保留开放范围，不将其封闭为四类；其他方式是否属于国家禁止由外部规范与个案事实核定。本款禁止不限于达标或非达标废液。"
     assumptions := ["是否通过渗井、渗坑、天然裂隙、溶洞或国家禁止的其他方式排放放射性废液分别由外部证据核定。"]
     externalFacts := ["是否通过渗井排放；是否通过渗坑排放；是否通过天然裂隙排放；是否通过溶洞排放；是否通过国家禁止的其他方式排放放射性废液。"] },
   prohibitedWasteLiquidDischarge⟩

theorem prohibited_waste_liquid_discharge_iff
    (f : ProhibitedWasteLiquidDischargeFacts) :
    prohibitedWasteLiquidDischargeModel.expected f = .established ↔
      f.throughSeepageWell = .established ∨
        f.throughSeepagePit = .established ∨
        f.throughNaturalFissure = .established ∨
        f.throughCave = .established ∨
        f.throughOtherStateProhibitedMethod = .established := by
  change prohibitedWasteLiquidDischarge f = .established ↔ _
  unfold prohibitedWasteLiquidDischarge
  simp only [fs_or_eq_established_iff]
  grind

/-- “国家禁止的其他方式”作为开放兜底亦落入禁止范围。 -/
theorem prohibited_waste_liquid_other_method_covered
    (f : ProhibitedWasteLiquidDischargeFacts)
    (h1 : f.throughSeepageWell = .negated)
    (h2 : f.throughSeepagePit = .negated)
    (h3 : f.throughNaturalFissure = .negated)
    (h4 : f.throughCave = .negated)
    (h5 : f.throughOtherStateProhibitedMethod = .established) :
    prohibitedWasteLiquidDischargeModel.expected f = .established := by
  change prohibitedWasteLiquidDischarge f = .established
  unfold prohibitedWasteLiquidDischarge
  rw [h1, h2, h3, h4, h5]
  decide

/-- 其他方式是否属于国家禁止未核定时，不得推定禁止违反成立。 -/
theorem prohibited_waste_liquid_unknown_other_method_open
    (f : ProhibitedWasteLiquidDischargeFacts)
    (h1 : f.throughSeepageWell = .negated)
    (h2 : f.throughSeepagePit = .negated)
    (h3 : f.throughNaturalFissure = .negated)
    (h4 : f.throughCave = .negated)
    (h5 : f.throughOtherStateProhibitedMethod = .undetermined) :
    prohibitedWasteLiquidDischargeModel.expected f = .undetermined := by
  change prohibitedWasteLiquidDischarge f = .undetermined
  unfold prohibitedWasteLiquidDischarge
  rw [h1, h2, h3, h4, h5]
  decide

/-- 未通过任一明列或国家禁止的其他方式排放时，禁止不成立。 -/
theorem prohibited_waste_liquid_all_negated_no_breach
    (f : ProhibitedWasteLiquidDischargeFacts)
    (h1 : f.throughSeepageWell = .negated)
    (h2 : f.throughSeepagePit = .negated)
    (h3 : f.throughNaturalFissure = .negated)
    (h4 : f.throughCave = .negated)
    (h5 : f.throughOtherStateProhibitedMethod = .negated) :
    prohibitedWasteLiquidDischargeModel.expected f = .negated := by
  change prohibitedWasteLiquidDischarge f = .negated
  unfold prohibitedWasteLiquidDischarge
  rw [h1, h2, h3, h4, h5]
  decide

/-! ## 第 640 条：放射性固体废物处置场所选址规划与地方政府支持 -/

@[legal_source] def art640p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 640, "1"⟩
  quotation := "国务院核工业主管部门会同国务院生态环境主管部门根据地质条件和放射性固体废物处置的需要，在生态环境影响评价的基础上，依法组织编制放射性固体废物处置场所选址规划，报国务院批准后实施。"

@[legal_model] structure DisposalSitingPlanFacts where
  /-- 国务院核工业主管部门会同国务院生态环境主管部门实施。 -/
  jointStateCouncilDepartments : FactStatus
  /-- 根据地质条件和处置需要并在生态环境影响评价基础上编制。 -/
  basedOnGeologyDisposalNeedAndEIA : FactStatus
  /-- 已组织编制放射性固体废物处置场所选址规划。 -/
  compiledSitingPlan : FactStatus
  /-- 已报国务院批准。 -/
  submittedForStateCouncilApproval : FactStatus
  /-- 经国务院批准后实施。 -/
  implementedAfterStateCouncilApproval : FactStatus

@[legal_auxiliary "三值事实组合：第640条第1款选址规划依据、编制、报批与实施合规要件"]
def disposalSitingPlanCompliance (f : DisposalSitingPlanFacts) : FactStatus :=
  (((f.basedOnGeologyDisposalNeedAndEIA.and f.compiledSitingPlan).and
    f.submittedForStateCouncilApproval).and f.implementedAfterStateCouncilApproval)

@[legal_auxiliary "三值事实组合：第640条第1款主管部门未按法定依据编制报批或实施选址规划"]
def disposalSitingPlanBreach (f : DisposalSitingPlanFacts) : FactStatus :=
  f.jointStateCouncilDepartments.and (disposalSitingPlanCompliance f).not

@[legal_model] def disposalSitingPlan :
    LegalModel (DisposalSitingPlanFacts → FactStatus) :=
  ⟨{ source := art640p1
     methods := [.literal, .systematic]
     conclusion := "国务院核工业主管部门会同国务院生态环境主管部门，应根据地质条件和处置需要、在生态环境影响评价基础上，依法组织编制放射性固体废物处置场所选址规划，报国务院批准后实施；两主管部门未完成任一法定依据、编制、报批或实施要求，构成相应职责的违反状态。"
     scopeNote := "本模型编码第1款两主管部门共同组织编制、报国务院批准后实施的公权力职责，并以“根据地质条件、处置需要和环境影响评价基础”为法定依据要件；具体选址技术条件、规划内容与批准程序由外部规范核定。本模型不将规划编制职责转为私人义务。"
     assumptions := ["是否属于国务院核工业主管部门会同国务院生态环境主管部门、是否基于法定依据、是否编制规划、是否报国务院批准并实施分别由外部证据核定。"]
     externalFacts := ["是否由国务院核工业主管部门会同国务院生态环境主管部门实施；是否根据地质条件和处置需要并在生态环境影响评价基础上编制；是否组织编制选址规划；是否报国务院批准；是否经批准后实施。"] },
   disposalSitingPlanBreach⟩

theorem disposal_siting_plan_breach_iff (f : DisposalSitingPlanFacts) :
    disposalSitingPlan.expected f = .established ↔
      f.jointStateCouncilDepartments = .established ∧
      (f.basedOnGeologyDisposalNeedAndEIA = .negated ∨
        f.compiledSitingPlan = .negated ∨
        f.submittedForStateCouncilApproval = .negated ∨
        f.implementedAfterStateCouncilApproval = .negated) := by
  change disposalSitingPlanBreach f = .established ↔ _
  unfold disposalSitingPlanBreach disposalSitingPlanCompliance
  simp only [FactStatus.and_eq_established_iff, fs_not_eq_established_iff,
    fs_and_eq_negated_iff]
  grind

/-- 国务院批准情况未核定时，不得推定主管部门职责违反成立。 -/
theorem disposal_siting_plan_unknown_approval_open (f : DisposalSitingPlanFacts)
    (hd : f.jointStateCouncilDepartments = .established)
    (hb : f.basedOnGeologyDisposalNeedAndEIA = .established)
    (hc : f.compiledSitingPlan = .established)
    (hs : f.submittedForStateCouncilApproval = .undetermined)
    (hi : f.implementedAfterStateCouncilApproval = .established) :
    disposalSitingPlan.expected f = .undetermined := by
  change disposalSitingPlanBreach f = .undetermined
  unfold disposalSitingPlanBreach disposalSitingPlanCompliance
  rw [hd, hb, hc, hs, hi]
  decide

/-- 已依法编制、报批并实施选址规划时，主管部门职责不违反。 -/
theorem disposal_siting_plan_compliant (f : DisposalSitingPlanFacts)
    (hd : f.jointStateCouncilDepartments = .established)
    (hb : f.basedOnGeologyDisposalNeedAndEIA = .established)
    (hc : f.compiledSitingPlan = .established)
    (hs : f.submittedForStateCouncilApproval = .established)
    (hi : f.implementedAfterStateCouncilApproval = .established) :
    disposalSitingPlan.expected f = .negated := by
  change disposalSitingPlanBreach f = .negated
  unfold disposalSitingPlanBreach disposalSitingPlanCompliance
  rw [hd, hb, hc, hs, hi]
  decide

@[legal_source] def art640p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 640, "2"⟩
  quotation := "有关地方人民政府应当根据放射性固体废物处置场所选址规划，提供放射性固体废物处置场所的建设用地，并采取有效措施支持放射性固体废物的处置。"

@[legal_model] structure LocalGovernmentDisposalSupportFacts where
  /-- 主体为有关地方人民政府。 -/
  localPeopleGovernment : FactStatus
  /-- 放射性固体废物处置场所选址规划已经存在。 -/
  sitingPlanExists : FactStatus
  /-- 已提供处置场所建设用地。 -/
  providedConstructionLand : FactStatus
  /-- 已采取有效措施支持放射性固体废物处置。 -/
  tookEffectiveSupportMeasures : FactStatus

@[legal_auxiliary "三值事实组合：第640条第2款提供建设用地与支持措施合规要件"]
def localGovernmentDisposalCompliance (f : LocalGovernmentDisposalSupportFacts) :
    FactStatus :=
  f.providedConstructionLand.and f.tookEffectiveSupportMeasures

@[legal_auxiliary "三值事实组合：第640条第2款地方政府未提供建设用地或未采取支持措施"]
def localGovernmentDisposalBreach (f : LocalGovernmentDisposalSupportFacts) : FactStatus :=
  ((f.localPeopleGovernment.and f.sitingPlanExists).and
    (localGovernmentDisposalCompliance f).not)

@[legal_model] def localGovernmentDisposalSupport :
    LegalModel (LocalGovernmentDisposalSupportFacts → FactStatus) :=
  ⟨{ source := art640p2
     methods := [.literal, .systematic]
     conclusion := "有关地方人民政府应根据放射性固体废物处置场所选址规划，提供处置场所建设用地，并采取有效措施支持放射性固体废物处置；在选址规划存在时未提供建设用地或未采取有效措施支持，构成相应职责的违反状态。"
     scopeNote := "本模型编码第2款有关地方人民政府提供建设用地与采取支持措施两项职责，并以选址规划存在为适用前提；“有关地方人民政府”的具体范围、土地供应程序与支持措施有效性由外部规范及个案事实核定。"
     assumptions := ["主体是否为有关地方人民政府、选址规划是否存在、是否提供建设用地、是否采取有效支持措施分别由外部证据核定。"]
     externalFacts := ["是否属于有关地方人民政府；放射性固体废物处置场所选址规划是否存在；是否提供处置场所建设用地；是否采取有效措施支持放射性固体废物处置。"] },
   localGovernmentDisposalBreach⟩

theorem local_government_disposal_breach_iff
    (f : LocalGovernmentDisposalSupportFacts) :
    localGovernmentDisposalSupport.expected f = .established ↔
      f.localPeopleGovernment = .established ∧
      f.sitingPlanExists = .established ∧
      (f.providedConstructionLand = .negated ∨
        f.tookEffectiveSupportMeasures = .negated) := by
  change localGovernmentDisposalBreach f = .established ↔ _
  unfold localGovernmentDisposalBreach localGovernmentDisposalCompliance
  simp only [FactStatus.and_eq_established_iff, fs_not_eq_established_iff,
    fs_and_eq_negated_iff]
  grind

/-- 支持措施是否有效采取未核定时，不得推定地方政府职责违反成立。 -/
theorem local_government_disposal_unknown_open
    (f : LocalGovernmentDisposalSupportFacts)
    (hg : f.localPeopleGovernment = .established)
    (hp : f.sitingPlanExists = .established)
    (hl : f.providedConstructionLand = .established)
    (hs : f.tookEffectiveSupportMeasures = .undetermined) :
    localGovernmentDisposalSupport.expected f = .undetermined := by
  change localGovernmentDisposalBreach f = .undetermined
  unfold localGovernmentDisposalBreach localGovernmentDisposalCompliance
  rw [hg, hp, hl, hs]
  decide

/-- 已提供建设用地并采取有效措施支持时，地方政府职责不违反。 -/
theorem local_government_disposal_compliant
    (f : LocalGovernmentDisposalSupportFacts)
    (hg : f.localPeopleGovernment = .established)
    (hp : f.sitingPlanExists = .established)
    (hl : f.providedConstructionLand = .established)
    (hs : f.tookEffectiveSupportMeasures = .established) :
    localGovernmentDisposalSupport.expected f = .negated := by
  change localGovernmentDisposalBreach f = .negated
  unfold localGovernmentDisposalBreach localGovernmentDisposalCompliance
  rw [hg, hp, hl, hs]
  decide

/-- 选址规划不存在时，本款提供用地与支持义务不触发。 -/
theorem local_government_disposal_no_plan_no_breach
    (f : LocalGovernmentDisposalSupportFacts)
    (hg : f.localPeopleGovernment = .established)
    (hp : f.sitingPlanExists = .negated)
    (hl : f.providedConstructionLand = .negated)
    (hs : f.tookEffectiveSupportMeasures = .negated) :
    localGovernmentDisposalSupport.expected f = .negated := by
  change localGovernmentDisposalBreach f = .negated
  unfold localGovernmentDisposalBreach localGovernmentDisposalCompliance
  rw [hg, hp, hl, hs]
  decide

/-! ## 第 641 条：放射性固体废物处理、送交处置与承担处置费用 -/

@[legal_source] def art641p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 641, "1"⟩
  quotation := "产生放射性固体废物的单位，应当按照国务院生态环境主管部门的规定，对其产生的放射性固体废物进行处理后，送交放射性废物处置单位处置，并承担处置费用。"

@[legal_model] structure RadioactiveSolidWasteDisposalFacts where
  /-- 属于产生放射性固体废物的单位。 -/
  producesRadioactiveSolidWaste : FactStatus
  /-- 已按规定处理其产生的放射性固体废物。 -/
  treatedPerMinistryRules : FactStatus
  /-- 处理后已送交放射性废物处置单位处置。 -/
  sentToRadioactiveWasteDisposalUnitAfterTreatment : FactStatus
  /-- 已承担处置费用。 -/
  bearsDisposalCosts : FactStatus

@[legal_auxiliary "三值事实组合：第641条第1款处理、送交处置与承担费用合规要件"]
def radioactiveSolidWasteDisposalCompliance
    (f : RadioactiveSolidWasteDisposalFacts) : FactStatus :=
  ((f.treatedPerMinistryRules.and f.sentToRadioactiveWasteDisposalUnitAfterTreatment).and
    f.bearsDisposalCosts)

@[legal_auxiliary "三值事实组合：第641条第1款未处理、未送交处置或未承担处置费用"]
def radioactiveSolidWasteDisposalBreach
    (f : RadioactiveSolidWasteDisposalFacts) : FactStatus :=
  f.producesRadioactiveSolidWaste.and
    (radioactiveSolidWasteDisposalCompliance f).not

@[legal_model] def radioactiveSolidWasteDisposal :
    LegalModel (RadioactiveSolidWasteDisposalFacts → FactStatus) :=
  ⟨{ source := art641p1
     methods := [.literal]
     conclusion := "产生放射性固体废物的单位，应按国务院生态环境主管部门规定对其产生的放射性固体废物进行处理后，送交放射性废物处置单位处置，并承担处置费用；未处理、未送交处置或未承担处置费用，构成本款义务的违反状态。"
     scopeNote := "本模型编码第1款处理、送交处置与承担处置费用三项义务，任一未满足即违反；“按照国务院生态环境主管部门的规定”的具体处理要求与处置单位资质由外部规范及证据核定。第2款处置费用收取和使用管理办法授权未编码为私人义务。"
     assumptions := ["是否属于产生放射性固体废物的单位、是否按规定处理、是否送交处置单位、是否承担处置费用分别由外部证据核定。"]
     externalFacts := ["是否属于产生放射性固体废物的单位；是否按国务院生态环境主管部门规定处理；处理后是否送交放射性废物处置单位处置；是否承担处置费用。"] },
   radioactiveSolidWasteDisposalBreach⟩

theorem radioactive_solid_waste_disposal_breach_iff
    (f : RadioactiveSolidWasteDisposalFacts) :
    radioactiveSolidWasteDisposal.expected f = .established ↔
      f.producesRadioactiveSolidWaste = .established ∧
      (f.treatedPerMinistryRules = .negated ∨
        f.sentToRadioactiveWasteDisposalUnitAfterTreatment = .negated ∨
        f.bearsDisposalCosts = .negated) := by
  change radioactiveSolidWasteDisposalBreach f = .established ↔ _
  unfold radioactiveSolidWasteDisposalBreach radioactiveSolidWasteDisposalCompliance
  simp only [FactStatus.and_eq_established_iff, fs_not_eq_established_iff,
    fs_and_eq_negated_iff]
  grind

/-- 是否送交处置单位未核定时，不得推定违反成立。 -/
theorem radioactive_solid_waste_disposal_unknown_delivery_open
    (f : RadioactiveSolidWasteDisposalFacts)
    (hp : f.producesRadioactiveSolidWaste = .established)
    (ht : f.treatedPerMinistryRules = .established)
    (hs : f.sentToRadioactiveWasteDisposalUnitAfterTreatment = .undetermined)
    (hc : f.bearsDisposalCosts = .established) :
    radioactiveSolidWasteDisposal.expected f = .undetermined := by
  change radioactiveSolidWasteDisposalBreach f = .undetermined
  unfold radioactiveSolidWasteDisposalBreach radioactiveSolidWasteDisposalCompliance
  rw [hp, ht, hs, hc]
  decide

/-- 已按规定处理、送交处置并承担费用时，本款义务不违反。 -/
theorem radioactive_solid_waste_disposal_compliant
    (f : RadioactiveSolidWasteDisposalFacts)
    (hp : f.producesRadioactiveSolidWaste = .established)
    (ht : f.treatedPerMinistryRules = .established)
    (hs : f.sentToRadioactiveWasteDisposalUnitAfterTreatment = .established)
    (hc : f.bearsDisposalCosts = .established) :
    radioactiveSolidWasteDisposal.expected f = .negated := by
  change radioactiveSolidWasteDisposalBreach f = .negated
  unfold radioactiveSolidWasteDisposalBreach radioactiveSolidWasteDisposalCompliance
  rw [hp, ht, hs, hc]
  decide

/-- 非产生放射性固体废物的单位不落入本款义务。 -/
theorem radioactive_solid_waste_disposal_non_producer_no_breach
    (f : RadioactiveSolidWasteDisposalFacts)
    (hp : f.producesRadioactiveSolidWaste = .negated) :
    radioactiveSolidWasteDisposal.expected f = .negated := by
  change radioactiveSolidWasteDisposalBreach f = .negated
  unfold radioactiveSolidWasteDisposalBreach radioactiveSolidWasteDisposalCompliance
  rw [hp]
  rfl

end CnLaw.Semantics.Ecology.EcologicalCode.RadioactivePollutionSupp
