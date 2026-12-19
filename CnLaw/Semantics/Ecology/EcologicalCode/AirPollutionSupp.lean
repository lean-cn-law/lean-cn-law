import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国生态环境法典》大气污染防治补充规则（第 208–226 条）

2026 年通过，2026-08-15 施行。语料锚点：
`lexifina/china-law@8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f`
`_verify_new/src/第0208条.md` 至 `第0226条.md`（大气污染防治分编第 208–226 条中未覆盖条款）。

本模块补充既有 `AirPollution` 专题未覆盖的条款，按第 208、209、210、211、213、214、
215、216、217、218、220、221、222、223、224、225、226 条中可判定的禁止与硬性义务建模。
第 210 条第 2 款、第 212 条、第 213 条第 1 款及第 3 款前句、第 215 条前句、第 219 条等
鼓励、倡导、规划或制度建设项目，不编码为私人禁止或个别义务；第 222 条第 2 款、第 223 条
第 2 款的“可以”监督检查权限亦未编码为强制义务。

所有事实以 `FactStatus` 三值表示；未核定事实不推定为成立，也不推定为违法。各模型仅判断
本条直接触发的义务、禁令或违反状态，不判断行政管辖、裁量处罚、其他法律责任或行政许可
效力；条文中的技术标准、目录、期限、主体资格与行为事实均由外部证据核定，本模块不自行
设定数值阈值。第 208 条第 1 款第 2 句“已建成的不能达标排放的燃煤供热锅炉”的范围存在
两种文义读法，本模块并列呈现，不擅自择一，待法学复核。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.AirPollutionSupp
open CnLaw CnLaw.Organization

/-! ## 三值逻辑辅助恒等式（非法律判断） -/

@[legal_auxiliary "三值逻辑恒等式，供各条定理化简复用"]
private theorem fs_not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by cases a <;> decide

@[legal_auxiliary "三值逻辑恒等式，供各条定理化简复用"]
private theorem fs_not_eq_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by cases a <;> decide

@[legal_auxiliary "三值逻辑恒等式，供各条定理化简复用"]
private theorem fs_or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑恒等式，供各条定理化简复用"]
private theorem fs_and_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑恒等式，供各条定理化简复用"]
private theorem fs_and_negated_right (a : FactStatus) :
    a.and .negated = .negated := by cases a <;> rfl

@[legal_auxiliary "三值逻辑恒等式，供各条定理化简复用"]
private theorem fs_and_negated_left (b : FactStatus) :
    FactStatus.and .negated b = .negated := by cases b <;> rfl

@[legal_auxiliary "三值逻辑恒等式，供各条定理化简复用"]
private theorem fs_or_established_right (a : FactStatus) :
    a.or .established = .established := by cases a <;> rfl

@[legal_auxiliary "三值逻辑恒等式，供各条定理化简复用"]
private theorem fs_or_established_left (b : FactStatus) :
    FactStatus.or .established b = .established := by cases b <;> rfl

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

@[legal_auxiliary "三值合取否定条件的展开与重排"]
private theorem fs_not_and2_established_iff (a b : FactStatus) :
    (a.and b).not = .established ↔ a = .negated ∨ b = .negated := by
  rw [fs_not_eq_established_iff, fs_and_negated_iff]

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

@[legal_auxiliary "三值合取左项不成立时，合取结果亦不成立"]
private theorem fs_and_ne_established (a b : FactStatus) (h : a ≠ .established) :
    a.and b ≠ .established := by
  cases a <;> cases b <;> simp_all [FactStatus.and]

/-! ## 第 208 条：集中供热管网覆盖地区与燃煤供热锅炉 -/

@[legal_source] def art208p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 208, "1"⟩
  quotation := "城市建设应当统筹规划，在燃煤供热地区，推进热电联产和集中供热。在集中供热管网覆盖地区，禁止新建、扩建分散燃煤供热锅炉；已建成的不能达标排放的燃煤供热锅炉，应当在设区的市级以上地方人民政府规定的期限内拆除。"

@[legal_model] structure CentralHeatingBoiler where
  inNetworkCoverage : FactStatus
  newOrExpanded : FactStatus
  decentralizedCoalHeatingBoiler : FactStatus
  existingCoalHeatingBoiler : FactStatus
  cannotMeetEmissionStandard : FactStatus
  deadlineExpired : FactStatus
  dismantled : FactStatus

@[legal_model] def centralHeatingNewBanTrigger (b : CentralHeatingBoiler) : FactStatus :=
  (b.inNetworkCoverage.and b.newOrExpanded).and b.decentralizedCoalHeatingBoiler

@[legal_model] def existingDismantleDutyBroad (b : CentralHeatingBoiler) : FactStatus :=
  (b.inNetworkCoverage.and b.existingCoalHeatingBoiler).and b.cannotMeetEmissionStandard

@[legal_model] def existingDismantleDutyNarrow (b : CentralHeatingBoiler) : FactStatus :=
  ((b.inNetworkCoverage.and b.existingCoalHeatingBoiler).and
    b.decentralizedCoalHeatingBoiler).and b.cannotMeetEmissionStandard

@[legal_model] def existingDismantleBreachBroad (b : CentralHeatingBoiler) : FactStatus :=
  ((existingDismantleDutyBroad b).and b.deadlineExpired).and b.dismantled.not

@[legal_model] def existingDismantleBreachNarrow (b : CentralHeatingBoiler) : FactStatus :=
  ((existingDismantleDutyNarrow b).and b.deadlineExpired).and b.dismantled.not

@[legal_model] structure CentralHeatingDismantleOutcome where
  duty : FactStatus
  breach : FactStatus

@[legal_model] def centralHeatingNewBan :
    LegalModel (CentralHeatingBoiler → FactStatus) :=
  ⟨{ source := art208p1
     methods := [.literal]
     conclusion := "在集中供热管网覆盖地区，新建、扩建分散燃煤供热锅炉落入禁止；同时具备覆盖地区、新建或扩建、分散燃煤供热锅炉三项要件时禁止成立。"
     scopeNote := "第1款第1句城市建设统筹规划属政策要求，未编码为个别私人义务。本模型仅判断新建、扩建禁止，且以该锅炉属于分散燃煤供热锅炉为独立要件；位于覆盖地区新建、扩建非燃煤或非分散锅炉不落入本项禁止。已建成锅炉拆除义务的“分散”范围存在两种文义读法，分别由 centralHeatingDismantleBroad 与 centralHeatingDismantleNarrow 并列呈现，均待法学复核。"
     assumptions := ["同一锅炉的覆盖地区、新建扩建、分散燃煤供热锅炉属性分别由外部证据核定。"]
     externalFacts := ["是否位于集中供热管网覆盖地区、是否新建或扩建、是否属于分散燃煤供热锅炉。"] },
   centralHeatingNewBanTrigger⟩

@[legal_model] def centralHeatingDismantleBroad :
    LegalModel (CentralHeatingBoiler → CentralHeatingDismantleOutcome) :=
  ⟨{ source := art208p1
     methods := [.literal, .systematic]
     conclusion := "在集中供热管网覆盖地区，已建成且不能达标排放的燃煤供热锅炉，应在设区的市级以上地方人民政府规定的期限内拆除；范围读法覆盖该区域内全部已建成燃煤供热锅炉，不限于分散锅炉。"
     scopeNote := "本模型为范围读法之一，与仅覆盖分散燃煤供热锅炉的 narrow 读法并列待法学复核，不自行认定其中一种为唯一正确解释。仅判断拆除义务与逾期未拆除的违反状态，不判断达标排放认定、拆除实施方式或其他法律责任。"
     assumptions := ["已建成锅炉的覆盖地区、达标排放情况、期限届满与拆除事实分别由外部证据核定。"]
     externalFacts := ["是否位于集中供热管网覆盖地区、是否为已建成的燃煤供热锅炉、是否不能达标排放、规定期限是否届满、是否已拆除。"] },
   fun b => ⟨existingDismantleDutyBroad b, existingDismantleBreachBroad b⟩⟩

@[legal_model] def centralHeatingDismantleNarrow :
    LegalModel (CentralHeatingBoiler → CentralHeatingDismantleOutcome) :=
  ⟨{ source := art208p1
     methods := [.literal, .systematic]
     conclusion := "在集中供热管网覆盖地区，已建成的分散燃煤供热锅炉不能达标排放的，应在设区的市级以上地方人民政府规定的期限内拆除；范围读法将“已建成的”限定回前句的分散燃煤供热锅炉。"
     scopeNote := "本模型为范围读法之一，与覆盖全部已建成燃煤供热锅炉的 broad 读法并列待法学复核，不自行认定其中一种为唯一正确解释。仅判断拆除义务与逾期未拆除的违反状态，不判断达标排放认定、拆除实施方式或其他法律责任。"
     assumptions := ["已建成锅炉的覆盖地区、分散属性、达标排放情况、期限届满与拆除事实分别由外部证据核定。"]
     externalFacts := ["是否位于集中供热管网覆盖地区、是否为已建成的分散燃煤供热锅炉、是否不能达标排放、规定期限是否届满、是否已拆除。"] },
   fun b => ⟨existingDismantleDutyNarrow b, existingDismantleBreachNarrow b⟩⟩

theorem central_heating_new_ban_iff (b : CentralHeatingBoiler) :
    centralHeatingNewBan.expected b = .established ↔
      b.inNetworkCoverage = .established ∧ b.newOrExpanded = .established ∧
      b.decentralizedCoalHeatingBoiler = .established := by
  change centralHeatingNewBanTrigger b = .established ↔ _
  unfold centralHeatingNewBanTrigger
  rw [fs_and3_established_iff]

/-- 位于覆盖地区新建、扩建非分散或非燃煤锅炉，不落入本项禁止。 -/
theorem central_heating_new_noncoal_not_banned (b : CentralHeatingBoiler)
    (hc : b.inNetworkCoverage = .established)
    (hn : b.newOrExpanded = .established)
    (hd : b.decentralizedCoalHeatingBoiler = .negated) :
    centralHeatingNewBan.expected b = .negated := by
  change centralHeatingNewBanTrigger b = .negated
  unfold centralHeatingNewBanTrigger
  rw [hc, hn, hd]
  rfl

/-- 是否位于集中供热管网覆盖地区未核定时，不得推定新建、扩建禁止成立。 -/
theorem central_heating_unknown_coverage_new_ban (b : CentralHeatingBoiler)
    (h : b.inNetworkCoverage = .undetermined) :
    centralHeatingNewBan.expected b ≠ .established := by
  have hz : b.inNetworkCoverage ≠ .established := by rw [h]; decide
  change centralHeatingNewBanTrigger b ≠ .established
  unfold centralHeatingNewBanTrigger
  exact fs_and_ne_established _ _ (fs_and_ne_established _ _ hz)

theorem central_heating_dismantle_broad_breach_iff (b : CentralHeatingBoiler) :
    (centralHeatingDismantleBroad.expected b).breach = .established ↔
      b.inNetworkCoverage = .established ∧
      b.existingCoalHeatingBoiler = .established ∧
      b.cannotMeetEmissionStandard = .established ∧
      b.deadlineExpired = .established ∧ b.dismantled = .negated := by
  change existingDismantleBreachBroad b = .established ↔ _
  unfold existingDismantleBreachBroad
  rw [fs_and3_established_iff, fs_not_eq_established_iff]
  have hd : existingDismantleDutyBroad b = .established ↔
      b.inNetworkCoverage = .established ∧
      b.existingCoalHeatingBoiler = .established ∧
      b.cannotMeetEmissionStandard = .established := by
    unfold existingDismantleDutyBroad
    rw [fs_and3_established_iff]
  rw [hd]
  constructor
  · rintro ⟨⟨ha, hb, hc⟩, hd', he⟩
    exact ⟨ha, hb, hc, hd', he⟩
  · rintro ⟨ha, hb, hc, hd', he⟩
    exact ⟨⟨ha, hb, hc⟩, hd', he⟩

theorem central_heating_dismantle_narrow_breach_iff (b : CentralHeatingBoiler) :
    (centralHeatingDismantleNarrow.expected b).breach = .established ↔
      b.inNetworkCoverage = .established ∧
      b.existingCoalHeatingBoiler = .established ∧
      b.decentralizedCoalHeatingBoiler = .established ∧
      b.cannotMeetEmissionStandard = .established ∧
      b.deadlineExpired = .established ∧ b.dismantled = .negated := by
  change existingDismantleBreachNarrow b = .established ↔ _
  unfold existingDismantleBreachNarrow
  rw [fs_and3_established_iff, fs_not_eq_established_iff]
  have hd : existingDismantleDutyNarrow b = .established ↔
      b.inNetworkCoverage = .established ∧
      b.existingCoalHeatingBoiler = .established ∧
      b.decentralizedCoalHeatingBoiler = .established ∧
      b.cannotMeetEmissionStandard = .established := by
    unfold existingDismantleDutyNarrow
    rw [fs_and4_established_iff]
  rw [hd]
  constructor
  · rintro ⟨⟨ha, hb, hc, hd'⟩, he, hf⟩
    exact ⟨ha, hb, hc, hd', he, hf⟩
  · rintro ⟨ha, hb, hc, hd', he, hf⟩
    exact ⟨⟨ha, hb, hc, hd'⟩, he, hf⟩

@[legal_auxiliary "用于呈现第208条已建成锅炉拆除义务两种范围读法分歧的同一事实场景"]
private def nonDecentralizedExistingCase : CentralHeatingBoiler where
  inNetworkCoverage := .established
  newOrExpanded := .negated
  decentralizedCoalHeatingBoiler := .negated
  existingCoalHeatingBoiler := .established
  cannotMeetEmissionStandard := .established
  deadlineExpired := .established
  dismantled := .negated

/-- 同一已建成非分散燃煤供热锅炉不能达标排放且逾期未拆除时，宽读法成立违反，窄读法不成立。 -/
theorem central_heating_dismantle_readings_disagree :
    (centralHeatingDismantleBroad.expected nonDecentralizedExistingCase).breach = .established ∧
    (centralHeatingDismantleNarrow.expected nonDecentralizedExistingCase).breach = .negated := by
  decide

@[legal_auxiliary "将第208条第1款已建成锅炉拆除义务的两种范围读法投影为候选解释，供同一事实下的分歧证明使用"]
private def centralHeatingDismantleCandidate (id : String)
    (model : LegalModel (CentralHeatingBoiler → CentralHeatingDismantleOutcome)) :
    Interpretation.Candidate CentralHeatingBoiler where
  id := id
  provisionId := "cn_07_001:208:1"
  methods := model.reading.methods
  basis := { kind := .statutoryText, sourceTitle := "中华人民共和国生态环境法典第208条第1款"
             effectiveDate := some 20260815, scopeNote := model.reading.scopeNote }
  status := .unverified
  applies := fun _ => True
  holds := fun b => (model.expected b).breach = .established

theorem central_heating_dismantle_readings_disagree_on :
    Interpretation.DisagreeOn (fun _ : CentralHeatingBoiler => True)
      (centralHeatingDismantleCandidate "broad" centralHeatingDismantleBroad).holds
      (centralHeatingDismantleCandidate "narrow" centralHeatingDismantleNarrow).holds := by
  refine ⟨nonDecentralizedExistingCase, trivial, Or.inl ⟨?_, ?_⟩⟩
  · change (centralHeatingDismantleBroad.expected nonDecentralizedExistingCase).breach =
      .established
    decide
  · change ¬ ((centralHeatingDismantleNarrow.expected nonDecentralizedExistingCase).breach =
      .established)
    decide

/-! ## 第 209 条：锅炉执行大气污染防治标准或要求 -/

@[legal_source] def art209p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 209, "1"⟩
  quotation := "县级以上人民政府市场监督管理部门会同生态环境主管部门对锅炉生产、进口、销售、使用环节执行大气污染防治标准或者要求的情况进行监督检查；不符合大气污染防治标准或者要求的，不得生产、进口、销售或者使用。"

@[legal_model] structure BoilerStandardCase where
  noncompliantBoiler : FactStatus
  producing : FactStatus
  importing : FactStatus
  selling : FactStatus
  usingBoiler : FactStatus

@[legal_model] def boilerProduceBan (b : BoilerStandardCase) : FactStatus :=
  b.noncompliantBoiler.and b.producing

@[legal_model] def boilerImportBan (b : BoilerStandardCase) : FactStatus :=
  b.noncompliantBoiler.and b.importing

@[legal_model] def boilerSaleBan (b : BoilerStandardCase) : FactStatus :=
  b.noncompliantBoiler.and b.selling

@[legal_model] def boilerUseBan (b : BoilerStandardCase) : FactStatus :=
  b.noncompliantBoiler.and b.usingBoiler

@[legal_model] structure BoilerBanOutcome where
  produceBan : FactStatus
  importBan : FactStatus
  saleBan : FactStatus
  useBan : FactStatus

@[legal_model] def boilerStandard :
    LegalModel (BoilerStandardCase → BoilerBanOutcome) :=
  ⟨{ source := art209p1
     methods := [.literal]
     conclusion := "锅炉不符合大气污染防治标准或者要求的，不得生产、进口、销售或者使用；四类行为分别判断，不因某一环节不触发而推出其他环节不受限制。"
     scopeNote := "仅判断本款对不符合标准或要求锅炉的四项禁止，不判断监督检查职权配置、标准数值或具体处罚。不符合“标准或者要求”以外部核定为准。"
     externalFacts := ["锅炉是否符合大气污染防治标准或者要求、是否处于生产、进口、销售或使用环节。"] },
   fun b => ⟨boilerProduceBan b, boilerImportBan b, boilerSaleBan b, boilerUseBan b⟩⟩

theorem boiler_produce_ban_iff (b : BoilerStandardCase) :
    (boilerStandard.expected b).produceBan = .established ↔
      b.noncompliantBoiler = .established ∧ b.producing = .established := by
  change boilerProduceBan b = .established ↔ _
  unfold boilerProduceBan
  rw [FactStatus.and_eq_established_iff]

theorem boiler_import_ban_iff (b : BoilerStandardCase) :
    (boilerStandard.expected b).importBan = .established ↔
      b.noncompliantBoiler = .established ∧ b.importing = .established := by
  change boilerImportBan b = .established ↔ _
  unfold boilerImportBan
  rw [FactStatus.and_eq_established_iff]

theorem boiler_sale_ban_iff (b : BoilerStandardCase) :
    (boilerStandard.expected b).saleBan = .established ↔
      b.noncompliantBoiler = .established ∧ b.selling = .established := by
  change boilerSaleBan b = .established ↔ _
  unfold boilerSaleBan
  rw [FactStatus.and_eq_established_iff]

theorem boiler_use_ban_iff (b : BoilerStandardCase) :
    (boilerStandard.expected b).useBan = .established ↔
      b.noncompliantBoiler = .established ∧ b.usingBoiler = .established := by
  change boilerUseBan b = .established ↔ _
  unfold boilerUseBan
  rw [FactStatus.and_eq_established_iff]

/-- 不符合标准或者要求的事实未核定时，四项禁止均不得推定为成立。 -/
theorem boiler_unknown_noncompliance (b : BoilerStandardCase)
    (h : b.noncompliantBoiler = .undetermined) :
    (boilerStandard.expected b).produceBan ≠ .established ∧
    (boilerStandard.expected b).importBan ≠ .established ∧
    (boilerStandard.expected b).saleBan ≠ .established ∧
    (boilerStandard.expected b).useBan ≠ .established := by
  have hne : b.noncompliantBoiler ≠ .established := by rw [h]; decide
  change boilerProduceBan b ≠ .established ∧ boilerImportBan b ≠ .established ∧
    boilerSaleBan b ≠ .established ∧ boilerUseBan b ≠ .established
  unfold boilerProduceBan boilerImportBan boilerSaleBan boilerUseBan
  exact ⟨fs_and_ne_established _ _ hne, fs_and_ne_established _ _ hne,
    fs_and_ne_established _ _ hne, fs_and_ne_established _ _ hne⟩

/-- 锅炉符合标准或者要求时，四项禁止均不成立。 -/
theorem boiler_compliant_no_ban (b : BoilerStandardCase)
    (h : b.noncompliantBoiler = .negated) :
    (boilerStandard.expected b).produceBan = .negated ∧
    (boilerStandard.expected b).importBan = .negated ∧
    (boilerStandard.expected b).saleBan = .negated ∧
    (boilerStandard.expected b).useBan = .negated := by
  change boilerProduceBan b = .negated ∧ boilerImportBan b = .negated ∧
    boilerSaleBan b = .negated ∧ boilerUseBan b = .negated
  unfold boilerProduceBan boilerImportBan boilerSaleBan boilerUseBan
  rw [h]
  exact ⟨fs_and_negated_left _, fs_and_negated_left _,
    fs_and_negated_left _, fs_and_negated_left _⟩

/-! ## 第 210 条：燃煤电厂和其他燃煤单位清洁生产与污染控制 -/

@[legal_source] def art210p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 210, "1"⟩
  quotation := "燃煤电厂和其他燃煤单位应当采用清洁生产工艺，配套建设除尘、脱硫、脱硝等装置，或者采取技术改造等其他控制大气污染物排放的措施。"

@[legal_model] structure CoalUnitControl where
  coalFiredPowerPlantOrCoalUnit : FactStatus
  cleanProductionProcessAdopted : FactStatus
  supportingDedustingDesulfurizationDenitrificationDevices : FactStatus
  technicalTransformationOrOtherControl : FactStatus

@[legal_model] def coalUnitDuty (u : CoalUnitControl) : FactStatus :=
  u.coalFiredPowerPlantOrCoalUnit

@[legal_model] def coalUnitPathA (u : CoalUnitControl) : FactStatus :=
  u.cleanProductionProcessAdopted.and
    u.supportingDedustingDesulfurizationDenitrificationDevices

@[legal_model] def coalUnitCompliant (u : CoalUnitControl) : FactStatus :=
  (coalUnitPathA u).or u.technicalTransformationOrOtherControl

@[legal_model] def coalUnitBreach (u : CoalUnitControl) : FactStatus :=
  (coalUnitDuty u).and (coalUnitCompliant u).not

@[legal_model] structure CoalUnitOutcome where
  duty : FactStatus
  breach : FactStatus

@[legal_model] def coalUnitControl :
    LegalModel (CoalUnitControl → CoalUnitOutcome) :=
  ⟨{ source := art210p1
     methods := [.literal]
     conclusion := "燃煤电厂和其他燃煤单位应采用清洁生产工艺并配套建设除尘、脱硫、脱硝等装置，或者采取技术改造等其他控制大气污染物排放的措施；两条路径任一满足即履行，两条路径均不成立构成违反状态。"
     scopeNote := "第2款“国家鼓励”属鼓励性规范，未编码为私人禁止或强制义务。本模型仅判断第1款两类替代路径的履行与违反，不自行确定“等装置”“等其他措施”的技术清单或标准。"
     assumptions := ["是否采用清洁生产工艺、是否配套建设相应装置、是否采取技术改造等其他控制措施分别由外部证据核定。"]
     externalFacts := ["是否属于燃煤电厂或其他燃煤单位、是否采用清洁生产工艺、是否配套建设除尘脱硫脱硝等装置、是否采取技术改造等其他控制大气污染物排放的措施。"] },
   fun u => ⟨coalUnitDuty u, coalUnitBreach u⟩⟩

/-- 两条替代路径均不成立时，燃煤单位违反状态成立。 -/
theorem coal_unit_breach_iff (u : CoalUnitControl) :
    (coalUnitControl.expected u).breach = .established ↔
      u.coalFiredPowerPlantOrCoalUnit = .established ∧
      (u.cleanProductionProcessAdopted = .negated ∨
        u.supportingDedustingDesulfurizationDenitrificationDevices = .negated) ∧
      u.technicalTransformationOrOtherControl = .negated := by
  change coalUnitBreach u = .established ↔ _
  unfold coalUnitBreach coalUnitDuty coalUnitCompliant coalUnitPathA
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff,
      FactStatus.or_eq_negated_iff, fs_and_negated_iff]

/-- 采取技术改造等其他控制措施即满足本款义务，违反不成立。 -/
theorem coal_unit_technical_path_compliant (u : CoalUnitControl)
    (ht : u.technicalTransformationOrOtherControl = .established) :
    (coalUnitControl.expected u).breach = .negated := by
  change coalUnitBreach u = .negated
  unfold coalUnitBreach coalUnitDuty coalUnitCompliant
  rw [ht]
  have hor : (coalUnitPathA u).or .established = .established :=
    fs_or_established_right _
  rw [hor]
  cases u.coalFiredPowerPlantOrCoalUnit <;> rfl

/-- 第一路径中装置建成情况未核定时，不得推定违反成立。 -/
theorem coal_unit_unknown_device (u : CoalUnitControl)
    (hs : u.coalFiredPowerPlantOrCoalUnit = .established)
    (hc : u.cleanProductionProcessAdopted = .established)
    (hdev : u.supportingDedustingDesulfurizationDenitrificationDevices = .undetermined)
    (ht : u.technicalTransformationOrOtherControl = .negated) :
    (coalUnitControl.expected u).breach = .undetermined := by
  change coalUnitBreach u = .undetermined
  unfold coalUnitBreach coalUnitDuty coalUnitCompliant coalUnitPathA
  rw [hs, hc, hdev, ht]
  decide

/-- 主体是否属于燃煤电厂或其他燃煤单位未核定时，义务与违反均保持未定或不得推定成立。 -/
theorem coal_unit_unknown_subject (u : CoalUnitControl)
    (h : u.coalFiredPowerPlantOrCoalUnit = .undetermined) :
    (coalUnitControl.expected u).duty = .undetermined ∧
    (coalUnitControl.expected u).breach ≠ .established := by
  have hne : u.coalFiredPowerPlantOrCoalUnit ≠ .established := by rw [h]; decide
  constructor
  · change coalUnitDuty u = .undetermined
    unfold coalUnitDuty
    exact h
  · change ((coalUnitDuty u).and (coalUnitCompliant u).not) ≠ .established
    exact fs_and_ne_established _ _
      (by
        change u.coalFiredPowerPlantOrCoalUnit ≠ .established
        exact hne)

/-! ## 第 211 条：重点行业企业生产排放粉尘、硫化物和氮氧化物的控制义务 -/

@[legal_source] def art211p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 211, "1"⟩
  quotation := "钢铁、建材、有色金属、石油、化工等企业生产过程中排放粉尘、硫化物和氮氧化物的，应当采用清洁生产工艺，配套建设除尘、脱硫、脱硝等装置，或者采取技术改造等其他控制大气污染物排放的措施。"

@[legal_model] structure SectorIndustrialControl where
  listedSectorEnterprise : FactStatus
  emitsDustSulfideNitrogenOxide : FactStatus
  cleanProductionProcessAdopted : FactStatus
  supportingDedustingDesulfurizationDenitrificationDevices : FactStatus
  technicalTransformationOrOtherControl : FactStatus

@[legal_model] def sectorIndustrialDuty (u : SectorIndustrialControl) : FactStatus :=
  u.listedSectorEnterprise.and u.emitsDustSulfideNitrogenOxide

@[legal_model] def sectorIndustrialPathA (u : SectorIndustrialControl) : FactStatus :=
  u.cleanProductionProcessAdopted.and
    u.supportingDedustingDesulfurizationDenitrificationDevices

@[legal_model] def sectorIndustrialCompliant (u : SectorIndustrialControl) : FactStatus :=
  (sectorIndustrialPathA u).or u.technicalTransformationOrOtherControl

@[legal_model] def sectorIndustrialBreach (u : SectorIndustrialControl) : FactStatus :=
  (sectorIndustrialDuty u).and (sectorIndustrialCompliant u).not

@[legal_model] structure SectorIndustrialOutcome where
  duty : FactStatus
  breach : FactStatus

@[legal_model] def sectorIndustrialControl :
    LegalModel (SectorIndustrialControl → SectorIndustrialOutcome) :=
  ⟨{ source := art211p1
     methods := [.literal]
     conclusion := "钢铁、建材、有色金属、石油、化工等企业生产过程中排放粉尘、硫化物和氮氧化物的，应采用清洁生产工艺并配套建设除尘、脱硫、脱硝等装置，或者采取技术改造等其他控制措施；两条路径均不成立构成违反状态。"
     scopeNote := "主体限于列举行业及同类工业企业且生产过程中排放相应污染物；仅判断本款控制义务与违反状态，不自行设定排放标准或“等企业”“等装置”的封闭清单。"
     assumptions := ["企业是否属于列举行业、生产过程是否排放粉尘、硫化物和氮氧化物、两条路径履行情况分别由外部证据核定。"]
     externalFacts := ["是否属于钢铁、建材、有色金属、石油、化工等企业、生产过程是否排放粉尘、硫化物和氮氧化物、是否采用清洁生产工艺并配套建设装置、是否采取技术改造等其他控制措施。"] },
   fun u => ⟨sectorIndustrialDuty u, sectorIndustrialBreach u⟩⟩

theorem sector_industrial_breach_iff (u : SectorIndustrialControl) :
    (sectorIndustrialControl.expected u).breach = .established ↔
      u.listedSectorEnterprise = .established ∧
      u.emitsDustSulfideNitrogenOxide = .established ∧
      (u.cleanProductionProcessAdopted = .negated ∨
        u.supportingDedustingDesulfurizationDenitrificationDevices = .negated) ∧
      u.technicalTransformationOrOtherControl = .negated := by
  change sectorIndustrialBreach u = .established ↔ _
  unfold sectorIndustrialBreach sectorIndustrialDuty sectorIndustrialCompliant
    sectorIndustrialPathA
  rw [fs_and3_established_iff, fs_not_eq_established_iff,
      FactStatus.or_eq_negated_iff, fs_and_negated_iff]

/-- 采取技术改造等其他控制措施即满足本款义务，违反不成立。 -/
theorem sector_industrial_technical_path_compliant (u : SectorIndustrialControl)
    (ht : u.technicalTransformationOrOtherControl = .established) :
    (sectorIndustrialControl.expected u).breach = .negated := by
  change sectorIndustrialBreach u = .negated
  unfold sectorIndustrialBreach sectorIndustrialDuty sectorIndustrialCompliant
  rw [ht]
  have hor : (sectorIndustrialPathA u).or .established = .established :=
    fs_or_established_right _
  rw [hor]
  have hne : (sectorIndustrialDuty u).and .negated = .negated :=
    fs_and_negated_right _
  exact hne

/-- 生产过程是否排放相应污染物未核定时，不得推定控制义务违反成立。 -/
theorem sector_industrial_unknown_emission (u : SectorIndustrialControl)
    (hs : u.listedSectorEnterprise = .established)
    (he : u.emitsDustSulfideNitrogenOxide = .undetermined) :
    (sectorIndustrialControl.expected u).duty = .undetermined ∧
    (sectorIndustrialControl.expected u).breach ≠ .established := by
  have hneE : u.emitsDustSulfideNitrogenOxide ≠ .established := by rw [he]; decide
  have hduty : sectorIndustrialDuty u = .undetermined := by
    unfold sectorIndustrialDuty
    rw [hs, he]
    decide
  constructor
  · change sectorIndustrialDuty u = .undetermined
    exact hduty
  · change (sectorIndustrialDuty u).and (sectorIndustrialCompliant u).not ≠ .established
    apply fs_and_ne_established
    change sectorIndustrialDuty u ≠ .established
    rw [hduty]
    decide

/-! ## 第 213 条：含挥发性有机物原辅材料和产品的含量控制与低挥发性有机物使用 -/

@[legal_source] def art213p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 213, "2"⟩
  quotation := "生产、进口、销售、使用含挥发性有机物的原辅材料和产品的，其挥发性有机物含量应当符合质量标准或者要求。"

@[legal_source] def art213p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 213, "3"⟩
  quotation := "国家鼓励生产、进口、销售、使用低毒、低挥发性有机物含量的原辅材料和产品，工业涂装企业等应当按照规定使用低挥发性有机物含量的原辅材料和产品。"

@[legal_model] structure VocMaterialStandardCase where
  containsVocs : FactStatus
  producedImportedSoldOrUsed : FactStatus
  vocContentMeetsStandards : FactStatus

@[legal_model] def vocContentDuty (m : VocMaterialStandardCase) : FactStatus :=
  m.containsVocs.and m.producedImportedSoldOrUsed

@[legal_model] def vocContentBreach (m : VocMaterialStandardCase) : FactStatus :=
  (vocContentDuty m).and m.vocContentMeetsStandards.not

@[legal_model] structure VocContentOutcome where
  duty : FactStatus
  breach : FactStatus

@[legal_model] def vocContentStandard :
    LegalModel (VocMaterialStandardCase → VocContentOutcome) :=
  ⟨{ source := art213p2
     methods := [.literal]
     conclusion := "生产、进口、销售、使用含挥发性有机物的原辅材料和产品的，其挥发性有机物含量应符合质量标准或者要求；含量不符合即构成本款义务的违反状态。"
     scopeNote := "第1款国务院有关部门制定标准属制度建设，未编码为私人义务。本模型仅判断第2款含量符合义务，不自行设定限值数值，也不将第3款鼓励性表述编码为私人禁止。"
     assumptions := ["原辅材料或产品是否含挥发性有机物、是否从事生产进口销售使用、含量是否符合质量标准或者要求分别由外部证据核定。"]
     externalFacts := ["是否属于含挥发性有机物的原辅材料和产品、是否生产进口销售或者使用、挥发性有机物含量是否符合质量标准或者要求。"] },
   fun m => ⟨vocContentDuty m, vocContentBreach m⟩⟩

theorem voc_content_breach_iff (m : VocMaterialStandardCase) :
    (vocContentStandard.expected m).breach = .established ↔
      m.containsVocs = .established ∧
      m.producedImportedSoldOrUsed = .established ∧
      m.vocContentMeetsStandards = .negated := by
  change vocContentBreach m = .established ↔ _
  unfold vocContentBreach vocContentDuty
  rw [fs_and3_established_iff, fs_not_eq_established_iff]

/-- 含量是否符合标准未核定时，不得推定违反成立。 -/
theorem voc_content_unknown_standard (m : VocMaterialStandardCase)
    (hc : m.containsVocs = .established)
    (hu : m.producedImportedSoldOrUsed = .established)
    (hs : m.vocContentMeetsStandards = .undetermined) :
    (vocContentStandard.expected m).breach = .undetermined := by
  change vocContentBreach m = .undetermined
  unfold vocContentBreach vocContentDuty
  rw [hc, hu, hs]
  decide

/-- 含量符合标准或者要求时，本款违反不成立。 -/
theorem voc_content_compliant (m : VocMaterialStandardCase)
    (hs : m.vocContentMeetsStandards = .established) :
    (vocContentStandard.expected m).breach = .negated := by
  change vocContentBreach m = .negated
  unfold vocContentBreach vocContentDuty
  rw [hs]
  exact fs_and_negated_right _

@[legal_model] structure CoatingEnterpriseUse where
  industrialCoatingEnterprise : FactStatus
  usedLowVocMaterialPerRegulation : FactStatus

@[legal_model] def coatingLowVocBreach (c : CoatingEnterpriseUse) : FactStatus :=
  c.industrialCoatingEnterprise.and c.usedLowVocMaterialPerRegulation.not

@[legal_model] structure CoatingUseOutcome where
  duty : FactStatus
  breach : FactStatus

@[legal_model] def coatingLowVocUse :
    LegalModel (CoatingEnterpriseUse → CoatingUseOutcome) :=
  ⟨{ source := art213p3
     methods := [.literal]
     conclusion := "工业涂装企业等应按照规定使用低挥发性有机物含量的原辅材料和产品；未按规定使用构成本句义务的违反状态。"
     scopeNote := "本模型仅判断第3款后句工业涂装企业等的低挥发性有机物使用义务；前句“国家鼓励”未编码为禁止或强制义务。“等”主体范围与“按照规定”的具体要求由外部规范核定。"
     assumptions := ["是否属于工业涂装企业等适用主体、是否按规定使用低挥发性有机物含量的原辅材料和产品由外部证据核定。"]
     externalFacts := ["是否属于工业涂装企业等主体、是否按照规定使用低挥发性有机物含量的原辅材料和产品。"] },
   fun c => ⟨c.industrialCoatingEnterprise, coatingLowVocBreach c⟩⟩

theorem coating_low_voc_breach_iff (c : CoatingEnterpriseUse) :
    (coatingLowVocUse.expected c).breach = .established ↔
      c.industrialCoatingEnterprise = .established ∧
      c.usedLowVocMaterialPerRegulation = .negated := by
  change coatingLowVocBreach c = .established ↔ _
  unfold coatingLowVocBreach
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff]

/-- 是否按规定使用低挥发性有机物含量原辅材料和产品未核定时，不得推定违反成立。 -/
theorem coating_low_voc_unknown (c : CoatingEnterpriseUse)
    (hs : c.industrialCoatingEnterprise = .established)
    (hu : c.usedLowVocMaterialPerRegulation = .undetermined) :
    (coatingLowVocUse.expected c).breach = .undetermined := by
  change coatingLowVocBreach c = .undetermined
  unfold coatingLowVocBreach
  rw [hs, hu]
  decide

/-- 已按规定使用低挥发性有机物含量原辅材料和产品时，违反不成立。 -/
theorem coating_low_voc_compliant (c : CoatingEnterpriseUse)
    (h : c.usedLowVocMaterialPerRegulation = .established) :
    (coatingLowVocUse.expected c).breach = .negated := by
  change coatingLowVocBreach c = .negated
  unfold coatingLowVocBreach
  rw [h]
  exact fs_and_negated_right _

/-! ## 第 214 条：含挥发性有机物原辅材料和产品生产、使用的密闭与污染防治 -/

@[legal_source] def art214p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 214, "1"⟩
  quotation := "生产、使用含挥发性有机物的原辅材料和产品，应当按照国家规定，在密闭空间、设备中进行并安装、使用污染防治设施，或者采取有效措施减少废气排放。"

@[legal_model] structure VocOperation where
  producesOrUsesVocMaterial : FactStatus
  enclosedSpaceOrEquipment : FactStatus
  pollutionFacilitiesInstalledAndUsed : FactStatus
  effectiveEmissionReductionMeasures : FactStatus

@[legal_model] def vocOperationDuty (v : VocOperation) : FactStatus :=
  v.producesOrUsesVocMaterial

@[legal_model] def vocOperationPathA (v : VocOperation) : FactStatus :=
  v.enclosedSpaceOrEquipment.and v.pollutionFacilitiesInstalledAndUsed

@[legal_model] def vocOperationCompliant (v : VocOperation) : FactStatus :=
  (vocOperationPathA v).or v.effectiveEmissionReductionMeasures

@[legal_model] def vocOperationBreach (v : VocOperation) : FactStatus :=
  (vocOperationDuty v).and (vocOperationCompliant v).not

@[legal_model] structure VocOperationOutcome where
  duty : FactStatus
  breach : FactStatus

@[legal_model] def vocOperation :
    LegalModel (VocOperation → VocOperationOutcome) :=
  ⟨{ source := art214p1
     methods := [.literal]
     conclusion := "生产、使用含挥发性有机物的原辅材料和产品，应在密闭空间、设备中进行并安装、使用污染防治设施，或者采取有效措施减少废气排放；两条路径均不成立构成违反状态。"
     scopeNote := "“或者”连接密闭空间设备并安装使用设施与采取其他有效措施两条替代路径；仅判断本款义务与违反状态，不自行确定“国家规定”的具体内容或措施充分性标准。"
     assumptions := ["是否生产或使用含挥发性有机物的原辅材料和产品、是否在密闭空间设备中进行、是否安装并使用污染防治设施、是否采取有效措施减少废气排放分别由外部证据核定。"]
     externalFacts := ["是否生产或使用含挥发性有机物的原辅材料和产品、是否在密闭空间或设备中进行、是否安装并使用污染防治设施、是否采取有效措施减少废气排放。"] },
   fun v => ⟨vocOperationDuty v, vocOperationBreach v⟩⟩

theorem voc_operation_breach_iff (v : VocOperation) :
    (vocOperation.expected v).breach = .established ↔
      v.producesOrUsesVocMaterial = .established ∧
      (v.enclosedSpaceOrEquipment = .negated ∨
        v.pollutionFacilitiesInstalledAndUsed = .negated) ∧
      v.effectiveEmissionReductionMeasures = .negated := by
  change vocOperationBreach v = .established ↔ _
  unfold vocOperationBreach vocOperationDuty vocOperationCompliant vocOperationPathA
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff,
      FactStatus.or_eq_negated_iff, fs_and_negated_iff]

/-- 采取有效措施减少废气排放即满足本款义务，违反不成立。 -/
theorem voc_operation_effective_path_compliant (v : VocOperation)
    (ht : v.effectiveEmissionReductionMeasures = .established) :
    (vocOperation.expected v).breach = .negated := by
  change vocOperationBreach v = .negated
  unfold vocOperationBreach vocOperationDuty vocOperationCompliant
  rw [ht]
  have hor : (vocOperationPathA v).or .established = .established :=
    fs_or_established_right _
  rw [hor]
  exact fs_and_negated_right _

/-- 密闭空间、设备要件未核定时，不得推定违反成立。 -/
theorem voc_operation_unknown_enclosure (v : VocOperation)
    (hd : v.producesOrUsesVocMaterial = .established)
    (henc : v.enclosedSpaceOrEquipment = .undetermined)
    (hfac : v.pollutionFacilitiesInstalledAndUsed = .established)
    (heff : v.effectiveEmissionReductionMeasures = .negated) :
    (vocOperation.expected v).breach = .undetermined := by
  change vocOperationBreach v = .undetermined
  unfold vocOperationBreach vocOperationDuty vocOperationCompliant vocOperationPathA
  rw [hd, henc, hfac, heff]
  decide

/-! ## 第 215 条：低挥发性有机物含量产品标识 -/

@[legal_source] def art215p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 215, "1"⟩
  quotation := "国家建立健全产品的低挥发性有机物含量标识制度，低挥发性有机物含量的产品的生产者应当按照规定标识。"

@[legal_model] structure LowVocLabelCase where
  lowVocProductProducer : FactStatus
  labelledPerRegulations : FactStatus

@[legal_model] def lowVocLabelDuty (c : LowVocLabelCase) : FactStatus :=
  c.lowVocProductProducer

@[legal_model] def lowVocLabelBreach (c : LowVocLabelCase) : FactStatus :=
  (lowVocLabelDuty c).and c.labelledPerRegulations.not

@[legal_model] structure LowVocLabelOutcome where
  duty : FactStatus
  breach : FactStatus

@[legal_model] def lowVocLabel :
    LegalModel (LowVocLabelCase → LowVocLabelOutcome) :=
  ⟨{ source := art215p1
     methods := [.literal]
     conclusion := "低挥发性有机物含量产品的生产者应当按照规定标识；属于该类生产者而未按规定标识构成本句义务的违反状态。"
     scopeNote := "前句国家建立健全标识制度属制度建设，未编码为私人义务；本模型仅判断后句生产者标识义务，不自行规定标识样式或内容，也不从后句推出其他产品无需标识或其他许可。"
     assumptions := ["是否属于低挥发性有机物含量产品的生产者、是否按照规定标识由外部证据核定。"]
     externalFacts := ["是否属于低挥发性有机物含量产品的生产者、是否按照规定标识。"] },
   fun c => ⟨lowVocLabelDuty c, lowVocLabelBreach c⟩⟩

theorem low_voc_label_breach_iff (c : LowVocLabelCase) :
    (lowVocLabel.expected c).breach = .established ↔
      c.lowVocProductProducer = .established ∧
      c.labelledPerRegulations = .negated := by
  change lowVocLabelBreach c = .established ↔ _
  unfold lowVocLabelBreach lowVocLabelDuty
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff]

/-- 是否按规定标识未核定时，不得推定违反成立。 -/
theorem low_voc_label_unknown (c : LowVocLabelCase)
    (hd : c.lowVocProductProducer = .established)
    (hl : c.labelledPerRegulations = .undetermined) :
    (lowVocLabel.expected c).breach = .undetermined := by
  change lowVocLabelBreach c = .undetermined
  unfold lowVocLabelBreach lowVocLabelDuty
  rw [hd, hl]
  decide

/-- 已按规定标识时，违反不成立。 -/
theorem low_voc_label_compliant (c : LowVocLabelCase)
    (h : c.labelledPerRegulations = .established) :
    (lowVocLabel.expected c).breach = .negated := by
  change lowVocLabelBreach c = .negated
  unfold lowVocLabelBreach lowVocLabelDuty
  rw [h]
  exact fs_and_negated_right _

/-! ## 第 216 条：有机溶剂企业管道设备维护与油气回收 -/

@[legal_source] def art216p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 216, "1"⟩
  quotation := "石油、化工及其他生产、使用有机溶剂的企业，应当采取有效措施对管道、设备进行日常维护、维修，减少物料泄漏，对泄漏的物料应当及时收集处理。"

@[legal_source] def art216p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 216, "2"⟩
  quotation := "储油库、加油站、原油成品油码头、原油成品油运输船舶和油罐车、铁路罐车等，应当按照国家规定安装油气回收装置并保持正常使用。"

@[legal_model] structure OrganicSolventEnterprise where
  petroleumChemicalOrOrganicSolventEnterprise : FactStatus
  maintenanceMeasuresTaken : FactStatus
  leakedMaterialCollectedAndTreatedTimely : FactStatus

@[legal_model] def organicSolventDuty (e : OrganicSolventEnterprise) : FactStatus :=
  e.petroleumChemicalOrOrganicSolventEnterprise

@[legal_model] def organicSolventMaintenanceBreach (e : OrganicSolventEnterprise) : FactStatus :=
  (organicSolventDuty e).and e.maintenanceMeasuresTaken.not

@[legal_model] def organicSolventLeakTreatmentBreach (e : OrganicSolventEnterprise) : FactStatus :=
  (organicSolventDuty e).and e.leakedMaterialCollectedAndTreatedTimely.not

@[legal_model] structure OrganicSolventOutcome where
  duty : FactStatus
  maintenanceBreach : FactStatus
  leakTreatmentBreach : FactStatus

@[legal_model] def organicSolventEnterprises :
    LegalModel (OrganicSolventEnterprise → OrganicSolventOutcome) :=
  ⟨{ source := art216p1
     methods := [.literal]
     conclusion := "石油、化工及其他生产、使用有机溶剂的企业，应采取有效措施对管道、设备进行日常维护、维修以减少物料泄漏，并对泄漏物料及时收集处理；两项义务分别判断，任一不履行构成相应违反状态。"
     scopeNote := "“采取有效措施”的充分性、日常维护维修方式及“及时”的期限由外部证据核定；仅判断本款两项义务与违反状态，不推定其他企业或非泄漏情形当然遵守其他条款。"
     assumptions := ["是否属于石油、化工及其他生产使用有机溶剂的企业、是否采取有效维护维修措施、是否及时收集处理泄漏物料分别由外部证据核定。"]
     externalFacts := ["企业是否属于石油、化工及其他生产、使用有机溶剂的企业、是否采取有效措施对管道设备进行日常维护维修、是否对泄漏物料及时收集处理。"] },
   fun e => ⟨organicSolventDuty e, organicSolventMaintenanceBreach e,
     organicSolventLeakTreatmentBreach e⟩⟩

theorem organic_solvent_maintenance_breach_iff (e : OrganicSolventEnterprise) :
    (organicSolventEnterprises.expected e).maintenanceBreach = .established ↔
      e.petroleumChemicalOrOrganicSolventEnterprise = .established ∧
      e.maintenanceMeasuresTaken = .negated := by
  change organicSolventMaintenanceBreach e = .established ↔ _
  unfold organicSolventMaintenanceBreach organicSolventDuty
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff]

theorem organic_solvent_leak_treatment_breach_iff (e : OrganicSolventEnterprise) :
    (organicSolventEnterprises.expected e).leakTreatmentBreach = .established ↔
      e.petroleumChemicalOrOrganicSolventEnterprise = .established ∧
      e.leakedMaterialCollectedAndTreatedTimely = .negated := by
  change organicSolventLeakTreatmentBreach e = .established ↔ _
  unfold organicSolventLeakTreatmentBreach organicSolventDuty
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff]

/-- 企业主体身份未核定时，两项义务违反均不得推定为成立。 -/
theorem organic_solvent_unknown_subject (e : OrganicSolventEnterprise)
    (h : e.petroleumChemicalOrOrganicSolventEnterprise = .undetermined) :
    (organicSolventEnterprises.expected e).duty = .undetermined ∧
    (organicSolventEnterprises.expected e).maintenanceBreach ≠ .established ∧
    (organicSolventEnterprises.expected e).leakTreatmentBreach ≠ .established := by
  have hne : e.petroleumChemicalOrOrganicSolventEnterprise ≠ .established := by
    rw [h]; decide
  constructor
  · change organicSolventDuty e = .undetermined
    unfold organicSolventDuty
    exact h
  constructor
  · change ((organicSolventDuty e).and e.maintenanceMeasuresTaken.not) ≠ .established
    exact fs_and_ne_established _ _
      (by
        change e.petroleumChemicalOrOrganicSolventEnterprise ≠ .established
        exact hne)
  · change ((organicSolventDuty e).and
      e.leakedMaterialCollectedAndTreatedTimely.not) ≠ .established
    exact fs_and_ne_established _ _
      (by
        change e.petroleumChemicalOrOrganicSolventEnterprise ≠ .established
        exact hne)

@[legal_model] structure OilVaporRecoveryFacility where
  listedOilStorageOrTransportFacility : FactStatus
  vaporRecoveryInstalled : FactStatus
  vaporRecoveryInNormalUse : FactStatus

@[legal_model] def oilVaporRecoveryDuty (f : OilVaporRecoveryFacility) : FactStatus :=
  f.listedOilStorageOrTransportFacility

@[legal_model] def oilVaporRecoveryCompliant (f : OilVaporRecoveryFacility) : FactStatus :=
  f.vaporRecoveryInstalled.and f.vaporRecoveryInNormalUse

@[legal_model] def oilVaporRecoveryBreach (f : OilVaporRecoveryFacility) : FactStatus :=
  (oilVaporRecoveryDuty f).and (oilVaporRecoveryCompliant f).not

@[legal_model] structure OilVaporRecoveryOutcome where
  duty : FactStatus
  breach : FactStatus

@[legal_model] def oilVaporRecovery :
    LegalModel (OilVaporRecoveryFacility → OilVaporRecoveryOutcome) :=
  ⟨{ source := art216p2
     methods := [.literal]
     conclusion := "储油库、加油站、原油成品油码头、原油成品油运输船舶和油罐车、铁路罐车等，应按照国家规定安装油气回收装置并保持正常使用；未安装或者未保持正常使用均构成本款义务的违反状态。"
     scopeNote := "列举设施及“等”同类油气储运设施由外部证据核定；安装与保持正常使用为并列要求，未安装已足以成立违反，不以同时证明使用状态未正常为前提。"
     assumptions := ["设施是否属于本款列举或同类油气储运设施、是否安装油气回收装置、是否保持正常使用分别由外部证据核定。"]
     externalFacts := ["设施是否属于本款规定的储油库、加油站、码头、运输船舶、油罐车、铁路罐车等、是否按照国家规定安装油气回收装置、是否保持正常使用。"] },
   fun f => ⟨oilVaporRecoveryDuty f, oilVaporRecoveryBreach f⟩⟩

theorem oil_vapor_recovery_breach_iff (f : OilVaporRecoveryFacility) :
    (oilVaporRecovery.expected f).breach = .established ↔
      f.listedOilStorageOrTransportFacility = .established ∧
      (f.vaporRecoveryInstalled = .negated ∨
        f.vaporRecoveryInNormalUse = .negated) := by
  change oilVaporRecoveryBreach f = .established ↔ _
  unfold oilVaporRecoveryBreach oilVaporRecoveryDuty oilVaporRecoveryCompliant
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff,
      fs_and_negated_iff]

/-- 是否保持正常使用未核定时，不得推定设施违反成立。 -/
theorem oil_vapor_recovery_unknown_use (f : OilVaporRecoveryFacility)
    (hs : f.listedOilStorageOrTransportFacility = .established)
    (hi : f.vaporRecoveryInstalled = .established)
    (hu : f.vaporRecoveryInNormalUse = .undetermined) :
    (oilVaporRecovery.expected f).breach = .undetermined := by
  change oilVaporRecoveryBreach f = .undetermined
  unfold oilVaporRecoveryBreach oilVaporRecoveryDuty oilVaporRecoveryCompliant
  rw [hs, hi, hu]
  decide

/-- 未安装油气回收装置即成立违反，不因是否保持正常使用未核定而阻却。 -/
theorem oil_vapor_recovery_missing_install_breach (f : OilVaporRecoveryFacility)
    (hs : f.listedOilStorageOrTransportFacility = .established)
    (hi : f.vaporRecoveryInstalled = .negated)
    (hu : f.vaporRecoveryInNormalUse = .undetermined) :
    (oilVaporRecovery.expected f).breach = .established := by
  change oilVaporRecoveryBreach f = .established
  unfold oilVaporRecoveryBreach oilVaporRecoveryDuty oilVaporRecoveryCompliant
  rw [hs, hi, hu]
  decide

/-- 已安装并保持正常使用的，违反不成立。 -/
theorem oil_vapor_recovery_compliant (f : OilVaporRecoveryFacility)
    (hi : f.vaporRecoveryInstalled = .established)
    (hu : f.vaporRecoveryInNormalUse = .established) :
    (oilVaporRecovery.expected f).breach = .negated := by
  change oilVaporRecoveryBreach f = .negated
  unfold oilVaporRecoveryBreach oilVaporRecoveryDuty oilVaporRecoveryCompliant
  have hcomp : f.vaporRecoveryInstalled.and f.vaporRecoveryInNormalUse =
      .established := by rw [hi, hu]; rfl
  rw [hcomp]
  exact fs_and_negated_right _

/-! ## 第 217 条：工业企业精细化、集中收集处理与内部物料粉尘控制 -/

@[legal_source] def art217p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 217, "1"⟩
  quotation := "钢铁、建材、有色金属、石油、化工、制药、矿产开采企业和其他工业生产企业，应当加强精细化管理，采取集中收集处理等措施，严格控制粉尘和气态污染物的排放。"

@[legal_source] def art217p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 217, "2"⟩
  quotation := "工业生产企业应当采取密闭、围挡、遮盖、清扫、洒水等措施，减少内部物料的堆存、传输、装卸等环节产生的粉尘和气态污染物的排放。"

@[legal_model] structure IndustrialRefinedManagementCase where
  industrialProductionEnterprise : FactStatus
  centralizedCollectionTreatmentMeasuresTaken : FactStatus

@[legal_model] def industrialRefinedBreach (c : IndustrialRefinedManagementCase) : FactStatus :=
  c.industrialProductionEnterprise.and c.centralizedCollectionTreatmentMeasuresTaken.not

@[legal_model] structure IndustrialRefinedOutcome where
  duty : FactStatus
  breach : FactStatus

@[legal_model] def industrialRefinedManagement :
    LegalModel (IndustrialRefinedManagementCase → IndustrialRefinedOutcome) :=
  ⟨{ source := art217p1
     methods := [.literal]
     conclusion := "工业生产企业应加强精细化管理，采取集中收集处理等措施，严格控制粉尘和气态污染物排放；未采取集中收集处理等措施构成本款义务的违反状态。"
     scopeNote := "“加强精细化管理”“严格控制”的抽象程度不以单一数值量化；本模型以是否采取集中收集处理等措施作为可判定的履行输入，是否达到充分控制由外部证据核定。仅判断本款，不将列举行业封闭化。"
     assumptions := ["是否属于工业生产企业、是否采取集中收集处理等措施由外部证据核定。"]
     externalFacts := ["是否属于工业企业或其他工业生产企业、是否采取集中收集处理等措施。"] },
   fun c => ⟨c.industrialProductionEnterprise, industrialRefinedBreach c⟩⟩

theorem industrial_refined_management_breach_iff (c : IndustrialRefinedManagementCase) :
    (industrialRefinedManagement.expected c).breach = .established ↔
      c.industrialProductionEnterprise = .established ∧
      c.centralizedCollectionTreatmentMeasuresTaken = .negated := by
  change industrialRefinedBreach c = .established ↔ _
  unfold industrialRefinedBreach
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff]

/-- 是否采取集中收集处理等措施未核定时，不得推定违反成立。 -/
theorem industrial_refined_management_unknown (c : IndustrialRefinedManagementCase)
    (hd : c.industrialProductionEnterprise = .established)
    (hm : c.centralizedCollectionTreatmentMeasuresTaken = .undetermined) :
    (industrialRefinedManagement.expected c).breach = .undetermined := by
  change industrialRefinedBreach c = .undetermined
  unfold industrialRefinedBreach
  rw [hd, hm]
  decide

@[legal_model] structure InternalMaterialDustCase where
  industrialProductionEnterprise : FactStatus
  sealingFencingCoveringCleaningWateringMeasuresTaken : FactStatus

@[legal_model] def internalMaterialDustBreach (c : InternalMaterialDustCase) : FactStatus :=
  c.industrialProductionEnterprise.and
    c.sealingFencingCoveringCleaningWateringMeasuresTaken.not

@[legal_model] structure InternalMaterialDustOutcome where
  duty : FactStatus
  breach : FactStatus

@[legal_model] def internalMaterialDust :
    LegalModel (InternalMaterialDustCase → InternalMaterialDustOutcome) :=
  ⟨{ source := art217p2
     methods := [.literal]
     conclusion := "工业生产企业应采取密闭、围挡、遮盖、清扫、洒水等措施，减少内部物料堆存、传输、装卸等环节产生的粉尘和气态污染物排放；未采取相应措施构成本款义务的违反状态。"
     scopeNote := "以是否采取密闭、围挡、遮盖、清扫、洒水等措施作为履行输入，不要求每项措施同时全部采取；措施对具体环节的充分性与“等”措施范围由外部证据核定。"
     assumptions := ["是否属于工业生产企业、是否采取密闭、围挡、遮盖、清扫、洒水等措施由外部证据核定。"]
     externalFacts := ["是否属于工业生产企业、是否采取密闭、围挡、遮盖、清扫、洒水等措施。"] },
   fun c => ⟨c.industrialProductionEnterprise, internalMaterialDustBreach c⟩⟩

theorem industrial_internal_material_dust_breach_iff (c : InternalMaterialDustCase) :
    (internalMaterialDust.expected c).breach = .established ↔
      c.industrialProductionEnterprise = .established ∧
      c.sealingFencingCoveringCleaningWateringMeasuresTaken = .negated := by
  change internalMaterialDustBreach c = .established ↔ _
  unfold internalMaterialDustBreach
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff]

/-- 是否采取相应防尘措施未核定时，不得推定违反成立。 -/
theorem industrial_internal_material_dust_unknown (c : InternalMaterialDustCase)
    (hd : c.industrialProductionEnterprise = .established)
    (hm : c.sealingFencingCoveringCleaningWateringMeasuresTaken = .undetermined) :
    (internalMaterialDust.expected c).breach = .undetermined := by
  change internalMaterialDustBreach c = .undetermined
  unfold internalMaterialDustBreach
  rw [hd, hm]
  decide

/-! ## 第 218 条：可燃性气体回收利用、污染防治与回收装置异常处理 -/

@[legal_source] def art218p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 218, "1"⟩
  quotation := "工业生产、垃圾填埋和其他活动产生的可燃性气体应当回收利用，不具备回收利用条件的，应当进行污染防治处理。"

@[legal_source] def art218p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 218, "2"⟩
  quotation := "可燃性气体回收利用装置不能正常作业的，应当及时修复或者更新。在回收利用装置不能正常作业期间确需排放可燃性气体的，应当将排放的可燃性气体充分燃烧或者采取其他控制大气污染物排放的措施，并向当地生态环境主管部门报告，按照要求限期修复或者更新。"

@[legal_model] structure CombustibleGasGeneration where
  activityGeneratingCombustibleGas : FactStatus
  recoveredOrUtilized : FactStatus
  noRecoveryUtilizationConditions : FactStatus
  pollutionPreventionTreatmentDone : FactStatus

@[legal_model] def combustibleGasDuty (g : CombustibleGasGeneration) : FactStatus :=
  g.activityGeneratingCombustibleGas

@[legal_model] def combustibleGasCompliant (g : CombustibleGasGeneration) : FactStatus :=
  g.recoveredOrUtilized.or
    (g.noRecoveryUtilizationConditions.and g.pollutionPreventionTreatmentDone)

@[legal_model] def combustibleGasRecoveryBreach (g : CombustibleGasGeneration) : FactStatus :=
  (combustibleGasDuty g).and (combustibleGasCompliant g).not

@[legal_model] structure CombustibleGasGenerationOutcome where
  duty : FactStatus
  breach : FactStatus

@[legal_model] def combustibleGasGeneration :
    LegalModel (CombustibleGasGeneration → CombustibleGasGenerationOutcome) :=
  ⟨{ source := art218p1
     methods := [.literal]
     conclusion := "工业生产、垃圾填埋和其他活动产生的可燃性气体应回收利用；不具备回收利用条件的，应进行污染防治处理。已回收利用或在不具备条件时已进行污染防治处理的，不成立违反；两者均不满足构成违反状态。"
     scopeNote := "“不具备回收利用条件”由外部证据核定；回收利用与不具备条件时的污染防治处理为替代履行路径。仅判断本款义务与违反状态，不自行确定回收利用技术条件。"
     assumptions := ["是否从事产生可燃性气体的活动、是否回收利用、是否不具备回收利用条件、是否进行污染防治处理分别由外部证据核定。"]
     externalFacts := ["是否属于工业生产、垃圾填埋或其他产生可燃性气体的活动、是否回收利用可燃性气体、是否不具备回收利用条件、是否进行污染防治处理。"] },
   fun g => ⟨combustibleGasDuty g, combustibleGasRecoveryBreach g⟩⟩

theorem combustible_gas_recovery_breach_iff (g : CombustibleGasGeneration) :
    (combustibleGasGeneration.expected g).breach = .established ↔
      g.activityGeneratingCombustibleGas = .established ∧
      g.recoveredOrUtilized = .negated ∧
      (g.noRecoveryUtilizationConditions = .negated ∨
        g.pollutionPreventionTreatmentDone = .negated) := by
  change combustibleGasRecoveryBreach g = .established ↔ _
  unfold combustibleGasRecoveryBreach combustibleGasDuty combustibleGasCompliant
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff,
      FactStatus.or_eq_negated_iff, fs_and_negated_iff]

/-- 不具备回收利用条件但已完成污染防治处理的，不成立违反。 -/
theorem combustible_gas_no_conditions_treated_compliant (g : CombustibleGasGeneration)
    (ha : g.activityGeneratingCombustibleGas = .established)
    (hr : g.recoveredOrUtilized = .negated)
    (hc : g.noRecoveryUtilizationConditions = .established)
    (ht : g.pollutionPreventionTreatmentDone = .established) :
    (combustibleGasGeneration.expected g).breach = .negated := by
  change combustibleGasRecoveryBreach g = .negated
  unfold combustibleGasRecoveryBreach combustibleGasDuty combustibleGasCompliant
  rw [ha, hr, hc, ht]
  decide

/-- 已回收利用可燃性气体的，违反不成立。 -/
theorem combustible_gas_recovered_compliant (g : CombustibleGasGeneration)
    (hr : g.recoveredOrUtilized = .established) :
    (combustibleGasGeneration.expected g).breach = .negated := by
  change combustibleGasRecoveryBreach g = .negated
  unfold combustibleGasRecoveryBreach combustibleGasDuty combustibleGasCompliant
  have hcomp : g.recoveredOrUtilized.or
      (g.noRecoveryUtilizationConditions.and g.pollutionPreventionTreatmentDone) =
      .established := by
    rw [hr]
    exact fs_or_established_left _
  rw [hcomp]
  exact fs_and_negated_right _

/-- 是否具备回收利用条件未核定但已进行污染防治处理时，不得推定违反成立。 -/
theorem combustible_gas_unknown_conditions (g : CombustibleGasGeneration)
    (ha : g.activityGeneratingCombustibleGas = .established)
    (hr : g.recoveredOrUtilized = .negated)
    (hc : g.noRecoveryUtilizationConditions = .undetermined)
    (ht : g.pollutionPreventionTreatmentDone = .established) :
    (combustibleGasGeneration.expected g).breach = .undetermined := by
  change combustibleGasRecoveryBreach g = .undetermined
  unfold combustibleGasRecoveryBreach combustibleGasDuty combustibleGasCompliant
  rw [ha, hr, hc, ht]
  decide

@[legal_model] structure CombustibleGasRecoveryDevice where
  recoveryDeviceAbnormal : FactStatus
  repairedOrReplacedPromptly : FactStatus
  necessaryToDischarge : FactStatus
  burnedOrOtherEmissionControl : FactStatus
  reportedToLocalEcologyDept : FactStatus
  repairedOrReplacedWithinDeadline : FactStatus

@[legal_model] def combustibleDevicePromptRepairDuty (d : CombustibleGasRecoveryDevice) :
    FactStatus :=
  d.recoveryDeviceAbnormal

@[legal_model] def combustibleDevicePromptRepairBreach (d : CombustibleGasRecoveryDevice) :
    FactStatus :=
  (combustibleDevicePromptRepairDuty d).and d.repairedOrReplacedPromptly.not

@[legal_model] def combustibleDeviceNecessaryDischargeDuty
    (d : CombustibleGasRecoveryDevice) : FactStatus :=
  d.recoveryDeviceAbnormal.and d.necessaryToDischarge

@[legal_model] def combustibleDeviceDischargeControlBreach
    (d : CombustibleGasRecoveryDevice) : FactStatus :=
  (combustibleDeviceNecessaryDischargeDuty d).and d.burnedOrOtherEmissionControl.not

@[legal_model] def combustibleDeviceReportBreach (d : CombustibleGasRecoveryDevice) :
    FactStatus :=
  (combustibleDeviceNecessaryDischargeDuty d).and d.reportedToLocalEcologyDept.not

@[legal_model] def combustibleDeviceDeadlineRepairBreach
    (d : CombustibleGasRecoveryDevice) : FactStatus :=
  (combustibleDeviceNecessaryDischargeDuty d).and
    d.repairedOrReplacedWithinDeadline.not

@[legal_model] structure CombustibleGasDeviceOutcome where
  promptRepairBreach : FactStatus
  necessaryDischargeDuty : FactStatus
  dischargeControlBreach : FactStatus
  reportBreach : FactStatus
  deadlineRepairBreach : FactStatus

@[legal_model] def combustibleGasDevice :
    LegalModel (CombustibleGasRecoveryDevice → CombustibleGasDeviceOutcome) :=
  ⟨{ source := art218p2
     methods := [.literal]
     conclusion := "可燃性气体回收利用装置不能正常作业的，应及时修复或者更新；在装置不能正常作业期间确需排放可燃性气体的，应充分燃烧或采取其他控制措施，并向当地生态环境主管部门报告，按要求限期修复或更新。各项义务分别判断，均不履行构成相应违反状态。"
     scopeNote := "“确需排放”作为独立要件由外部证据核定；前句“及时修复或者更新”与后句“按照要求限期修复或者更新”分别建模，二者时间要求是否重合及具体期限由外部核定。仅判断本款义务与违反状态，不自行确定报告形式或期限。"
     assumptions := ["装置是否不能正常作业、是否及时修复或更新、是否确需排放、是否充分燃烧或采取其他控制措施、是否向当地生态环境主管部门报告、是否按要求限期修复或更新分别由外部证据核定。"]
     externalFacts := ["回收利用装置是否不能正常作业、是否及时修复或者更新、是否确需排放可燃性气体、是否充分燃烧或采取其他控制大气污染物排放的措施、是否向当地生态环境主管部门报告、是否按照要求限期修复或者更新。"] },
   fun d => ⟨combustibleDevicePromptRepairBreach d,
     combustibleDeviceNecessaryDischargeDuty d,
     combustibleDeviceDischargeControlBreach d,
     combustibleDeviceReportBreach d,
     combustibleDeviceDeadlineRepairBreach d⟩⟩

theorem combustible_device_prompt_repair_breach_iff
    (d : CombustibleGasRecoveryDevice) :
    (combustibleGasDevice.expected d).promptRepairBreach = .established ↔
      d.recoveryDeviceAbnormal = .established ∧
      d.repairedOrReplacedPromptly = .negated := by
  change combustibleDevicePromptRepairBreach d = .established ↔ _
  unfold combustibleDevicePromptRepairBreach combustibleDevicePromptRepairDuty
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff]

theorem combustible_device_discharge_control_breach_iff
    (d : CombustibleGasRecoveryDevice) :
    (combustibleGasDevice.expected d).dischargeControlBreach = .established ↔
      d.recoveryDeviceAbnormal = .established ∧
      d.necessaryToDischarge = .established ∧
      d.burnedOrOtherEmissionControl = .negated := by
  change combustibleDeviceDischargeControlBreach d = .established ↔ _
  unfold combustibleDeviceDischargeControlBreach
    combustibleDeviceNecessaryDischargeDuty
  rw [fs_and3_established_iff, fs_not_eq_established_iff]

theorem combustible_device_report_breach_iff
    (d : CombustibleGasRecoveryDevice) :
    (combustibleGasDevice.expected d).reportBreach = .established ↔
      d.recoveryDeviceAbnormal = .established ∧
      d.necessaryToDischarge = .established ∧
      d.reportedToLocalEcologyDept = .negated := by
  change combustibleDeviceReportBreach d = .established ↔ _
  unfold combustibleDeviceReportBreach combustibleDeviceNecessaryDischargeDuty
  rw [fs_and3_established_iff, fs_not_eq_established_iff]

theorem combustible_device_deadline_repair_breach_iff
    (d : CombustibleGasRecoveryDevice) :
    (combustibleGasDevice.expected d).deadlineRepairBreach = .established ↔
      d.recoveryDeviceAbnormal = .established ∧
      d.necessaryToDischarge = .established ∧
      d.repairedOrReplacedWithinDeadline = .negated := by
  change combustibleDeviceDeadlineRepairBreach d = .established ↔ _
  unfold combustibleDeviceDeadlineRepairBreach combustibleDeviceNecessaryDischargeDuty
  rw [fs_and3_established_iff, fs_not_eq_established_iff]

/-- 装置异常但并非确需排放时，第2款后句的三项排放相关义务不触发。 -/
theorem combustible_device_not_necessary_discharge
    (d : CombustibleGasRecoveryDevice)
    (ha : d.recoveryDeviceAbnormal = .established)
    (hn : d.necessaryToDischarge = .negated) :
    (combustibleGasDevice.expected d).necessaryDischargeDuty = .negated ∧
    (combustibleGasDevice.expected d).dischargeControlBreach = .negated ∧
    (combustibleGasDevice.expected d).reportBreach = .negated ∧
    (combustibleGasDevice.expected d).deadlineRepairBreach = .negated := by
  change combustibleDeviceNecessaryDischargeDuty d = .negated ∧
    combustibleDeviceDischargeControlBreach d = .negated ∧
    combustibleDeviceReportBreach d = .negated ∧
    combustibleDeviceDeadlineRepairBreach d = .negated
  unfold combustibleDeviceDischargeControlBreach combustibleDeviceReportBreach
    combustibleDeviceDeadlineRepairBreach combustibleDeviceNecessaryDischargeDuty
  rw [ha, hn]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 是否确需排放未核定时，第2款后句三项违反状态均保持未定。 -/
theorem combustible_device_unknown_necessity
    (d : CombustibleGasRecoveryDevice)
    (ha : d.recoveryDeviceAbnormal = .established)
    (hn : d.necessaryToDischarge = .undetermined)
    (hb : d.burnedOrOtherEmissionControl = .negated)
    (hr : d.reportedToLocalEcologyDept = .negated)
    (hd : d.repairedOrReplacedWithinDeadline = .negated) :
    (combustibleGasDevice.expected d).necessaryDischargeDuty = .undetermined ∧
    (combustibleGasDevice.expected d).dischargeControlBreach = .undetermined ∧
    (combustibleGasDevice.expected d).reportBreach = .undetermined ∧
    (combustibleGasDevice.expected d).deadlineRepairBreach = .undetermined := by
  change combustibleDeviceNecessaryDischargeDuty d = .undetermined ∧
    combustibleDeviceDischargeControlBreach d = .undetermined ∧
    combustibleDeviceReportBreach d = .undetermined ∧
    combustibleDeviceDeadlineRepairBreach d = .undetermined
  unfold combustibleDeviceDischargeControlBreach combustibleDeviceReportBreach
    combustibleDeviceDeadlineRepairBreach combustibleDeviceNecessaryDischargeDuty
  rw [ha, hn, hb, hr, hd]
  decide

/-! ## 第 220 条：重点用车单位重型货车排放管理纳入污染防治责任制度 -/

@[legal_source] def art220p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 220, "1"⟩
  quotation := "重型货车使用较多的重点用车单位应当按照国家规定，将运输及装卸环节排放管理纳入单位污染防治责任制度，加强重型货车大气污染防治。"

@[legal_model] structure HeavyTruckKeyUnit where
  keyVehicleUseUnit : FactStatus
  transportAndLoadingEmissionManagementIncorporated : FactStatus

@[legal_model] def heavyTruckUnitDuty (u : HeavyTruckKeyUnit) : FactStatus :=
  u.keyVehicleUseUnit

@[legal_model] def heavyTruckUnitBreach (u : HeavyTruckKeyUnit) : FactStatus :=
  (heavyTruckUnitDuty u).and u.transportAndLoadingEmissionManagementIncorporated.not

@[legal_model] structure HeavyTruckUnitOutcome where
  duty : FactStatus
  breach : FactStatus

@[legal_model] def heavyTruckKeyUnit :
    LegalModel (HeavyTruckKeyUnit → HeavyTruckUnitOutcome) :=
  ⟨{ source := art220p1
     methods := [.literal]
     conclusion := "重型货车使用较多的重点用车单位应按照国家规定，将运输及装卸环节排放管理纳入单位污染防治责任制度；未纳入构成本条义务的违反状态。"
     scopeNote := "“重点用车单位”“按照国家规定”的认定由外部证据核定；“加强重型货车大气污染防治”为制度目标，本模型以是否将运输及装卸环节排放管理纳入污染防治责任制度作为可判定履行输入，不另设抽象强度标准。"
     assumptions := ["是否属于重型货车使用较多的重点用车单位、是否将运输及装卸环节排放管理纳入单位污染防治责任制度由外部证据核定。"]
     externalFacts := ["是否属于重型货车使用较多的重点用车单位、是否将运输及装卸环节排放管理纳入单位污染防治责任制度。"] },
   fun u => ⟨heavyTruckUnitDuty u, heavyTruckUnitBreach u⟩⟩

theorem heavy_truck_unit_breach_iff (u : HeavyTruckKeyUnit) :
    (heavyTruckKeyUnit.expected u).breach = .established ↔
      u.keyVehicleUseUnit = .established ∧
      u.transportAndLoadingEmissionManagementIncorporated = .negated := by
  change heavyTruckUnitBreach u = .established ↔ _
  unfold heavyTruckUnitBreach heavyTruckUnitDuty
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff]

/-- 是否纳入污染防治责任制度未核定时，不得推定违反成立。 -/
theorem heavy_truck_unit_unknown (u : HeavyTruckKeyUnit)
    (hd : u.keyVehicleUseUnit = .established)
    (hi : u.transportAndLoadingEmissionManagementIncorporated = .undetermined) :
    (heavyTruckKeyUnit.expected u).breach = .undetermined := by
  change heavyTruckUnitBreach u = .undetermined
  unfold heavyTruckUnitBreach heavyTruckUnitDuty
  rw [hd, hi]
  decide

/-! ## 第 221 条：机动车船、非道路移动机械及其发动机排放标准 -/

@[legal_source] def art221p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 221, "1"⟩
  quotation := "机动车船、非道路移动机械及其发动机不得超过标准排放大气污染物。"

@[legal_source] def art221p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 221, "2"⟩
  quotation := "禁止生产、进口或者销售不符合大气污染物排放标准的机动车船、非道路移动机械及其发动机。"

@[legal_model] structure EmissionStandardCase where
  listedVehicleVesselMachineryOrEngine : FactStatus
  exceedsStandardEmission : FactStatus

@[legal_model] def exceedStandardBan (c : EmissionStandardCase) : FactStatus :=
  c.listedVehicleVesselMachineryOrEngine.and c.exceedsStandardEmission

@[legal_model] def emissionStandard :
    LegalModel (EmissionStandardCase → FactStatus) :=
  ⟨{ source := art221p1
     methods := [.literal]
     conclusion := "机动车船、非道路移动机械及其发动机不得超过标准排放大气污染物；属于列举对象且超过标准排放的，落入禁止。"
     scopeNote := "仅判断本款超标排放禁止，不自行设定排放标准数值；未超过标准或超标事实未核定时不推定禁止成立。不将非列举对象当然纳入本款。"
     assumptions := ["对象是否属于机动车船、非道路移动机械及其发动机、是否超过标准排放大气污染物由外部证据核定。"]
     externalFacts := ["是否属于机动车船、非道路移动机械及其发动机、是否超过标准排放大气污染物。"] },
   exceedStandardBan⟩

theorem exceed_standard_emission_ban_iff (c : EmissionStandardCase) :
    emissionStandard.expected c = .established ↔
      c.listedVehicleVesselMachineryOrEngine = .established ∧
      c.exceedsStandardEmission = .established := by
  change exceedStandardBan c = .established ↔ _
  unfold exceedStandardBan
  rw [FactStatus.and_eq_established_iff]

/-- 是否超过标准排放未核定时，不得推定禁止成立。 -/
theorem exceed_standard_emission_unknown (c : EmissionStandardCase)
    (hs : c.listedVehicleVesselMachineryOrEngine = .established)
    (he : c.exceedsStandardEmission = .undetermined) :
    emissionStandard.expected c = .undetermined := by
  change exceedStandardBan c = .undetermined
  unfold exceedStandardBan
  rw [hs, he]
  decide

/-- 未超过标准排放时，本款禁止不成立。 -/
theorem exceed_standard_emission_compliant (c : EmissionStandardCase)
    (he : c.exceedsStandardEmission = .negated) :
    emissionStandard.expected c = .negated := by
  change exceedStandardBan c = .negated
  unfold exceedStandardBan
  rw [he]
  exact fs_and_negated_right _

@[legal_model] structure NoncompliantProductConduct where
  noncompliantVehicleVesselMachineryOrEngine : FactStatus
  producing : FactStatus
  importing : FactStatus
  selling : FactStatus

@[legal_model] def noncompliantProductionBan (c : NoncompliantProductConduct) : FactStatus :=
  c.noncompliantVehicleVesselMachineryOrEngine.and c.producing

@[legal_model] def noncompliantImportBan (c : NoncompliantProductConduct) : FactStatus :=
  c.noncompliantVehicleVesselMachineryOrEngine.and c.importing

@[legal_model] def noncompliantSaleBan (c : NoncompliantProductConduct) : FactStatus :=
  c.noncompliantVehicleVesselMachineryOrEngine.and c.selling

@[legal_model] structure NoncompliantProductOutcome where
  productionBan : FactStatus
  importBan : FactStatus
  saleBan : FactStatus

@[legal_model] def noncompliantProduct :
    LegalModel (NoncompliantProductConduct → NoncompliantProductOutcome) :=
  ⟨{ source := art221p2
     methods := [.literal]
     conclusion := "禁止生产、进口或者销售不符合大气污染物排放标准的机动车船、非道路移动机械及其发动机；三项行为分别判断，具备不符合标准对象与相应行为即落入禁止。"
     scopeNote := "仅判断本款三项禁止，不判断是否已实际交付、销售渠道或其他法律责任；“不符合标准”以外部核定为准，不自行设定标准数值。"
     assumptions := ["对象是否符合大气污染物排放标准、是否从事生产、进口或者销售分别由外部证据核定。"]
     externalFacts := ["机动车船、非道路移动机械及其发动机是否符合大气污染物排放标准、是否生产、进口或者销售。"] },
   fun c => ⟨noncompliantProductionBan c, noncompliantImportBan c,
     noncompliantSaleBan c⟩⟩

theorem noncompliant_product_production_ban_iff (c : NoncompliantProductConduct) :
    (noncompliantProduct.expected c).productionBan = .established ↔
      c.noncompliantVehicleVesselMachineryOrEngine = .established ∧
      c.producing = .established := by
  change noncompliantProductionBan c = .established ↔ _
  unfold noncompliantProductionBan
  rw [FactStatus.and_eq_established_iff]

theorem noncompliant_product_import_ban_iff (c : NoncompliantProductConduct) :
    (noncompliantProduct.expected c).importBan = .established ↔
      c.noncompliantVehicleVesselMachineryOrEngine = .established ∧
      c.importing = .established := by
  change noncompliantImportBan c = .established ↔ _
  unfold noncompliantImportBan
  rw [FactStatus.and_eq_established_iff]

theorem noncompliant_product_sale_ban_iff (c : NoncompliantProductConduct) :
    (noncompliantProduct.expected c).saleBan = .established ↔
      c.noncompliantVehicleVesselMachineryOrEngine = .established ∧
      c.selling = .established := by
  change noncompliantSaleBan c = .established ↔ _
  unfold noncompliantSaleBan
  rw [FactStatus.and_eq_established_iff]

/-- 是否符合排放标准未核定时，生产、进口、销售三项禁止均不得推定成立。 -/
theorem noncompliant_product_unknown_status (c : NoncompliantProductConduct)
    (h : c.noncompliantVehicleVesselMachineryOrEngine = .undetermined) :
    (noncompliantProduct.expected c).productionBan ≠ .established ∧
    (noncompliantProduct.expected c).importBan ≠ .established ∧
    (noncompliantProduct.expected c).saleBan ≠ .established := by
  have hne : c.noncompliantVehicleVesselMachineryOrEngine ≠ .established := by
    rw [h]; decide
  change noncompliantProductionBan c ≠ .established ∧
    noncompliantImportBan c ≠ .established ∧
    noncompliantSaleBan c ≠ .established
  unfold noncompliantProductionBan noncompliantImportBan noncompliantSaleBan
  exact ⟨fs_and_ne_established _ _ hne, fs_and_ne_established _ _ hne,
    fs_and_ne_established _ _ hne⟩

/-- 对象符合排放标准时，三项禁止均不成立。 -/
theorem noncompliant_product_compliant_no_ban (c : NoncompliantProductConduct)
    (h : c.noncompliantVehicleVesselMachineryOrEngine = .negated) :
    (noncompliantProduct.expected c).productionBan = .negated ∧
    (noncompliantProduct.expected c).importBan = .negated ∧
    (noncompliantProduct.expected c).saleBan = .negated := by
  change noncompliantProductionBan c = .negated ∧
    noncompliantImportBan c = .negated ∧ noncompliantSaleBan c = .negated
  unfold noncompliantProductionBan noncompliantImportBan noncompliantSaleBan
  rw [h]
  exact ⟨fs_and_negated_left _, fs_and_negated_left _, fs_and_negated_left _⟩

/-! ## 第 222 条：新生产机动车、非道路移动机械及其发动机排放检验与信息公开 -/

@[legal_source] def art222p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 222, "1"⟩
  quotation := "机动车、非道路移动机械及其发动机生产企业应当对新生产的机动车、非道路移动机械及其发动机进行排放检验。经检验合格的，方可出厂销售。检验信息应当向社会公开，并报生态环境主管部门备案。"

@[legal_model] structure NewVehicleInspectionCase where
  manufacturerOfListedProducts : FactStatus
  newlyProducedListedProduct : FactStatus
  emissionInspectionConducted : FactStatus
  emissionInspectionPassed : FactStatus
  leftFactoryForSale : FactStatus
  inspectionInfoDisclosedToSociety : FactStatus
  inspectionInfoFiledWithEcologyDept : FactStatus

@[legal_model] def newProductInspectionDuty (c : NewVehicleInspectionCase) : FactStatus :=
  c.manufacturerOfListedProducts.and c.newlyProducedListedProduct

@[legal_model] def newProductInspectionBreach (c : NewVehicleInspectionCase) : FactStatus :=
  (newProductInspectionDuty c).and c.emissionInspectionConducted.not

@[legal_model] def newProductSaleWithoutPassBan (c : NewVehicleInspectionCase) : FactStatus :=
  ((newProductInspectionDuty c).and c.leftFactoryForSale).and
    c.emissionInspectionPassed.not

@[legal_model] def newProductInfoDisclosureBreach (c : NewVehicleInspectionCase) : FactStatus :=
  (newProductInspectionDuty c).and c.inspectionInfoDisclosedToSociety.not

@[legal_model] def newProductInfoFilingBreach (c : NewVehicleInspectionCase) : FactStatus :=
  (newProductInspectionDuty c).and c.inspectionInfoFiledWithEcologyDept.not

@[legal_model] structure NewVehicleInspectionOutcome where
  inspectionDuty : FactStatus
  inspectionBreach : FactStatus
  saleWithoutPassBan : FactStatus
  infoDisclosureBreach : FactStatus
  infoFilingBreach : FactStatus

@[legal_model] def newVehicleInspection :
    LegalModel (NewVehicleInspectionCase → NewVehicleInspectionOutcome) :=
  ⟨{ source := art222p1
     methods := [.literal]
     conclusion := "机动车、非道路移动机械及其发动机生产企业应对新生产的产品进行排放检验；经检验合格方可出厂销售；检验信息应向社会公开并报生态环境主管部门备案。检验义务、未经合格出厂销售禁止、信息公开义务与备案义务分别判断。"
     scopeNote := "第2款“可以”监督检查权限及有关部门配合规定未编码为强制义务。本模型仅判断第1款义务与禁止，不判断检验机构资质、公开形式或备案程序细节；检验是否合格、是否公开及备案由外部证据核定。"
     assumptions := ["是否属于生产企业、是否为新生产产品、是否进行排放检验、是否检验合格、是否出厂销售、是否向社会公开检验信息、是否报生态环境主管部门备案分别由外部证据核定。"]
     externalFacts := ["是否属于机动车、非道路移动机械及其发动机生产企业、是否为新生产产品、是否进行排放检验、是否经检验合格、是否出厂销售、检验信息是否向社会公开、是否报生态环境主管部门备案。"] },
   fun c => ⟨newProductInspectionDuty c, newProductInspectionBreach c,
     newProductSaleWithoutPassBan c, newProductInfoDisclosureBreach c,
     newProductInfoFilingBreach c⟩⟩

theorem new_product_inspection_breach_iff (c : NewVehicleInspectionCase) :
    (newVehicleInspection.expected c).inspectionBreach = .established ↔
      c.manufacturerOfListedProducts = .established ∧
      c.newlyProducedListedProduct = .established ∧
      c.emissionInspectionConducted = .negated := by
  change newProductInspectionBreach c = .established ↔ _
  unfold newProductInspectionBreach newProductInspectionDuty
  rw [fs_and3_established_iff, fs_not_eq_established_iff]

theorem new_product_sale_without_pass_ban_iff (c : NewVehicleInspectionCase) :
    (newVehicleInspection.expected c).saleWithoutPassBan = .established ↔
      c.manufacturerOfListedProducts = .established ∧
      c.newlyProducedListedProduct = .established ∧
      c.leftFactoryForSale = .established ∧
      c.emissionInspectionPassed = .negated := by
  change newProductSaleWithoutPassBan c = .established ↔ _
  unfold newProductSaleWithoutPassBan
  rw [fs_and3_established_iff, fs_not_eq_established_iff]
  have hduty : newProductInspectionDuty c = .established ↔
      c.manufacturerOfListedProducts = .established ∧
      c.newlyProducedListedProduct = .established := by
    unfold newProductInspectionDuty
    rw [FactStatus.and_eq_established_iff]
  rw [hduty]
  constructor
  · rintro ⟨⟨hm, hn⟩, hl, hp⟩; exact ⟨hm, hn, hl, hp⟩
  · rintro ⟨hm, hn, hl, hp⟩; exact ⟨⟨hm, hn⟩, hl, hp⟩

theorem new_product_info_disclosure_breach_iff (c : NewVehicleInspectionCase) :
    (newVehicleInspection.expected c).infoDisclosureBreach = .established ↔
      c.manufacturerOfListedProducts = .established ∧
      c.newlyProducedListedProduct = .established ∧
      c.inspectionInfoDisclosedToSociety = .negated := by
  change newProductInfoDisclosureBreach c = .established ↔ _
  unfold newProductInfoDisclosureBreach newProductInspectionDuty
  rw [fs_and3_established_iff, fs_not_eq_established_iff]

theorem new_product_info_filing_breach_iff (c : NewVehicleInspectionCase) :
    (newVehicleInspection.expected c).infoFilingBreach = .established ↔
      c.manufacturerOfListedProducts = .established ∧
      c.newlyProducedListedProduct = .established ∧
      c.inspectionInfoFiledWithEcologyDept = .negated := by
  change newProductInfoFilingBreach c = .established ↔ _
  unfold newProductInfoFilingBreach newProductInspectionDuty
  rw [fs_and3_established_iff, fs_not_eq_established_iff]

/-- 检验是否合格未核定时，不得推定未经合格出厂销售禁止成立。 -/
theorem new_product_unknown_pass_not_ban (c : NewVehicleInspectionCase)
    (hm : c.manufacturerOfListedProducts = .established)
    (hn : c.newlyProducedListedProduct = .established)
    (hl : c.leftFactoryForSale = .established)
    (hp : c.emissionInspectionPassed = .undetermined) :
    (newVehicleInspection.expected c).saleWithoutPassBan = .undetermined := by
  change newProductSaleWithoutPassBan c = .undetermined
  unfold newProductSaleWithoutPassBan newProductInspectionDuty
  rw [hm, hn, hl, hp]
  decide

/-! ## 第 223 条：在用机动车定期排放检验、道路行驶与安全技术检验合格标志 -/

@[legal_source] def art223p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 223, "1"⟩
  quotation := "在用机动车应当按照规定，由机动车排放检验机构定期对其进行排放检验。经检验合格的，方可上道路行驶。未经检验合格的，公安机关交通管理部门不得核发安全技术检验合格标志。"

@[legal_model] structure InUseVehicleInspectionCase where
  inUseMotorVehicle : FactStatus
  periodicInspectionDoneByInstitution : FactStatus
  inspectionPassed : FactStatus
  drivenOnRoad : FactStatus
  safetyMarkIssuedByTrafficDept : FactStatus

@[legal_model] def inUseVehiclePeriodicInspectionDuty
    (v : InUseVehicleInspectionCase) : FactStatus :=
  v.inUseMotorVehicle

@[legal_model] def inUseVehiclePeriodicInspectionBreach
    (v : InUseVehicleInspectionCase) : FactStatus :=
  (inUseVehiclePeriodicInspectionDuty v).and
    v.periodicInspectionDoneByInstitution.not

@[legal_model] def inUseVehicleRoadUseWithoutPassBan
    (v : InUseVehicleInspectionCase) : FactStatus :=
  (v.inUseMotorVehicle.and v.drivenOnRoad).and v.inspectionPassed.not

@[legal_model] def unlawfulSafetyMarkIssuance
    (v : InUseVehicleInspectionCase) : FactStatus :=
  (v.inUseMotorVehicle.and v.safetyMarkIssuedByTrafficDept).and
    v.inspectionPassed.not

@[legal_model] structure InUseVehicleInspectionOutcome where
  periodicInspectionDuty : FactStatus
  periodicInspectionBreach : FactStatus
  roadUseWithoutPassBan : FactStatus
  unlawfulSafetyMarkIssuance : FactStatus

@[legal_model] def inUseVehicleInspection :
    LegalModel (InUseVehicleInspectionCase → InUseVehicleInspectionOutcome) :=
  ⟨{ source := art223p1
     methods := [.literal]
     conclusion := "在用机动车应按规定由机动车排放检验机构定期进行排放检验；经检验合格方可上道路行驶；未经检验合格的，公安机关交通管理部门不得核发安全技术检验合格标志。定期检验义务、未合格上路禁止与公权力机关未合格不得核发标志分别判断。"
     scopeNote := "第2款“可以”监督抽测权限与第3款排放控制系统定义未编码为强制义务或私人禁止。本模型仅判断第1款；对公权力机关仅依“不得核发”文义判断未经检验合格而核发标志的违反状态，不判断检验机构资质、抽测程序或其他许可。"
     assumptions := ["是否属于在用机动车、是否由机动车排放检验机构定期检验、是否检验合格、是否上道路行驶、公安机关交通管理部门是否核发安全技术检验合格标志分别由外部证据核定。"]
     externalFacts := ["是否属于在用机动车、是否按规定由机动车排放检验机构定期进行排放检验、是否经检验合格、是否上道路行驶、是否由公安机关交通管理部门核发安全技术检验合格标志。"] },
   fun v => ⟨inUseVehiclePeriodicInspectionDuty v,
     inUseVehiclePeriodicInspectionBreach v,
     inUseVehicleRoadUseWithoutPassBan v,
     unlawfulSafetyMarkIssuance v⟩⟩

theorem in_use_vehicle_periodic_inspection_breach_iff
    (v : InUseVehicleInspectionCase) :
    (inUseVehicleInspection.expected v).periodicInspectionBreach = .established ↔
      v.inUseMotorVehicle = .established ∧
      v.periodicInspectionDoneByInstitution = .negated := by
  change inUseVehiclePeriodicInspectionBreach v = .established ↔ _
  unfold inUseVehiclePeriodicInspectionBreach inUseVehiclePeriodicInspectionDuty
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff]

theorem in_use_vehicle_road_use_without_pass_ban_iff
    (v : InUseVehicleInspectionCase) :
    (inUseVehicleInspection.expected v).roadUseWithoutPassBan = .established ↔
      v.inUseMotorVehicle = .established ∧
      v.drivenOnRoad = .established ∧
      v.inspectionPassed = .negated := by
  change inUseVehicleRoadUseWithoutPassBan v = .established ↔ _
  unfold inUseVehicleRoadUseWithoutPassBan
  rw [fs_and3_established_iff, fs_not_eq_established_iff]

theorem in_use_vehicle_unlawful_safety_mark_issuance_iff
    (v : InUseVehicleInspectionCase) :
    (inUseVehicleInspection.expected v).unlawfulSafetyMarkIssuance = .established ↔
      v.inUseMotorVehicle = .established ∧
      v.safetyMarkIssuedByTrafficDept = .established ∧
      v.inspectionPassed = .negated := by
  change unlawfulSafetyMarkIssuance v = .established ↔ _
  unfold unlawfulSafetyMarkIssuance
  rw [fs_and3_established_iff, fs_not_eq_established_iff]

/-- 检验是否合格未核定时，上路禁止与核发标志违反状态均保持未定。 -/
theorem in_use_vehicle_unknown_inspection (v : InUseVehicleInspectionCase)
    (hcar : v.inUseMotorVehicle = .established)
    (hper : v.periodicInspectionDoneByInstitution = .established)
    (hpass : v.inspectionPassed = .undetermined)
    (hroad : v.drivenOnRoad = .established)
    (hmark : v.safetyMarkIssuedByTrafficDept = .established) :
    (inUseVehicleInspection.expected v).periodicInspectionBreach = .negated ∧
    (inUseVehicleInspection.expected v).roadUseWithoutPassBan = .undetermined ∧
    (inUseVehicleInspection.expected v).unlawfulSafetyMarkIssuance = .undetermined := by
  change inUseVehiclePeriodicInspectionBreach v = .negated ∧
    inUseVehicleRoadUseWithoutPassBan v = .undetermined ∧
    unlawfulSafetyMarkIssuance v = .undetermined
  unfold inUseVehiclePeriodicInspectionBreach inUseVehiclePeriodicInspectionDuty
    inUseVehicleRoadUseWithoutPassBan unlawfulSafetyMarkIssuance
  rw [hcar, hper, hpass, hroad, hmark]
  decide

/-! ## 第 224 条：在用非道路移动机械与船舶排放不合格不得使用 -/

@[legal_source] def art224p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 224, "1"⟩
  quotation := "生态环境主管部门会同交通运输、住房城乡建设、农业农村、水行政等有关部门对在用非道路移动机械的大气污染物排放状况、排放控制系统运行情况进行监督检查；排放不合格的，不得使用。"

@[legal_source] def art224p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 224, "2"⟩
  quotation := "海事管理机构、渔业渔政主管部门应当在各自职责范围内对船舶的大气污染物排放状况、排放控制系统运行情况进行监督检查；排放不合格的，不得使用。"

@[legal_model] structure NonRoadMachineryUseCase where
  inUseNonRoadMobileMachinery : FactStatus
  emissionsUnqualified : FactStatus
  used : FactStatus

@[legal_model] def nonRoadMachineryUseBan (c : NonRoadMachineryUseCase) : FactStatus :=
  (c.inUseNonRoadMobileMachinery.and c.emissionsUnqualified).and c.used

@[legal_model] def nonRoadMachineryUse :
    LegalModel (NonRoadMachineryUseCase → FactStatus) :=
  ⟨{ source := art224p1
     methods := [.literal]
     conclusion := "在用非道路移动机械排放不合格的，不得使用；同时具备在用、排放不合格与实际使用三项事实时落入禁止。"
     scopeNote := "仅判断本款对排放不合格非道路移动机械的使用禁止；监督检查职权配置与“排放不合格”的检测认定由外部证据核定，不自行设定排放限值或检验程序。"
     assumptions := ["是否属于在用非道路移动机械、排放是否合格、是否实际使用分别由外部证据核定。"]
     externalFacts := ["是否属于在用非道路移动机械、大气污染物排放是否合格、是否使用。"] },
   nonRoadMachineryUseBan⟩

theorem non_road_machinery_use_ban_iff (c : NonRoadMachineryUseCase) :
    nonRoadMachineryUse.expected c = .established ↔
      c.inUseNonRoadMobileMachinery = .established ∧
      c.emissionsUnqualified = .established ∧
      c.used = .established := by
  change nonRoadMachineryUseBan c = .established ↔ _
  unfold nonRoadMachineryUseBan
  rw [fs_and3_established_iff]

/-- 排放是否合格未核定时，不得推定使用禁止成立。 -/
theorem non_road_machinery_unknown_emissions (c : NonRoadMachineryUseCase)
    (hm : c.inUseNonRoadMobileMachinery = .established)
    (he : c.emissionsUnqualified = .undetermined)
    (hu : c.used = .established) :
    nonRoadMachineryUse.expected c = .undetermined := by
  change nonRoadMachineryUseBan c = .undetermined
  unfold nonRoadMachineryUseBan
  rw [hm, he, hu]
  decide

/-- 排放合格时，本款使用禁止不成立。 -/
theorem non_road_machinery_qualified_compliant (c : NonRoadMachineryUseCase)
    (he : c.emissionsUnqualified = .negated) :
    nonRoadMachineryUse.expected c = .negated := by
  change nonRoadMachineryUseBan c = .negated
  unfold nonRoadMachineryUseBan
  rw [he]
  have hinner : (c.inUseNonRoadMobileMachinery.and .negated) = .negated :=
    fs_and_negated_right _
  rw [hinner]
  exact fs_and_negated_left _

@[legal_model] structure VesselUseCase where
  inUseVessel : FactStatus
  emissionsUnqualified : FactStatus
  used : FactStatus

@[legal_model] def vesselUseBan (c : VesselUseCase) : FactStatus :=
  (c.inUseVessel.and c.emissionsUnqualified).and c.used

@[legal_model] def vesselUse :
    LegalModel (VesselUseCase → FactStatus) :=
  ⟨{ source := art224p2
     methods := [.literal]
     conclusion := "船舶排放不合格的，不得使用；同时具备在用船舶、排放不合格与实际使用三项事实时落入禁止。"
     scopeNote := "仅判断本款对排放不合格船舶的使用禁止；海事管理机构、渔业渔政主管部门职责范围与排放不合格认定由外部证据核定，不自行设定排放限值或检验程序。"
     assumptions := ["是否属于在用船舶、排放是否合格、是否实际使用分别由外部证据核定。"]
     externalFacts := ["是否属于在用船舶、大气污染物排放是否合格、是否使用。"] },
   vesselUseBan⟩

theorem vessel_use_ban_iff (c : VesselUseCase) :
    vesselUse.expected c = .established ↔
      c.inUseVessel = .established ∧
      c.emissionsUnqualified = .established ∧ c.used = .established := by
  change vesselUseBan c = .established ↔ _
  unfold vesselUseBan
  rw [fs_and3_established_iff]

/-- 排放是否合格未核定时，不得推定船舶使用禁止成立。 -/
theorem vessel_unknown_emissions (c : VesselUseCase)
    (hv : c.inUseVessel = .established)
    (he : c.emissionsUnqualified = .undetermined)
    (hu : c.used = .established) :
    vesselUse.expected c = .undetermined := by
  change vesselUseBan c = .undetermined
  unfold vesselUseBan
  rw [hv, he, hu]
  decide

/-- 排放合格时，本款船舶使用禁止不成立。 -/
theorem vessel_qualified_compliant (c : VesselUseCase)
    (he : c.emissionsUnqualified = .negated) :
    vesselUse.expected c = .negated := by
  change vesselUseBan c = .negated
  unfold vesselUseBan
  rw [he]
  have hinner : (c.inUseVessel.and .negated) = .negated :=
    fs_and_negated_right _
  rw [hinner]
  exact fs_and_negated_left _

/-! ## 第 225 条：机动车、非道路移动机械排放检验机构义务 -/

@[legal_source] def art225p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 225, "1"⟩
  quotation := "机动车、非道路移动机械排放检验机构应当依法通过计量认证，使用经依法检定合格的机动车、非道路移动机械排放检验设备，按照国务院生态环境主管部门制定的规范，对机动车、非道路移动机械进行排放检验，并与生态环境主管部门联网，实现检验数据实时共享。机动车、非道路移动机械排放检验机构及其负责人应当对检验数据的真实性、准确性和完整性负责。"

@[legal_model] structure EmissionInspectionInstitution where
  emissionInspectionInstitution : FactStatus
  metrologicalCertified : FactStatus
  qualifiedInspectionEquipmentUsed : FactStatus
  inspectedPerStateCouncilNorms : FactStatus
  networkedForRealTimeDataSharing : FactStatus
  inspectionDataAuthentic : FactStatus
  inspectionDataAccurate : FactStatus
  inspectionDataComplete : FactStatus

@[legal_model] def institutionCertificationBreach (i : EmissionInspectionInstitution) :
    FactStatus :=
  i.emissionInspectionInstitution.and i.metrologicalCertified.not

@[legal_model] def institutionEquipmentBreach (i : EmissionInspectionInstitution) :
    FactStatus :=
  i.emissionInspectionInstitution.and i.qualifiedInspectionEquipmentUsed.not

@[legal_model] def institutionNormsBreach (i : EmissionInspectionInstitution) :
    FactStatus :=
  i.emissionInspectionInstitution.and i.inspectedPerStateCouncilNorms.not

@[legal_model] def institutionNetworkBreach (i : EmissionInspectionInstitution) :
    FactStatus :=
  i.emissionInspectionInstitution.and i.networkedForRealTimeDataSharing.not

@[legal_model] def institutionDataBreach (i : EmissionInspectionInstitution) :
    FactStatus :=
  i.emissionInspectionInstitution.and
    ((i.inspectionDataAuthentic.and i.inspectionDataAccurate).and
      i.inspectionDataComplete).not

@[legal_model] structure EmissionInspectionInstitutionOutcome where
  certificationBreach : FactStatus
  equipmentBreach : FactStatus
  normsBreach : FactStatus
  networkBreach : FactStatus
  dataBreach : FactStatus

@[legal_model] def emissionInspectionInstitutionModel :
    LegalModel (EmissionInspectionInstitution → EmissionInspectionInstitutionOutcome) :=
  ⟨{ source := art225p1
     methods := [.literal]
     conclusion := "机动车、非道路移动机械排放检验机构应依法通过计量认证，使用经依法检定合格的检验设备，按国务院生态环境主管部门制定的规范进行排放检验，并与生态环境主管部门联网实现检验数据实时共享；检验数据应真实、准确、完整。各项义务分别判断，任一不满足构成相应违反状态。"
     scopeNote := "第2款主管部门监督检查职权未编码为私人义务。本模型仅判断第1款检验机构义务；“依法检定合格”“国务院生态环境主管部门制定的规范”及真实性、准确性、完整性的具体认定由外部证据核定。机构负责人个人责任未单独列为独立主体字段，仅在第1款机构义务语境下提示外部责任认定。"
     assumptions := ["是否属于机动车、非道路移动机械排放检验机构、是否通过计量认证、是否使用经依法检定合格设备、是否按规范检验、是否联网并实时共享、检验数据是否真实准确完整分别由外部证据核定。"]
     externalFacts := ["是否属于机动车、非道路移动机械排放检验机构、是否依法通过计量认证、是否使用经依法检定合格的检验设备、是否按照国务院生态环境主管部门制定的规范进行排放检验、是否与生态环境主管部门联网并实现检验数据实时共享、检验数据是否真实、准确、完整。"] },
   fun i => ⟨institutionCertificationBreach i, institutionEquipmentBreach i,
     institutionNormsBreach i, institutionNetworkBreach i,
     institutionDataBreach i⟩⟩

theorem inspection_institution_certification_breach_iff
    (i : EmissionInspectionInstitution) :
    (emissionInspectionInstitutionModel.expected i).certificationBreach = .established ↔
      i.emissionInspectionInstitution = .established ∧
      i.metrologicalCertified = .negated := by
  change institutionCertificationBreach i = .established ↔ _
  unfold institutionCertificationBreach
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff]

theorem inspection_institution_equipment_breach_iff
    (i : EmissionInspectionInstitution) :
    (emissionInspectionInstitutionModel.expected i).equipmentBreach = .established ↔
      i.emissionInspectionInstitution = .established ∧
      i.qualifiedInspectionEquipmentUsed = .negated := by
  change institutionEquipmentBreach i = .established ↔ _
  unfold institutionEquipmentBreach
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff]

theorem inspection_institution_norms_breach_iff
    (i : EmissionInspectionInstitution) :
    (emissionInspectionInstitutionModel.expected i).normsBreach = .established ↔
      i.emissionInspectionInstitution = .established ∧
      i.inspectedPerStateCouncilNorms = .negated := by
  change institutionNormsBreach i = .established ↔ _
  unfold institutionNormsBreach
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff]

theorem inspection_institution_network_breach_iff
    (i : EmissionInspectionInstitution) :
    (emissionInspectionInstitutionModel.expected i).networkBreach = .established ↔
      i.emissionInspectionInstitution = .established ∧
      i.networkedForRealTimeDataSharing = .negated := by
  change institutionNetworkBreach i = .established ↔ _
  unfold institutionNetworkBreach
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff]

theorem inspection_institution_data_breach_iff
    (i : EmissionInspectionInstitution) :
    (emissionInspectionInstitutionModel.expected i).dataBreach = .established ↔
      i.emissionInspectionInstitution = .established ∧
      (i.inspectionDataAuthentic = .negated ∨
        i.inspectionDataAccurate = .negated ∨
        i.inspectionDataComplete = .negated) := by
  change institutionDataBreach i = .established ↔ _
  unfold institutionDataBreach
  rw [FactStatus.and_eq_established_iff, fs_not_and3_established_iff]

/-- 检验数据准确性未核定时，数据责任违反状态保持未定。 -/
theorem inspection_institution_unknown_data (i : EmissionInspectionInstitution)
    (hi : i.emissionInspectionInstitution = .established)
    (ha : i.inspectionDataAuthentic = .established)
    (hc : i.inspectionDataAccurate = .undetermined)
    (hm : i.inspectionDataComplete = .established) :
    (emissionInspectionInstitutionModel.expected i).dataBreach = .undetermined := by
  change institutionDataBreach i = .undetermined
  unfold institutionDataBreach
  rw [hi, ha, hc, hm]
  decide

/-! ## 第 226 条：生产进口企业信息公开、维修单位义务与排放控制系统禁止 -/

@[legal_source] def art226p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 226, "1"⟩
  quotation := "机动车、非道路移动机械的生产、进口企业应当向社会公开其生产、进口机动车车型、非道路移动机械机型的排放检验信息、污染控制技术信息和有关维修技术信息。"

@[legal_source] def art226p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 226, "2"⟩
  quotation := "机动车、非道路移动机械的维修单位应当按照防治大气污染的要求和国家有关技术规范对在用机动车、非道路移动机械进行维修，使其符合排放标准。交通运输、生态环境等有关部门应当在各自职责范围内依法加强监督管理。"

@[legal_source] def art226p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 226, "3"⟩
  quotation := "机动车船、非道路移动机械所有人不得以临时更换、篡改、屏蔽、伪造排放控制系统等弄虚作假的方式通过机动车船、非道路移动机械排放检验。机动车船、非道路移动机械维修单位不得提供该类维修服务。禁止破坏、拆除、篡改、屏蔽、伪造机动车船、非道路移动机械排放控制系统。"

@[legal_model] structure VehicleProducerImporterDisclosure where
  producerOrImporterOfListedProducts : FactStatus
  emissionInspectionInfoDisclosed : FactStatus
  pollutionControlTechInfoDisclosed : FactStatus
  maintenanceTechInfoDisclosed : FactStatus

@[legal_model] def vehicleProducerDisclosureDuty
    (c : VehicleProducerImporterDisclosure) : FactStatus :=
  c.producerOrImporterOfListedProducts

@[legal_model] def vehicleProducerDisclosureCompliant
    (c : VehicleProducerImporterDisclosure) : FactStatus :=
  (c.emissionInspectionInfoDisclosed.and c.pollutionControlTechInfoDisclosed).and
    c.maintenanceTechInfoDisclosed

@[legal_model] def vehicleProducerDisclosureBreach
    (c : VehicleProducerImporterDisclosure) : FactStatus :=
  (vehicleProducerDisclosureDuty c).and
    (vehicleProducerDisclosureCompliant c).not

@[legal_model] structure VehicleProducerDisclosureOutcome where
  duty : FactStatus
  breach : FactStatus

@[legal_model] def vehicleProducerDisclosure :
    LegalModel (VehicleProducerImporterDisclosure → VehicleProducerDisclosureOutcome) :=
  ⟨{ source := art226p1
     methods := [.literal]
     conclusion := "机动车、非道路移动机械的生产、进口企业应向社会公开其生产、进口车型、机型的排放检验信息、污染控制技术信息和有关维修技术信息；三类信息任一未公开构成本款义务的违反状态。"
     scopeNote := "仅判断本款生产、进口企业的三类信息公开义务，不判断公开渠道、格式或商业秘密边界；三类信息是否公开由外部证据核定。"
     assumptions := ["是否属于机动车、非道路移动机械的生产或进口企业、三类信息是否各自向社会公开分别由外部证据核定。"]
     externalFacts := ["是否属于机动车、非道路移动机械的生产、进口企业、排放检验信息是否公开、污染控制技术信息是否公开、有关维修技术信息是否公开。"] },
   fun c => ⟨vehicleProducerDisclosureDuty c, vehicleProducerDisclosureBreach c⟩⟩

theorem vehicle_info_disclosure_breach_iff (c : VehicleProducerImporterDisclosure) :
    (vehicleProducerDisclosure.expected c).breach = .established ↔
      c.producerOrImporterOfListedProducts = .established ∧
      (c.emissionInspectionInfoDisclosed = .negated ∨
        c.pollutionControlTechInfoDisclosed = .negated ∨
        c.maintenanceTechInfoDisclosed = .negated) := by
  change vehicleProducerDisclosureBreach c = .established ↔ _
  unfold vehicleProducerDisclosureBreach vehicleProducerDisclosureDuty
    vehicleProducerDisclosureCompliant
  rw [FactStatus.and_eq_established_iff, fs_not_and3_established_iff]

/-- 污染控制技术信息公开情况未核定时，不得推定违反成立。 -/
theorem vehicle_info_disclosure_unknown (c : VehicleProducerImporterDisclosure)
    (hd : c.producerOrImporterOfListedProducts = .established)
    (he : c.emissionInspectionInfoDisclosed = .established)
    (hp : c.pollutionControlTechInfoDisclosed = .undetermined)
    (hm : c.maintenanceTechInfoDisclosed = .established) :
    (vehicleProducerDisclosure.expected c).breach = .undetermined := by
  change vehicleProducerDisclosureBreach c = .undetermined
  unfold vehicleProducerDisclosureBreach vehicleProducerDisclosureDuty
    vehicleProducerDisclosureCompliant
  rw [hd, he, hp, hm]
  decide

/-- 三类信息均已公开时，本款违反不成立。 -/
theorem vehicle_info_disclosure_compliant (c : VehicleProducerImporterDisclosure)
    (he : c.emissionInspectionInfoDisclosed = .established)
    (hp : c.pollutionControlTechInfoDisclosed = .established)
    (hm : c.maintenanceTechInfoDisclosed = .established) :
    (vehicleProducerDisclosure.expected c).breach = .negated := by
  change vehicleProducerDisclosureBreach c = .negated
  unfold vehicleProducerDisclosureBreach vehicleProducerDisclosureDuty
    vehicleProducerDisclosureCompliant
  have hcomp : (c.emissionInspectionInfoDisclosed.and
      c.pollutionControlTechInfoDisclosed).and c.maintenanceTechInfoDisclosed =
      .established := by
    rw [he, hp, hm]
    rfl
  rw [hcomp]
  exact fs_and_negated_right _

@[legal_model] structure VehicleMaintenanceUnitCase where
  maintenanceUnit : FactStatus
  repairedPerRequirementsAndTechnicalNorms : FactStatus
  broughtIntoEmissionCompliance : FactStatus

@[legal_model] def vehicleMaintenanceDuty (c : VehicleMaintenanceUnitCase) : FactStatus :=
  c.maintenanceUnit

@[legal_model] def vehicleMaintenanceCompliant (c : VehicleMaintenanceUnitCase) : FactStatus :=
  c.repairedPerRequirementsAndTechnicalNorms.and c.broughtIntoEmissionCompliance

@[legal_model] def vehicleMaintenanceBreach (c : VehicleMaintenanceUnitCase) : FactStatus :=
  (vehicleMaintenanceDuty c).and (vehicleMaintenanceCompliant c).not

@[legal_model] structure VehicleMaintenanceOutcome where
  duty : FactStatus
  breach : FactStatus

@[legal_model] def vehicleMaintenance :
    LegalModel (VehicleMaintenanceUnitCase → VehicleMaintenanceOutcome) :=
  ⟨{ source := art226p2
     methods := [.literal]
     conclusion := "机动车、非道路移动机械的维修单位应按防治大气污染的要求和国家有关技术规范对在用机动车、非道路移动机械进行维修，使其符合排放标准；未按规范维修或维修后仍不符合排放标准构成本款义务的违反状态。"
     scopeNote := "本模型仅判断第2款前句维修单位义务，后句有关部门监督检查职责未编码为私人义务。是否按防治大气污染要求和国家技术规范维修、是否使车辆机械符合排放标准由外部证据核定。"
     assumptions := ["是否属于机动车、非道路移动机械维修单位、是否按防治大气污染要求和国家技术规范维修、是否使在用机动车或非道路移动机械符合排放标准分别由外部证据核定。"]
     externalFacts := ["是否属于机动车、非道路移动机械维修单位、是否按照防治大气污染的要求和国家有关技术规范维修、维修后是否使在用机动车或非道路移动机械符合排放标准。"] },
   fun c => ⟨vehicleMaintenanceDuty c, vehicleMaintenanceBreach c⟩⟩

theorem vehicle_maintenance_breach_iff (c : VehicleMaintenanceUnitCase) :
    (vehicleMaintenance.expected c).breach = .established ↔
      c.maintenanceUnit = .established ∧
      (c.repairedPerRequirementsAndTechnicalNorms = .negated ∨
        c.broughtIntoEmissionCompliance = .negated) := by
  change vehicleMaintenanceBreach c = .established ↔ _
  unfold vehicleMaintenanceBreach vehicleMaintenanceDuty vehicleMaintenanceCompliant
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff,
      fs_and_negated_iff]

/-- 维修后是否符合排放标准未核定时，不得推定违反成立。 -/
theorem vehicle_maintenance_unknown_result (c : VehicleMaintenanceUnitCase)
    (hu : c.maintenanceUnit = .established)
    (hr : c.repairedPerRequirementsAndTechnicalNorms = .established)
    (hc : c.broughtIntoEmissionCompliance = .undetermined) :
    (vehicleMaintenance.expected c).breach = .undetermined := by
  change vehicleMaintenanceBreach c = .undetermined
  unfold vehicleMaintenanceBreach vehicleMaintenanceDuty vehicleMaintenanceCompliant
  rw [hu, hr, hc]
  decide

@[legal_model] structure EmissionControlFraudCase where
  ownerOfListedVehicleVesselMachinery : FactStatus
  usedFraudulentMeans : FactStatus
  passedEmissionInspection : FactStatus
  maintenanceUnit : FactStatus
  providedSuchFraudulentRepairService : FactStatus
  destroyedEmissionControlSystem : FactStatus
  removedEmissionControlSystem : FactStatus
  tamperedEmissionControlSystem : FactStatus
  shieldedEmissionControlSystem : FactStatus
  forgedEmissionControlSystem : FactStatus

@[legal_model] def ownerFraudPassBan (c : EmissionControlFraudCase) : FactStatus :=
  (c.ownerOfListedVehicleVesselMachinery.and c.usedFraudulentMeans).and
    c.passedEmissionInspection

@[legal_model] def maintenanceFraudServiceBan (c : EmissionControlFraudCase) : FactStatus :=
  c.maintenanceUnit.and c.providedSuchFraudulentRepairService

@[legal_model] def emissionControlSystemInterference (c : EmissionControlFraudCase) : FactStatus :=
  c.destroyedEmissionControlSystem.or
    (c.removedEmissionControlSystem.or
      (c.tamperedEmissionControlSystem.or
        (c.shieldedEmissionControlSystem.or c.forgedEmissionControlSystem)))

@[legal_model] structure EmissionControlFraudOutcome where
  ownerFraudPassBan : FactStatus
  maintenanceFraudServiceBan : FactStatus
  systemInterferenceBan : FactStatus

@[legal_model] def emissionControlFraud :
    LegalModel (EmissionControlFraudCase → EmissionControlFraudOutcome) :=
  ⟨{ source := art226p3
     methods := [.literal]
     conclusion := "机动车船、非道路移动机械所有人不得以临时更换、篡改、屏蔽、伪造排放控制系统等弄虚作假方式通过排放检验；维修单位不得提供该类维修服务；禁止破坏、拆除、篡改、屏蔽、伪造排放控制系统。三项禁止分别判断。"
     scopeNote := "第一句按“通过排放检验”的结果要件建模，使用弄虚作假方式但未通过检验不落入该句，是否落入第三句一般禁止由外部事实认定；第三句不要求已经通过检验。维修单位范围、所有人身份及弄虚作假方式由外部证据核定。"
     assumptions := ["所有人身份、是否使用弄虚作假方式、是否通过排放检验、是否维修单位、是否提供该类服务、是否实施破坏拆除篡改屏蔽伪造排放控制系统行为分别由外部证据核定。"]
     externalFacts := ["是否属于机动车船、非道路移动机械所有人、是否以临时更换篡改屏蔽伪造排放控制系统等弄虚作假方式、是否通过排放检验、是否属于维修单位、是否提供该类维修服务、是否破坏拆除篡改屏蔽伪造排放控制系统。"] },
   fun c => ⟨ownerFraudPassBan c, maintenanceFraudServiceBan c,
     emissionControlSystemInterference c⟩⟩

theorem owner_fraud_pass_ban_iff (c : EmissionControlFraudCase) :
    (emissionControlFraud.expected c).ownerFraudPassBan = .established ↔
      c.ownerOfListedVehicleVesselMachinery = .established ∧
      c.usedFraudulentMeans = .established ∧
      c.passedEmissionInspection = .established := by
  change ownerFraudPassBan c = .established ↔ _
  unfold ownerFraudPassBan
  rw [fs_and3_established_iff]

theorem maintenance_fraud_service_ban_iff (c : EmissionControlFraudCase) :
    (emissionControlFraud.expected c).maintenanceFraudServiceBan = .established ↔
      c.maintenanceUnit = .established ∧
      c.providedSuchFraudulentRepairService = .established := by
  change maintenanceFraudServiceBan c = .established ↔ _
  unfold maintenanceFraudServiceBan
  rw [FactStatus.and_eq_established_iff]

theorem emission_control_interference_ban_iff (c : EmissionControlFraudCase) :
    (emissionControlFraud.expected c).systemInterferenceBan = .established ↔
      c.destroyedEmissionControlSystem = .established ∨
      c.removedEmissionControlSystem = .established ∨
      c.tamperedEmissionControlSystem = .established ∨
      c.shieldedEmissionControlSystem = .established ∨
      c.forgedEmissionControlSystem = .established := by
  change emissionControlSystemInterference c = .established ↔ _
  unfold emissionControlSystemInterference
  rw [fs_or_established_iff, fs_or_established_iff, fs_or_established_iff,
      fs_or_established_iff]

/-- 五项排放控制系统干扰行为均未核定或部分未核定时，禁止不得推定成立。 -/
theorem emission_control_interference_unknown (c : EmissionControlFraudCase)
    (hd : c.destroyedEmissionControlSystem = .negated)
    (hr : c.removedEmissionControlSystem = .negated)
    (ht : c.tamperedEmissionControlSystem = .undetermined)
    (hs : c.shieldedEmissionControlSystem = .negated)
    (hf : c.forgedEmissionControlSystem = .negated) :
    (emissionControlFraud.expected c).systemInterferenceBan = .undetermined := by
  change emissionControlSystemInterference c = .undetermined
  unfold emissionControlSystemInterference
  rw [hd, hr, ht, hs, hf]
  decide

/-- 所有人使用弄虚作假方式但未通过排放检验时，第一句禁止不成立。 -/
theorem owner_fraud_requires_passing (c : EmissionControlFraudCase)
    (ho : c.ownerOfListedVehicleVesselMachinery = .established)
    (hf : c.usedFraudulentMeans = .established)
    (hp : c.passedEmissionInspection = .negated) :
    (emissionControlFraud.expected c).ownerFraudPassBan = .negated := by
  change ownerFraudPassBan c = .negated
  unfold ownerFraudPassBan
  rw [ho, hf, hp]
  rfl

/-- 维修单位是否提供该类维修服务未核定时，不得推定禁止成立。 -/
theorem maintenance_fraud_service_unknown (c : EmissionControlFraudCase)
    (hm : c.maintenanceUnit = .established)
    (hp : c.providedSuchFraudulentRepairService = .undetermined) :
    (emissionControlFraud.expected c).maintenanceFraudServiceBan = .undetermined := by
  change maintenanceFraudServiceBan c = .undetermined
  unfold maintenanceFraudServiceBan
  rw [hm, hp]
  decide
