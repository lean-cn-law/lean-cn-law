import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国草原法》第49、66、67、68条：脆弱区破坏植被与恢复责任

2021年4月29日修正施行（现行文本，施行日定位）。
官方来源：国家法律法规数据库 https://flk.npc.gov.cn/（核对日期 2026-12-15）。

依次核验：
- 第49条：禁止在荒漠、半荒漠和严重退化、沙化、盐碱化、石漠化、水土流失的
  草原以及生态脆弱区的草原上采挖植物或者从事破坏草原植被的其他活动；
- 第67条：对上述脆弱区草原上的采挖植物或者破坏植被其他活动，规定责令停止
  违法行为、没收非法财物和违法所得、可以并处罚款以及赔偿损失，但未列明
  限期恢复植被；
- 第66条、第68条：相邻条款分别针对非法开垦草原、违法采土采砂采石活动，
  明确列有“限期恢复植被”后果，用于对照第67条的后果清单。

建模边界：
- 脆弱区类别按第49条、第67条明列范围逐项保留为外部事实；不自行设定退化、
  沙化、盐碱化或生态脆弱程度阈值。
- 第67条缺少恢复植被后果仅按本条明列后果建模，并不排除其他法律或一般
  行政命令权的可能补充；模型并列候选解释，全部 `unverified`，不进入现行
  规则集，不擅自认定立法瑕疵、解释空白或有意留白。
- 罚款以人民币分为精确单位；有违法所得须为正数，some 0 作为非法输入保留未定；
  违法所得存在及数额、是否造成损失均由外部核定。
-/

namespace CnLaw.Semantics.GrasslandRestoration
open CnLaw CnLaw.Organization

@[legal_source] def art49 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_003", "2021-04-29", 49, "1"⟩
  quotation := "禁止在荒漠、半荒漠和严重退化、沙化、盐碱化、石漠化、水土流失的草原以及生态脆弱区的草原上采挖植物和从事破坏草原植被的其他活动。"

@[legal_source] def art66 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_003", "2021-04-29", 66, "1"⟩
  quotation := "非法开垦草原，构成犯罪的，依法追究刑事责任；尚不够刑事处罚的，由县级以上人民政府草原行政主管部门依据职权责令停止违法行为，限期恢复植被，没收非法财物和违法所得，并处违法所得一倍以上五倍以下的罚款；没有违法所得的，并处五万元以下的罚款；给草原所有者或者使用者造成损失的，依法承担赔偿责任。"

@[legal_source] def art67 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_003", "2021-04-29", 67, "1"⟩
  quotation := "在荒漠、半荒漠和严重退化、沙化、盐碱化、石漠化、水土流失的草原，以及生态脆弱区的草原上采挖植物或者从事破坏草原植被的其他活动的，由县级以上地方人民政府草原行政主管部门依据职权责令停止违法行为，没收非法财物和违法所得，可以并处违法所得一倍以上五倍以下的罚款；没有违法所得的，可以并处五万元以下的罚款；给草原所有者或者使用者造成损失的，依法承担赔偿责任。"

@[legal_source] def art68 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_003", "2021-04-29", 68, "1"⟩
  quotation := "未经批准或者未按照规定的时间、区域和采挖方式在草原上进行采土、采砂、采石等活动的，由县级人民政府草原行政主管部门责令停止违法行为，限期恢复植被，没收非法财物和违法所得，可以并处违法所得一倍以上二倍以下的罚款；没有违法所得的，可以并处二万元以下的罚款；给草原所有者或者使用者造成损失的，依法承担赔偿责任。"

/-- 第49、67条共同列举的脆弱区草原类型，逐项作为外部核定事实。 -/
@[legal_model] structure FragileArea where
  desert : FactStatus
  semiDesert : FactStatus
  severeDegradation : FactStatus
  desertification : FactStatus
  salinization : FactStatus
  rockyDesertification : FactStatus
  soilErosion : FactStatus
  ecologicalFragile : FactStatus

@[legal_model] def listedFragile (a : FragileArea) : FactStatus :=
  (a.desert.or a.semiDesert).or
    ((a.severeDegradation.or a.desertification).or
      ((a.salinization.or a.rockyDesertification).or
        (a.soilErosion.or a.ecologicalFragile)))

/-- 防误报；不作为缺陷入库；待法学复核。
任一法定脆弱区类型成立，即落入第49、67条所列草原范围。 -/
theorem listedFragile_iff (a : FragileArea) :
    listedFragile a = .established ↔
      a.desert = .established ∨ a.semiDesert = .established ∨
      a.severeDegradation = .established ∨ a.desertification = .established ∨
      a.salinization = .established ∨ a.rockyDesertification = .established ∨
      a.soilErosion = .established ∨ a.ecologicalFragile = .established := by
  have hOr : ∀ x y : FactStatus,
      x.or y = .established ↔ x = .established ∨ y = .established := by
    intro x y
    cases x <;> cases y <;> decide
  simp only [listedFragile, hOr]
  grind

/-- 第49条禁止活动的事实。采挖植物与破坏草原植被其他活动为择一关系。 -/
@[legal_model] structure ProhibitedActivity where
  area : FragileArea
  plantDigging : FactStatus
  otherDestruction : FactStatus

@[legal_model] def forbiddenActivity (p : ProhibitedActivity) : FactStatus :=
  (listedFragile p.area).and (p.plantDigging.or p.otherDestruction)

@[legal_model] def art49Model : LegalModel (ProhibitedActivity → FactStatus) :=
  LegalModel.mk
    { source := art49
      methods := [.literal, .systematic]
      supporting := [⟨art67, .relatedProvision, "第67条将同一脆弱区范围与采挖植物、破坏植被其他活动作为处罚前提，可与第49条对照阅读。"⟩]
      conclusion := "脆弱区草原上采挖植物或者从事破坏草原植被的其他活动任一项即落入第49条禁止范围。"
      scopeNote := "仅核对禁则适用范围，不判断行为是否已实施、行为人或行政责任。"
      externalFacts := ["草原是否属于第49条所列任一类脆弱区，以及是否存在采挖植物或破坏植被的其他活动。"] }
    forbiddenActivity

/-- 防误报；不作为缺陷入库；待法学复核。
第49条禁止活动须同时满足脆弱区范围与任一破坏行为。 -/
theorem forbiddenActivity_iff (p : ProhibitedActivity) :
    forbiddenActivity p = .established ↔
      (p.area.desert = .established ∨ p.area.semiDesert = .established ∨
        p.area.severeDegradation = .established ∨ p.area.desertification = .established ∨
        p.area.salinization = .established ∨ p.area.rockyDesertification = .established ∨
        p.area.soilErosion = .established ∨ p.area.ecologicalFragile = .established) ∧
      (p.plantDigging = .established ∨ p.otherDestruction = .established) := by
  have hOr : ∀ x y : FactStatus,
      x.or y = .established ↔ x = .established ∨ y = .established := by
    intro x y
    cases x <;> cases y <;> decide
  rw [forbiddenActivity, FactStatus.and_eq_established_iff, listedFragile_iff, hOr]

/-- 第67条的事实集合。违法所得 none 表示依法认定没有违法所得，
some g 表示存在违法所得且金额为 g 分（g 须为正数，some 0 视为非法输入）；
损失事实单独核定。 -/
@[legal_model] structure Art67Facts where
  area : FragileArea
  plantDigging : FactStatus
  otherDestruction : FactStatus
  illegalGains : Option Nat
  lossToOwnerOrUser : FactStatus

@[legal_model] def art67Violation (f : Art67Facts) : FactStatus :=
  forbiddenActivity ⟨f.area, f.plantDigging, f.otherDestruction⟩

/-- 罚款立法模式：无罚款、可以并处的裁量罚款、应当并处的强制罚款。 -/
@[legal_model] inductive FineMode where
  | none
  | discretionary
  | mandatory
  deriving DecidableEq, Repr

/-- 一般责任后果字段。orderRestoreVegetation 由具体条文是否列明恢复植被决定；
fineDuty 表示罚款后果可适用，fineIsMandatory 区分强制“并处”与裁量“可以并处”。 -/
@[legal_model] structure Remedy where
  orderStop : FactStatus
  orderRestoreVegetation : FactStatus
  confiscate : FactStatus
  /-- 罚款后果是否可适用；未配置罚款时为否定。 -/
  fineDuty : FactStatus
  /-- 罚款是否属“并处”的强制义务；false 表示“可以并处”的裁量罚款。 -/
  fineIsMandatory : Bool
  compensation : FactStatus

@[legal_model] def applyRemedy (restoreVegetation : Bool) (fineMode : FineMode)
    (violation loss : FactStatus) : Remedy :=
  { orderStop := violation
    orderRestoreVegetation := violation.and (FactStatus.ofBool restoreVegetation)
    confiscate := violation
    fineDuty := match fineMode with
      | .none => .negated
      | _ => violation
    fineIsMandatory := match fineMode with
      | .mandatory => true
      | _ => false
    compensation := violation.and loss }

@[legal_model] def art67Remedy (violation loss : FactStatus) : Remedy :=
  applyRemedy false .discretionary violation loss

/-- 目的性扩张候选的独立语义函数：在责令停止之外包含限期恢复植被。 -/
@[legal_model] def art67PurposiveRemedy (violation loss : FactStatus) : Remedy :=
  applyRemedy true .discretionary violation loss

@[legal_model] def art67Model : LegalModel (Art67Facts → FactStatus × Remedy) :=
  LegalModel.mk
    { source := art67
      methods := [.literal, .systematic]
      supporting := [⟨art49, .relatedProvision, "第49条禁止同一脆弱区采挖植物与破坏植被其他活动。"⟩]
      conclusion := "第67条对脆弱区破坏植被行为规定责令停止、没收非法财物和违法所得、可以并处罚款以及赔偿损失；本条后果清单未列明限期恢复植被。"
      scopeNote := "仅按第67条明列后果建模，不表示其他法律或一般行政命令权不能补充恢复义务，也不判断情节严重或其他责任。"
      externalFacts := ["草原是否属于脆弱区、是否存在采挖植物或破坏植被的其他活动、违法所得及损失事实。"] }
    (fun f => (art67Violation f, art67Remedy (art67Violation f) f.lossToOwnerOrUser))

/-- 防误报；不作为缺陷入库；待法学复核。
第67条违法行为成立时，停止、没收与可处罚款均被本条后果清单覆盖，但恢复植被
不在第67条列明后果中。 -/
theorem art67_response_spec (f : Art67Facts)
    (h : art67Violation f = .established) :
    let r := art67Remedy (art67Violation f) f.lossToOwnerOrUser
    r.orderStop = .established ∧
    r.orderRestoreVegetation = .negated ∧
    r.confiscate = .established ∧
    r.fineDuty = .established ∧
    r.fineIsMandatory = false ∧
    (r.compensation = .established ↔ f.lossToOwnerOrUser = .established) := by
  have hStop : (art67Remedy (art67Violation f) f.lossToOwnerOrUser).orderStop =
      .established := by
    simp [art67Remedy, applyRemedy, h]
  have hRestore : (art67Remedy (art67Violation f) f.lossToOwnerOrUser).orderRestoreVegetation =
      .negated := by
    simp [art67Remedy, applyRemedy, FactStatus.and, FactStatus.ofBool, h]
  have hConf : (art67Remedy (art67Violation f) f.lossToOwnerOrUser).confiscate =
      .established := by
    simp [art67Remedy, applyRemedy, h]
  have hFine : (art67Remedy (art67Violation f) f.lossToOwnerOrUser).fineDuty =
      .established := by
    simp [art67Remedy, applyRemedy, h]
  have hMand : (art67Remedy (art67Violation f) f.lossToOwnerOrUser).fineIsMandatory =
      false := by
    simp [art67Remedy, applyRemedy]
  have hComp :
      (art67Remedy (art67Violation f) f.lossToOwnerOrUser).compensation = .established ↔
        f.lossToOwnerOrUser = .established := by
    simp [art67Remedy, applyRemedy, FactStatus.and_eq_established_iff, FactStatus.ofBool, h]
  exact ⟨hStop, hRestore, hConf, hFine, hMand, hComp⟩

/-- 防误报；不作为缺陷入库；待法学复核。
第67条在无现金款物、仅有植被破坏时仍触发停止与没收后果，但无恢复植被列明项。 -/
theorem destruction_without_restoration :
    (art67Remedy .established .negated).orderStop = .established ∧
    (art67Remedy .established .negated).orderRestoreVegetation = .negated ∧
    (art67Remedy .established .negated).compensation = .negated := by
  simp [art67Remedy, applyRemedy, FactStatus.and, FactStatus.ofBool]

/-- 第67条罚款区间：有违法所得按一倍以上五倍以下；没有违法所得按五万元以下。
金额以人民币分计，是否并处罚款本身保留裁量。 -/
@[legal_model] def art67FineRange (gains : Option Nat) (amount : Nat) : FactStatus :=
  match gains with
  | some g =>
    if 0 < g then FactStatus.ofBool (decide (g ≤ amount ∧ amount ≤ 5 * g))
    else .undetermined
  | none => FactStatus.ofBool (decide (amount ≤ 5000000))

@[legal_model] def art67FineModel : LegalModel (Option Nat → Nat → FactStatus) :=
  LegalModel.mk
    { source := art67
      methods := [.literal]
      conclusion := "有违法所得的，拟罚款须在一倍至五倍之间；没有违法所得的，拟罚款不超过五万元（5000000分）。"
      scopeNote := "仅检验拟并处罚款金额是否落在法定区间，不判断是否实际并处罚款或违法所得认定。"
      assumptions := ["金额以人民币分计；有违法所得须为正数，some 0 与 none（没有违法所得）语义不同，作为非法输入保留未定。"]
      externalFacts := ["是否存在违法所得、违法所得金额及拟处罚款金额。"] }
    art67FineRange

/-- 防误报；不作为缺陷入库；待法学复核。
第67条罚款区间的两种情形分别等价刻画。 -/
theorem art67Fine_iff (gains : Option Nat) (amount : Nat) :
    art67FineRange gains amount = .established ↔
      match gains with
      | some g => 0 < g ∧ g ≤ amount ∧ amount ≤ 5 * g
      | none => amount ≤ 5000000 := by
  cases gains with
  | none =>
    by_cases h : amount ≤ 5000000 <;> simp [art67FineRange, FactStatus.ofBool, h]
  | some g =>
    by_cases hg : 0 < g <;> by_cases h : g ≤ amount ∧ amount ≤ 5 * g <;>
      simp [art67FineRange, FactStatus.ofBool, hg, h]

/-- 防误报；不作为缺陷入库；待法学复核。
一倍、五倍端点包含在内，超过五倍一分即否定；无违法所得时五万元端点包含在内。 -/
theorem art67Fine_boundaries (g : Nat) (hg : 0 < g) :
    art67FineRange (some g) g = .established ∧
    art67FineRange (some g) (5 * g) = .established ∧
    art67FineRange (some g) (5 * g + 1) = .negated ∧
    art67FineRange (some g) (g - 1) = .negated ∧
    art67FineRange none 5000000 = .established ∧
    art67FineRange none 5000001 = .negated ∧
    art67FineRange (some 0) 0 = .undetermined := by
  have h5 : g ≤ 5 * g := by omega
  have hnot5 : ¬ (g ≤ 5 * g + 1 ∧ 5 * g + 1 ≤ 5 * g) := by omega
  have hnotlow : ¬ (g ≤ g - 1) := by omega
  simp [art67FineRange, FactStatus.ofBool, hg, h5, hnot5, hnotlow]

/-- 第66条、第68条对照条款的恢复植被后果。 -/
@[legal_model] def art66Remedy (violation loss : FactStatus) : Remedy :=
  applyRemedy true .mandatory violation loss

@[legal_model] def art68Remedy (violation loss : FactStatus) : Remedy :=
  applyRemedy true .discretionary violation loss

@[legal_model] def art66Model : LegalModel (FactStatus → FactStatus → Remedy) :=
  LegalModel.mk
    { source := art66
      methods := [.literal, .systematic]
      supporting := [⟨art67, .relatedProvision, "第67条对脆弱区破坏植被另设后果清单，可与本条对照。"⟩]
      conclusion := "非法开垦草原尚不够刑事处罚时，行政机关责令停止违法行为并限期恢复植被，没收非法财物和违法所得，并处罚款（“并处”为强制罚款，非裁量）。"
      scopeNote := "仅建模恢复等行政责任字段，不建模刑事责任、罚款具体倍率或行政机关级别；强制罚款与第67、68条的裁量罚款分别标记。"
      externalFacts := ["非法开垦行为成立、是否构成犯罪、损失及违法所得事实。"] }
    art66Remedy

@[legal_model] def art68Model : LegalModel (FactStatus → FactStatus → Remedy) :=
  LegalModel.mk
    { source := art68
      methods := [.literal, .systematic]
      supporting := [⟨art67, .relatedProvision, "第67条对脆弱区破坏植被另设后果清单，可与本条对照。"⟩]
      conclusion := "未经批准或者未按规定时间、区域、采挖方式采土采砂采石等，行政机关责令停止违法行为并限期恢复植被，没收非法财物和违法所得，可以并处罚款。"
      scopeNote := "仅建模恢复等行政责任字段，不建模罚款具体倍率、机关级别或其他责任。"
      externalFacts := ["采土、采砂、采石等活动的批准与作业情况、损失及违法所得事实。"] }
    art68Remedy

/-- 防误报；不作为缺陷入库；待法学复核。
第66条与第68条均在违法成立时触发限期恢复植被；第67条自身不列明该后果。 -/
theorem neighboring_restoration_contrast :
    (art66Remedy .established .negated).orderRestoreVegetation = .established ∧
    (art66Remedy .established .negated).fineDuty = .established ∧
    (art66Remedy .established .negated).fineIsMandatory = true ∧
    (art68Remedy .established .negated).orderRestoreVegetation = .established ∧
    (art68Remedy .established .negated).fineIsMandatory = false ∧
    (art67Remedy .established .negated).orderRestoreVegetation = .negated ∧
    (art67Remedy .established .negated).fineIsMandatory = false := by
  simp [art66Remedy, art68Remedy, art67Remedy, applyRemedy,
    FactStatus.and, FactStatus.ofBool]

/-- 候选解释比较用事实，不进入现行规则集。 -/
@[legal_auxiliary "合成比较用例：脆弱区采挖植物但未证明损失"]
def fragileDestructionCase : Art67Facts :=
  ⟨⟨.established, .negated, .negated, .negated, .negated, .negated,
      .negated, .negated⟩, .established, .negated, none, .negated⟩

@[legal_model] def expressOnlyCandidate : Interpretation.Candidate Art67Facts where
  id := "grassland67-express-effects-only"
  provisionId := "cn_07_003:2021-04-29:67.1"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "《中华人民共和国草原法》第67条"
             scopeNote := "按第67条明列后果清单理解，语义函数不产生恢复植被；对共同命题“第67条是否包含恢复植被义务”给出否定。待法学复核。" }
  status := .unverified
  applies := fun _ => True
  holds := fun f =>
    (art67Remedy (art67Violation f) f.lossToOwnerOrUser).orderRestoreVegetation = .established

@[legal_model] def impliedRestorationCandidate : Interpretation.Candidate Art67Facts where
  id := "grassland67-implied-restoration"
  provisionId := "cn_07_003:2021-04-29:67.1"
  methods := [.systematic, .purposive]
  basis := { kind := .counterfactualOrDraft
             sourceTitle := "第67条责令停止违法行为扩张包含恢复植被的假设"
             scopeNote := "以独立语义函数假设恢复植被可由第67条责令停止或保护义务目的性解释推出，对共同命题“第67条是否包含恢复植被义务”给出肯定；条文未明列，仅作候选。" }
  status := .unverified
  applies := fun _ => True
  holds := fun f =>
    (art67PurposiveRemedy (art67Violation f) f.lossToOwnerOrUser).orderRestoreVegetation = .established

@[legal_model] def art67Interpretations (_ : Art67Facts) :
    List (Interpretation.Candidate Art67Facts) :=
  [expressOnlyCandidate, impliedRestorationCandidate]

@[legal_model] def art67InterpretationModel :
    LegalModel (Art67Facts → List (Interpretation.Candidate Art67Facts)) :=
  LegalModel.mk
    { source := art67
      methods := [.literal, .systematic]
      supporting := [⟨art66, .relatedProvision, "第66条明确列有“限期恢复植被”。"⟩,
        ⟨art68, .relatedProvision, "第68条明确列有“限期恢复植被”。"⟩]
      conclusion := "两项候选对同一命题“第67条是否包含恢复植被义务”给出相反结论：明列清单候选否定，目的性扩张候选以独立语义函数肯定；均待法学复核。"
      scopeNote := "两项候选均为未核验解释，均不进入现行规则集；不排除其他法律或一般行政命令权补充，不认定规范空白或缺陷。"
      externalFacts := ["是否另有其他法律或一般行政命令权可责令恢复植被。"] }
    art67Interpretations

/-- 防误报；不作为缺陷入库；待法学复核。
两项候选在脆弱区植被破坏情形上对第67条是否包含恢复后果得出相反结论；
全部候选未核验，不进入现行规则集。 -/
theorem art67Candidates_disagree_and_pending :
    art67InterpretationModel.expected fragileDestructionCase =
      [expressOnlyCandidate, impliedRestorationCandidate] ∧
    Interpretation.DisagreeOn (fun f => art67Violation f = .established)
      expressOnlyCandidate.holds impliedRestorationCandidate.holds ∧
    expressOnlyCandidate.isCurrent = false ∧
    impliedRestorationCandidate.isCurrent = false := by
  refine ⟨rfl, ?_, rfl, rfl⟩
  refine ⟨fragileDestructionCase, by decide, Or.inr ⟨?_, ?_⟩⟩
  · change (art67PurposiveRemedy (art67Violation fragileDestructionCase)
      fragileDestructionCase.lossToOwnerOrUser).orderRestoreVegetation = .established
    decide
  · intro h
    change (art67Remedy (art67Violation fragileDestructionCase)
      fragileDestructionCase.lossToOwnerOrUser).orderRestoreVegetation = .established at h
    exact absurd h (by decide)

end CnLaw.Semantics.GrasslandRestoration
