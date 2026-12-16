import CnLaw.Kernel.LegalModel.Attributes

/-!
# 《民法典》第 620–623 条　买卖合同检验和异议通知

《民法典》（2020-05-28 通过）与买卖合同司法解释（2020-12-23 修正）本版均自
2021-01-01 施行。引文见合同编和司法解释的库内语料。第 620 条的检验义务是背景，
此处只判断通知期限及签收推定，不计算实际检验是否及时或最终违约责任。

- 第 621 条第 2 款要求分别检查自收货起的外部上限和发现或应当发现后的合理期限。
  质保期替代二年上限，不能据此推定合理期限已满足。后者由外部结合个案认定。
- 沿用整日序号及二年按 730 日的近似，不代替公历和节假日核算。
  约定是否过短、瑕疵类别、知道或应当知道及反证是否足够，均由外部认定。
- 期限分支中，未约定检验期、无质保期、无法定最低期限、已确定怠于通知
  分别由相应字段的 none 表示。收货日、发现或应当发现日、合理期限的 none 表示缺证。
-/

namespace CnLaw.Semantics.SaleInspectionPeriod

open CnLaw

/-- 标的物瑕疵类型：外观瑕疵及其余隐蔽瑕疵（对应第 622 条第 1 款）。 -/
@[legal_model, legal_non_action] inductive DefectType where
  | apparent
  | latent
  deriving Repr, DecidableEq

/-- 《民法典》第 622 条第 2 款：
“约定的检验期限或者质量保证期短于法律、行政法规规定期限的，应当以法律、行政法规规定的期限为准。” -/
@[legal_model] def effectivePeriodWithStatutoryFloor (agreedOrWarrantyDays statutoryFloorDays : Option Nat) :
    Option Nat :=
  match agreedOrWarrantyDays, statutoryFloorDays with
  | some a, some s => some (max a s)
  | some a, none => some a
  | none, some s => some s
  | none, none => none

/-- 《民法典》第 620–622 条买卖合同检验通知输入参数（所有可选日期与期限均采用 `Option Nat`）。 -/
@[legal_model] structure InspectionInput where
  deliveryDay : Option Nat
  /-- 经外部认定的发现或应当发现日。 -/
  discoveryDay : Option Nat
  /-- none 沿用既有输入约定，表示已查明怠于通知。 -/
  noticeDay : Option Nat
  agreedInspectionDays : Option Nat
  agreedTooShortForFullInspection : Bool
  qualityWarrantyDays : Option Nat
  statutoryMinDays : Option Nat
  reasonableNoticeDays : Option Nat
  sellerKnewOrOughtNonconforming : Bool
  defectType : DefectType
  deriving Repr, DecidableEq

/-- 检验通知期限评估结果。 -/
@[legal_model, legal_non_action] inductive InspectionNoticeResult where
  | unrestrictedSellerBadFaith
  | timelyNotice
  | deemedConforming
  | undetermined
  deriving Repr, DecidableEq

/-- 《民法典》第 621 条第 2 款的两种外限依据。 -/
@[legal_model, legal_non_action] inductive OuterLimitBasis where
  | twoYears
  | warranty
  deriving Repr, DecidableEq

/-- 同时给出适用依据与日数。法定最低期限仅抬高已存在的质保期。 -/
@[legal_model] def selectOuterLimit (warranty floor : Option Nat) : OuterLimitBasis × Nat :=
  match warranty with
  | none => (.twoYears, 730)
  | some q => (.warranty, max q (floor.getD 0))

@[legal_model] def outerLimitDays (warranty floor : Option Nat) : Nat :=
  (selectOuterLimit warranty floor).2

/-- 先判断出卖人明知或应知的例外及约定是否适用，再核对两个独立的期限。 -/
@[legal_model] def evaluateInspectionNotice (inp : InspectionInput) : InspectionNoticeResult :=
  if inp.sellerKnewOrOughtNonconforming then .unrestrictedSellerBadFaith
  else
    match inp.deliveryDay with
    | none => .undetermined
    | some deliv =>
      let agreedApplies : Bool :=
        match inp.agreedInspectionDays with
        | some _ => !(inp.agreedTooShortForFullInspection && decide (inp.defectType = .latent))
        | none => false
      if agreedApplies then
        match inp.agreedInspectionDays with
        | none => .undetermined
        | some a =>
          let eff := match inp.statutoryMinDays with
            | some s => max a s
            | none => a
          match inp.noticeDay with
          | none => .deemedConforming
          | some n =>
            if n < deliv then .undetermined
            else if n ≤ deliv + eff then .timelyNotice
            else .deemedConforming
      else
        let cap := outerLimitDays inp.qualityWarrantyDays inp.statutoryMinDays
        match inp.noticeDay with
        | none => .deemedConforming
        | some n =>
          if n < deliv then .undetermined
          else if deliv + cap < n then .deemedConforming
          else
            match inp.discoveryDay, inp.reasonableNoticeDays with
            | some disc, some r =>
              if n < disc then .undetermined
              else if n ≤ disc + r then .timelyNotice
              else .deemedConforming
            | _, _ => .undetermined

/-- 《民法典》第 623 条：
“当事人对检验期限未作约定，买受人签收的送货单、确认单等载明标的物数量、型号、规格的，推定买受人已经对数量和外观瑕疵进行检验，但是有相关证据足以推翻的除外。” -/
@[legal_model] def receiptPresumesApparentInspection (noAgreedPeriod : Bool)
    (receiptListsQtyModelSpec : Bool) (contraryEvidenceRebuts : Bool) : Bool :=
  noAgreedPeriod && receiptListsQtyModelSpec && !contraryEvidenceRebuts

/-! 法源及解释。隐蔽瑕疵是外观瑕疵的对照，未定表示证据状态。 -/
attribute [legal_auxiliary "第 622 条仅明列外观瑕疵，隐蔽瑕疵在模型中表示对照情形。"] DefectType.latent
attribute [legal_auxiliary "输入不足或时间顺序异常，未作实体判断。"] InspectionNoticeResult.undetermined

@[legal_model] def statutoryFloorModel : LegalModel (Option Nat → Option Nat → Option Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_03_001", "2020-05-28", .ordinary 622, "2"⟩,
         "约定的检验期限或者质量保证期短于法律、行政法规规定期限的，应当以法律、行政法规规定的期限为准。"⟩
     methods := [.literal]
     conclusion := "已存在的约定检验期限或质保期不得短于适用的法定期限。"
     scopeNote := "这里只比较天数，不判断是否约定了检验期限或是否存在质保期。"
     externalFacts := ["适用的法律、行政法规规定的最低期限。"] },
   effectivePeriodWithStatutoryFloor⟩

@[legal_model] def apparentDefectModel : LegalModel (List DefectType) :=
  ⟨{ source := statutoryFloorModel.reading.source.atPosition (.ordinary 622) "1"
         "当事人约定的检验期限过短，根据标的物的性质和交易习惯，买受人在检验期限内难以完成全面检验的，该期限仅视为买受人对标的物的外观瑕疵提出异议的期限。"
     methods := [.literal]
     conclusion := "过短的约定仅约束外观瑕疵异议。"
     scopeNote := "仅列该款明示的瑕疵类别。"
     externalFacts := ["标的物性质及交易习惯是否导致期限内难以完成全面检验。"] },
   [.apparent]⟩

@[legal_model] def apparentDefectMapping : LegalModel.EnumerationMapping apparentDefectModel where
  entries := [("外观瑕疵", [.apparent])]

@[legal_model] def outerLimitModel : LegalModel (Option Nat → Option Nat → Nat) :=
  ⟨{ source := statutoryFloorModel.reading.source.atPosition (.ordinary 621) "2"
         "当事人没有约定检验期限的，买受人应当在发现或者应当发现标的物的数量或者质量不符合约定的合理期限内通知出卖人。买受人在合理期限内未通知或者自收到标的物之日起二年内未通知出卖人的，视为标的物的数量或者质量符合约定；但是，对标的物有质量保证期的，适用质量保证期，不适用该二年的规定。"
     methods := [.literal, .systematic]
     conclusion := "有质保期则以受法定最低期限保护的质保期替代二年，否则保留二年上限。"
     scopeNote := "只确定自收货起的外限，不认定发现后通知所需的合理期限。"
     supporting := [⟨statutoryFloorModel.reading.source, .relatedProvision, "质保期的法定最低期限。"⟩]
     assumptions := ["二年仍按平年共 730 日近似。"] },
   outerLimitDays⟩

@[legal_model] def outerLimitBases : LegalModel (List OuterLimitBasis) :=
  ⟨outerLimitModel.reading, [.twoYears, .warranty]⟩

@[legal_model] def outerLimitBasisMapping : LegalModel.EnumerationMapping outerLimitBases where
  entries := [("自收到标的物之日起二年内", [.twoYears]),
              ("对标的物有质量保证期的，适用质量保证期，不适用该二年的规定", [.warranty])]

@[legal_model] def noticeModel : LegalModel (InspectionInput → InspectionNoticeResult) :=
  ⟨{ source := outerLimitModel.reading.source
     methods := [.literal, .systematic]
     conclusion := "不适用约定期限且无出卖人明知或应知例外时，及时通知须同时满足外限及发现或应当发现后的合理期限。"
     scopeNote := "超过外限可单独判断。未超过外限而合理期限或其起点缺证时保留未定。"
     supporting := [
       ⟨outerLimitModel.reading.source.atPosition (.ordinary 620) "1" "买受人收到标的物时应当在约定的检验期限内检验。没有约定检验期限的，应当及时检验。",
        .relatedProvision, "收货时检验义务的背景，不据此推定实际发现日。"⟩,
       ⟨outerLimitModel.reading.source.atPosition (.ordinary 621) "1" "当事人约定检验期限的，买受人应当在检验期限内将标的物的数量或者质量不符合约定的情形通知出卖人。买受人怠于通知的，视为标的物的数量或者质量符合约定。",
        .relatedProvision, "适用约定检验期时以约定期限为准。"⟩,
       ⟨outerLimitModel.reading.source.atPosition (.ordinary 621) "3" "出卖人知道或者应当知道提供的标的物不符合约定的，买受人不受前两款规定的通知时间的限制。",
        .relatedProvision, "出卖人知道或应知时不受前两款的通知时间限制。"⟩,
       ⟨apparentDefectModel.reading.source, .relatedProvision, "过短约定仅约束外观瑕疵。"⟩,
       ⟨statutoryFloorModel.reading.source, .relatedProvision, "检验期限和质保期的法定下限。"⟩,
       ⟨⟨⟨.pending "sale_contract_interp" "最高人民法院关于审理买卖合同纠纷案件适用法律问题的解释",
            "2020-12-23", .ordinary 12, "1"⟩, "人民法院具体认定民法典第六百二十一条第二款规定的“合理期限”时，应当综合当事人之间的交易性质、交易目的、交易方式、交易习惯、标的物的种类、数量、性质、安装和使用情况、瑕疵的性质、买受人应尽的合理注意义务、检验方法和难易程度、买受人或者检验人所处的具体环境、自身技能以及其他合理因素，依据诚实信用原则进行判断。"⟩,
        .authoritativeInterpretation, "2020 年修正，第十二条第一款将合理期限留给个案综合判断。"⟩,
       ⟨⟨⟨.pending "sale_contract_interp" "最高人民法院关于审理买卖合同纠纷案件适用法律问题的解释",
            "2020-12-23", .ordinary 12, "2"⟩, "民法典第六百二十一条第二款规定的“二年”是最长的合理期限。该期限为不变期间，不适用诉讼时效中止、中断或者延长的规定。"⟩,
        .authoritativeInterpretation, "2020 年修正，第十二条第二款明确二年为最长合理期限。"⟩]
     assumptions := ["整日序号，二年按 730 日近似。无通知日表示已查明怠于通知。"]
     externalFacts := ["发现或应当发现日及合理期限长短，检验期限是否过短，瑕疵类别及出卖人知情情况。"] },
   evaluateInspectionNotice⟩

@[legal_model] def noticeEffects : LegalModel (List InspectionNoticeResult) :=
  ⟨noticeModel.reading, [.timelyNotice, .deemedConforming, .unrestrictedSellerBadFaith]⟩

@[legal_model] def noticeEffectMapping : LegalModel.EnumerationMapping noticeEffects where
  entries := [("合理期限内通知出卖人", [.timelyNotice]),
              ("视为标的物的数量或者质量符合约定", [.deemedConforming]),
              ("不受前两款规定的通知时间的限制", [.unrestrictedSellerBadFaith])]

@[legal_model] def receiptModel : LegalModel (Bool → Bool → Bool → Bool) :=
  ⟨{ source := noticeModel.reading.source.atPosition (.ordinary 623) "1"
         "当事人对检验期限未作约定，买受人签收的送货单、确认单等载明标的物数量、型号、规格的，推定买受人已经对数量和外观瑕疵进行检验，但是有相关证据足以推翻的除外。"
     methods := [.literal]
     conclusion := "未约定检验期限且签收单据载明相应事项时推定已检验数量和外观瑕疵，反证足以推翻时除外。"
     scopeNote := "不推定已检验隐蔽瑕疵，也不据此认定通知及时。"
     externalFacts := ["单据的签收、记载事项和反证的证明力。"] },
   receiptPresumesApparentInspection⟩

/-- 对照条款位置，防止期限、例外、签收推定或司法解释的条号错挂。 -/
theorem art621_notice_source_positions :
    let positions := [noticeModel.provision, receiptModel.provision] ++
      noticeModel.supporting.map (·.provision)
    positions.map (fun p => (p.article, p.paragraph)) =
      [(.ordinary 621, "2"), (.ordinary 623, "1"), (.ordinary 620, "1"),
       (.ordinary 621, "1"), (.ordinary 621, "3"), (.ordinary 622, "1"),
       (.ordinary 622, "2"), (.ordinary 12, "1"), (.ordinary 12, "2")] := by
  rfl

/-- 即使质保期恰好也是 730 日，适用的仍是质保期。 -/
theorem art621_outer_limit_basis (q : Nat) (s : Option Nat) :
    outerLimitBasisMapping.entries =
      [("自收到标的物之日起二年内", [.twoYears]),
       ("对标的物有质量保证期的，适用质量保证期，不适用该二年的规定", [.warranty])] ∧
    selectOuterLimit none s = (.twoYears, 730) ∧
    selectOuterLimit (some q) s = (.warranty, max q (s.getD 0)) := by
  exact ⟨rfl, rfl, rfl⟩

/-- 在通知日同日发现且给定一天合理期限，单独检验二年近似上限及长短质保期。 -/
theorem art621_two_year_and_warranty_switch_concrete :
    evaluateInspectionNotice ⟨some 100, some 829, some 829, none, false, none, none, some 1, false, .latent⟩ = .timelyNotice ∧
    evaluateInspectionNotice ⟨some 100, some 830, some 830, none, false, none, none, some 1, false, .latent⟩ = .timelyNotice ∧
    evaluateInspectionNotice ⟨some 100, some 831, some 831, none, false, none, none, some 1, false, .latent⟩ = .deemedConforming ∧
    evaluateInspectionNotice ⟨some 100, some 831, some 831, none, false, some 1095, none, some 1, false, .latent⟩ = .timelyNotice ∧
    evaluateInspectionNotice ⟨some 100, some 1195, some 1195, none, false, some 1095, none, some 1, false, .latent⟩ = .timelyNotice ∧
    evaluateInspectionNotice ⟨some 100, some 1196, some 1196, none, false, some 1095, none, some 1, false, .latent⟩ = .deemedConforming ∧
    evaluateInspectionNotice ⟨some 100, some 465, some 465, none, false, some 365, none, some 1, false, .latent⟩ = .timelyNotice ∧
    evaluateInspectionNotice ⟨some 100, some 466, some 466, none, false, some 365, none, some 1, false, .latent⟩ = .deemedConforming := by
  decide

/-- 反空洞锚定理（`decide` 数字锚 #2）：第 622 条过短约定仅限外观瑕疵、法定底线覆盖及第 623 条签收单推定与推翻。 -/
theorem art622_art623_short_period_and_receipt_concrete :
    evaluateInspectionNotice ⟨some 100, none, some 111, some 10, true, none, none, none, false, .apparent⟩ = .deemedConforming ∧
    evaluateInspectionNotice ⟨some 100, none, some 111, some 10, true, none, none, none, false, .latent⟩ = .undetermined ∧
    evaluateInspectionNotice ⟨some 100, some 110, some 111, some 10, true, none, none, some 1, false, .latent⟩ = .timelyNotice ∧
    evaluateInspectionNotice ⟨some 100, none, some 125, some 10, false, none, some 30, none, false, .apparent⟩ = .timelyNotice ∧
    evaluateInspectionNotice ⟨some 100, none, some 131, some 10, false, none, some 30, none, false, .apparent⟩ = .deemedConforming ∧
    receiptPresumesApparentInspection true true false = true ∧
    receiptPresumesApparentInspection true true true = false ∧
    receiptPresumesApparentInspection false true false = false := by
  decide

/-- 规格定理：第 621 条第 3 款出卖人知道或应当知道不符合约定时，买受人恒不受通知时间限制。 -/
theorem art621_seller_bad_faith_always_unrestricted (inp : InspectionInput)
    (h : inp.sellerKnewOrOughtNonconforming = true) :
    evaluateInspectionNotice inp = .unrestrictedSellerBadFaith := by
  simp [evaluateInspectionNotice, h]

/-- 规格定理：收货日缺失（`deliveryDay = none`）且出卖人无恶意时返回 `.undetermined`。 -/
theorem art621_missing_delivery_day_undetermined
    (disc n a q s r : Option Nat) (short : Bool) (dt : DefectType) :
    evaluateInspectionNotice ⟨none, disc, n, a, short, q, s, r, false, dt⟩ = .undetermined := by
  rfl

/-- 规格定理：第 621 条约定检验期限内怠于通知（`noticeDay = none`）恒视为符合约定。 -/
theorem art621_agreed_period_no_notice_deemed_conforming
    (deliv a : Nat) (disc q s r : Option Nat) (dt : DefectType) :
    evaluateInspectionNotice ⟨some deliv, disc, none, some a, false, q, s, r, false, dt⟩ =
      .deemedConforming := by
  simp [evaluateInspectionNotice]

/-- 无适用约定时，超过外限足以判定，不依赖发现日或合理期限。 -/
theorem art621_outer_limit_exceeded (d n : Nat) (disc r a q s : Option Nat)
    (short : Bool) (dt : DefectType)
    (route : a = none ∨ (short = true ∧ dt = .latent))
    (late : d + outerLimitDays q s < n) :
    evaluateInspectionNotice ⟨some d, disc, some n, a, short, q, s, r, false, dt⟩ =
      .deemedConforming := by
  have h : ¬ n < d := by omega
  rcases route with hnone | ⟨rfl, rfl⟩
  · simp [evaluateInspectionNotice, hnone, h, late]
  · cases a <;> simp [evaluateInspectionNotice, h, late]

/-- 在外限内缺任一必要事实都未定，覆盖质保期、法定下限和过短约定的隐蔽瑕疵。 -/
theorem art621_missing_reasonable_facts (d n : Nat) (disc r a q s : Option Nat)
    (short : Bool) (dt : DefectType)
    (route : a = none ∨ (short = true ∧ dt = .latent))
    (start : d ≤ n) (cap : n ≤ d + outerLimitDays q s)
    (missing : disc = none ∨ r = none) :
    evaluateInspectionNotice ⟨some d, disc, some n, a, short, q, s, r, false, dt⟩ =
      .undetermined := by
  have h := Nat.not_lt.mpr start
  have hcap := Nat.not_lt.mpr cap
  rcases route with rfl | ⟨rfl, rfl⟩
  · rcases missing with rfl | rfl
    · simp [evaluateInspectionNotice, h, hcap]
    · cases disc <;> simp [evaluateInspectionNotice, h, hcap]
  · cases a <;> rcases missing with rfl | rfl <;>
      simp [evaluateInspectionNotice, h, hcap] <;> cases disc <;> rfl

/-- 日期和合理期限已知且无适用约定时，及时恰须日期顺序和两道期限同时满足。 -/
theorem art621_timely_iff (d disc n r : Nat) (a q s : Option Nat)
    (short : Bool) (dt : DefectType)
    (route : a = none ∨ (short = true ∧ dt = .latent)) :
    evaluateInspectionNotice ⟨some d, some disc, some n, a, short, q, s, some r, false, dt⟩ =
      .timelyNotice ↔
    d ≤ n ∧ n ≤ d + outerLimitDays q s ∧ disc ≤ n ∧ n ≤ disc + r := by
  rcases route with rfl | ⟨rfl, rfl⟩
  · simp [evaluateInspectionNotice]
    repeat' split
    all_goals simp <;> omega
  · cases a <;> simp [evaluateInspectionNotice]
    all_goals repeat' split
    all_goals simp <;> omega

/-- 质保期只替代二年外限。即使在质保期内，错过已知的合理期限仍视为符合约定。 -/
theorem art621_warranty_overrides_two_year_cap
    (d q n disc r : Nat) (h1 : d ≤ n) (h2 : n ≤ d + q) (h3 : disc ≤ n) :
    evaluateInspectionNotice ⟨some d, some disc, some n, none, false, some q, none,
      some r, false, .latent⟩ =
    if n ≤ disc + r then .timelyNotice else .deemedConforming := by
  simp [evaluateInspectionNotice, outerLimitDays, selectOuterLimit, Nat.not_lt.mpr h1, Nat.not_lt.mpr h2,
    Nat.not_lt.mpr h3]

/-- 同一笔交易中只改变合理期限或发现日。30、90 日是外部输入，并非法定天数。 -/
theorem art621_reasonable_notice_concrete :
    evaluateInspectionNotice ⟨some 0, some 10, some 100, none, false, none, none, some 30, false, .latent⟩ = .deemedConforming ∧
    evaluateInspectionNotice ⟨some 0, some 10, some 100, none, false, none, none, none, false, .latent⟩ = .undetermined ∧
    evaluateInspectionNotice ⟨some 0, none, some 100, none, false, none, none, some 90, false, .latent⟩ = .undetermined ∧
    evaluateInspectionNotice ⟨some 0, some 10, some 100, none, false, none, none, some 89, false, .latent⟩ = .deemedConforming ∧
    evaluateInspectionNotice ⟨some 0, some 10, some 100, none, false, none, none, some 90, false, .latent⟩ = .timelyNotice ∧
    evaluateInspectionNotice ⟨some 0, some 10, some 100, none, false, some 200, none, some 89, false, .latent⟩ = .deemedConforming ∧
    evaluateInspectionNotice ⟨some 0, none, some 100, none, false, some 99, none, none, false, .latent⟩ = .deemedConforming ∧
    evaluateInspectionNotice ⟨some 0, none, some 100, none, false, some 99, some 100, none, false, .latent⟩ = .undetermined := by
  decide

/-- 约定期限适用时，缺发现日和合理期限不妨碍按约定判断，首末日均在内。 -/
theorem art621_agreed_notice_interval (d a n : Nat) (disc r q : Option Nat)
    (dt : DefectType) (h : d ≤ n) (last : n ≤ d + a) :
    evaluateInspectionNotice ⟨some d, disc, some n, some a, false, q, none, r, false, dt⟩ =
      .timelyNotice := by
  simp [evaluateInspectionNotice, Nat.not_lt.mpr h, last]

/-- 比较期限的辅助函数只保留已有的一项，不凭空补出另一项。 -/
theorem art622_single_period (a : Nat) :
    effectivePeriodWithStatutoryFloor (some a) none = some a ∧
    effectivePeriodWithStatutoryFloor none (some a) = some a ∧
    effectivePeriodWithStatutoryFloor none none = none := by
  exact ⟨rfl, rfl, rfl⟩

/-- 规格定理：第 622 条第 2 款约定或质保期限短于法定最低期限时，结果不低于法定最低期限。 -/
theorem art622_statutory_floor_never_shortened (a s : Nat) :
    effectivePeriodWithStatutoryFloor (some a) (some s) = some (max a s) ∧ s ≤ max a s := by
  exact ⟨rfl, Nat.le_max_right a s⟩

/-- 对隐蔽瑕疵，过短约定的判断等同于无约定，仍须核对合理期限和外限。 -/
theorem art622_too_short_agreed_period_only_binds_apparent
    (deliv a : Nat) (disc n q s r : Option Nat) :
    evaluateInspectionNotice ⟨some deliv, disc, n, some a, true, q, s, r, false, .latent⟩ =
    evaluateInspectionNotice ⟨some deliv, disc, n, none, true, q, s, r, false, .latent⟩ := by
  rfl

/-- 规格定理：第 623 条存在相反证据足以推翻时，签收单推定恒不成立。 -/
theorem art623_contrary_evidence_rebuts_presumption (noAgr listed : Bool) :
    receiptPresumesApparentInspection noAgr listed true = false := by
  cases noAgr <;> cases listed <;> decide

/-- 规格定理：第 623 条签收单推定仅在未约定检验期限且单据载明数量型号规格且无相反证据时成立。 -/
theorem art623_presumption_requires_no_agreed_period_and_listed_specs
    (noAgr listed rebut : Bool) :
    receiptPresumesApparentInspection noAgr listed rebut = true ↔
      noAgr = true ∧ listed = true ∧ rebut = false := by
  cases noAgr <;> cases listed <;> cases rebut <;> decide

end CnLaw.Semantics.SaleInspectionPeriod
