import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Administrative.CustomsLaw.SupervisionAndLiability

/-!
# 《中华人民共和国海关行政处罚实施条例》（2022 修订现行版）核心规则与上位法口径核验

- **正式法名**：《中华人民共和国海关行政处罚实施条例》（行政法规，待登记键 `sc_decree_752_customs_penalty_2022`）
- **公布与修订**：2004 年 9 月 19 日国务院令第 420 号公布；2022 年 3 月 29 日国务院令第 752 号《国务院关于修改和废止部分行政法规的决定》修订，2022 年 5 月 1 日施行（现行有效）。
- **官方来源**：海关总署直属站点官方发布全文 PDF（`http://huhehaote.customs.gov.cn/huangpu_customs/fileDir/resource/cms/article/5439397/5439466/2023102009022141810.pdf`）及国务院令第 752 号修改决定文本（`https://www.12371.cn/2022/04/07/ARTI1649323843230309.shtml`）。

阅读与核验导航：
1. **第 7–8 条**：六项走私行为与两项按走私行为论处之三值门控（保留第 8 条第 2 项后段应税“货物”不含“物品”的字面范围，并桥接上位法《海关法》第 83 条 `quasiSmugglingRule`）；
2. **第 9 条**：三项走私行政处罚阶梯（禁限与应税货物/物品强制没收＋裁量性“可以并处”罚款）及第 2 款运输工具/掩护物没收与特制设备从重；
3. **第 10 条 vs 上位法《海关法》第 84 条**：通谋提供便利人转依第 9 条“可以并处”罚款，与上位法《海关法》第 84 条强制“并处罚款”存在刚性口径冲突；
4. **第 11 条（2022 修订版）**：特定监管业务企业“可以撤销注册登记” vs 报关企业/人员“禁止从事报关活动”的资格罚刚性不对称；
5. **第 15 条**：五项申报不实罚款阶梯（精确整数比例检验，含第 5 项“影响国家外汇、出口退税管理的，处申报价格 10% 以上 50% 以下罚款”）与第(一)(二)项区间重叠；
6. **第 22 条与第 26 条（2022 修订版）**：违反海关监管规定之警告、5 万元罚款上限与 6 个月暂停业务边界（对比第 9 条走私没收货物/工具边界）。

模型边界：金额统一采用整数人民币**分**（`Nat`），比例计算采用交叉相乘（无浮点或截断除法误差）；期限采用法定域单位（1 年、2 年、6 个月），不折算为固定日数；不替代个案事实认定与管辖划分。
-/

namespace CnLaw.Semantics.Administrative.CustomsLaw.PenaltyImplementation

open CnLaw CnLaw.LawSource CnLaw.Organization
open CnLaw.Semantics.Administrative.CustomsLaw.SupervisionAndLiability

/-! ## 一、法源定位辅助与基础结果结构 -/

@[legal_auxiliary "行政法规《中华人民共和国海关行政处罚实施条例》（2022-05-01施行）待登记法源定位辅助"]
private def implProvision (article : Nat) (paragraph : String) : Provision :=
  ⟨.pending "sc_decree_752_customs_penalty_2022" "中华人民共和国海关行政处罚实施条例",
   "2022-05-01", .ordinary article, paragraph⟩

/-- 第 9–10 条行政走私处罚结构化结果（区分必处没收、必处罚款与裁量并处罚款）。 -/
@[legal_auxiliary "第9条与第10条行政走私处罚结果结构表示，非有限法条枚举"]
structure CustomsSmugglingPenaltyOutcome where
  triggered : FactStatus
  mandatoryConfiscation : FactStatus
  mandatoryFine : FactStatus
  discretionaryFineAllowed : FactStatus
  /-- 罚款法定上限（人民币分，`Nat`）；无上限或未触发时按具体档位给出。 -/
  maxFineFen : Nat
  deriving DecidableEq, Repr

/-- 第 9 条第 2 款运输工具、掩护物与特制设备附加处置结果。 -/
@[legal_auxiliary "第9条第2款运输工具、掩护物及特制设备处置结构表示"]
structure ConveyanceAndDeviceOutcome where
  confiscateConveyanceOrCoverGoods : FactStatus
  confiscateOrDemolishSpecialDevice : FactStatus
  aggravatedPenaltyRequired : FactStatus
  deriving DecidableEq, Repr

/-- 第 11 条（2022 修订版）双主体资格罚结果。 -/
@[legal_auxiliary "第11条双主体资格罚结果结构表示"]
structure Art11QualificationOutcome where
  mayRevokeRegistration : FactStatus
  mandatoryProhibitDeclaration : FactStatus
  deriving DecidableEq, Repr

/-- 第 22 条与第 26 条违反监管规定处罚结果。 -/
@[legal_auxiliary "第22条与第26条违反监管规定处罚结果结构表示"]
structure RegulatorySanctionOutcome where
  orderCorrection : FactStatus
  warningIssued : FactStatus
  discretionaryFineAllowed : FactStatus
  maxFineFen : Nat
  confiscateIllegalGainsIfAny : FactStatus
  confiscateGoodsOrConveyance : FactStatus
  maySuspendBusinessUpToSixMonths : FactStatus
  deriving DecidableEq, Repr

/-! ## 二、第 7 条走私行为与第 8 条按走私行为论处 -/

/-- 第 7 条六项法定走私行为方式枚举。 -/
@[legal_model, legal_non_action] inductive Art7SmugglingMode where
  | nonCustomsPortCrossBorder
  | customsPortEvasion
  | forgedDocsDomesticSale
  | forgedDocsOrYieldFraudEscapeSupervision
  | specialZoneUnauthorizedRemoval
  | otherEvasionConstitutingSmuggling
  deriving DecidableEq, Repr

@[legal_model] def art7SmugglingModes : LegalModel (List Art7SmugglingMode) :=
  ⟨{ source := ⟨implProvision 7 "1",
       "违反海关法及其他有关法律、行政法规，逃避海关监管，偷逃应纳税款、逃避国家有关进出境的禁止性或者限制性管理，有下列情形之一的，是走私行为："⟩
     supporting :=
       [⟨⟨implProvision 7 "1.1",
          "（一）未经国务院或者国务院授权的机关批准，从未设立海关的地点运输、携带国家禁止或者限制进出境的货物、物品或者依法应当缴纳税款的货物、物品进出境的；"⟩,
         .relatedProvision, "第7条第1项绕关走私。"⟩,
        ⟨⟨implProvision 7 "1.2",
          "（二）经过设立海关的地点，以藏匿、伪装、瞒报、伪报或者其他方式逃避海关监管，运输、携带、邮寄国家禁止或者限制进出境的货物、物品或者依法应当缴纳税款的货物、物品进出境的；"⟩,
         .relatedProvision, "第7条第2项通关渠道逃避监管走私。"⟩,
        ⟨⟨implProvision 7 "1.3",
          "（三）使用伪造、变造的手册、单证、印章、账册、电子数据或者以其他方式逃避海关监管，擅自将海关监管货物、物品、进境的境外运输工具，在境内销售的；"⟩,
         .relatedProvision, "第7条第3项监管货物物品擅自内销。"⟩,
        ⟨⟨implProvision 7 "1.4",
          "（四）使用伪造、变造的手册、单证、印章、账册、电子数据或者以伪报加工贸易制成品单位耗料量等方式，致使海关监管货物、物品脱离监管的；"⟩,
         .relatedProvision, "第7条第4项加工贸易等脱离监管。"⟩,
        ⟨⟨implProvision 7 "1.5",
          "（五）以藏匿、伪装、瞒报、伪报或者其他方式逃避海关监管，擅自将保税区、出口加工区等海关特殊监管区域内的海关监管货物、物品，运出区外的；"⟩,
         .relatedProvision, "第7条第5项特殊监管区擅自运出。"⟩,
        ⟨⟨implProvision 7 "1.6",
          "（六）有逃避海关监管，构成走私的其他行为的。"⟩,
         .relatedProvision, "第7条第6项兜底走私情形。"⟩]
     methods := [.literal]
     conclusion := "第7条封闭列举五类具体走私方式加一项兜底情形，须同时满足违法逃避监管与偷逃税款或逃避禁限管理目的。"
     scopeNote := "仅刻画法定构成要件结构，不替代个案取证与税额核定。" },
   [.nonCustomsPortCrossBorder, .customsPortEvasion, .forgedDocsDomesticSale,
    .forgedDocsOrYieldFraudEscapeSupervision, .specialZoneUnauthorizedRemoval,
    .otherEvasionConstitutingSmuggling]⟩

@[legal_model] def art7SmugglingModeTerms : LegalModel.EnumerationMapping art7SmugglingModes where
  entries :=
    [("从未设立海关的地点", [.nonCustomsPortCrossBorder]),
     ("经过设立海关的地点", [.customsPortEvasion]),
     ("在境内销售", [.forgedDocsDomesticSale]),
     ("脱离监管", [.forgedDocsOrYieldFraudEscapeSupervision]),
     ("运出区外", [.specialZoneUnauthorizedRemoval]),
     ("构成走私的其他行为", [.otherEvasionConstitutingSmuggling])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 第 7 条走私行为三值判定输入。 -/
@[legal_model] structure Art7Input where
  mode : Art7SmugglingMode
  violatesLawAndEvadesSupervision : FactStatus
  evadesTaxOrProhibitionControl : FactStatus
  modeActCommitted : FactStatus
  deriving DecidableEq, Repr

/-- 第 7 条走私行为三值判定规则。 -/
@[legal_model] def art7IsSmuggling : LegalModel (Art7Input → FactStatus) :=
  ⟨{ art7SmugglingModes.reading with
     conclusion := "违法逃避监管、偷逃税款或逃避禁限管理、实施第7条所列行为三项同时确证方构成走私行为，任一否定即否定，其余保持待查。"
     scopeNote := "不替代个案取证与管辖分工认定。" },
   fun i =>
     i.violatesLawAndEvadesSupervision.and (i.evadesTaxOrProhibitionControl.and i.modeActCommitted)⟩

theorem art7_isSmuggling_tristate_iff (i : Art7Input) :
    (art7IsSmuggling.expected i = .established ↔
      i.violatesLawAndEvadesSupervision = .established ∧
      i.evadesTaxOrProhibitionControl = .established ∧
      i.modeActCommitted = .established) ∧
    (art7IsSmuggling.expected i = .negated ↔
      i.violatesLawAndEvadesSupervision = .negated ∨
      i.evadesTaxOrProhibitionControl = .negated ∨
      i.modeActCommitted = .negated) := by
  cases i with
  | mk m a b c =>
    cases a <;> cases b <;> cases c <;> simp [art7IsSmuggling, FactStatus.and]

/-- 第 8 条按走私行为论处输入（显式区分海上对象为“货物”或“物品”，忠实于原文）。 -/
@[legal_model] structure Art8Input where
  knowsSmuggledAndDirectPurchase : FactStatus
  inBoundaryWatersWithoutProof : FactStatus
  objectKind : MaritimeObjectKind
  isProhibitedOrRestricted : FactStatus
  isDutiable : FactStatus
  deriving DecidableEq, Repr

/-- 第 8 条：明知是走私进口货物物品直接向走私人非法收购，或在内海领海界河界湖无合法证明运销禁限货物物品/应税货物（原文后段无“物品”）。 -/
@[legal_model] def art8DeemedSmuggling : LegalModel (Art8Input → FactStatus) :=
  ⟨{ source := ⟨implProvision 8 "1",
       "有下列行为之一的，按走私行为论处："⟩
     supporting :=
       [⟨⟨implProvision 8 "1.1",
          "（一）明知是走私进口的货物、物品，直接向走私人非法收购的；"⟩,
         .relatedProvision, "第8条第1项明文含“明知”要件。"⟩,
        ⟨⟨implProvision 8 "1.2",
          "（二）在内海、领海、界河、界湖，船舶及所载人员运输、收购、贩卖国家禁止或者限制进出境的货物、物品，或者运输、收购、贩卖依法应当缴纳税款的货物，没有合法证明的。"⟩,
         .relatedProvision, "第8条第2项后段仅写“依法应当缴纳税款的货物”，未写“物品”，与上位法《海关法》第83条第2项字面范围一致。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第8条第2项后段字面范围仅涵盖应税货物，不含应税物品；在五元输入映射上与《海关法》第83条 `quasiSmugglingRule` 输出恒等。"
     scopeNote := "第8条第1项原文出现“明知是走私进口的货物、物品”，而仓内 `SupervisionAndLiability.lean` 所录《海关法》第83条第1项原文作“直接向走私人非法收购走私进口的货物、物品的”，未出现“明知”二字；两规定之语义恒等仅指将二者统一归入第一输入槽位后的判定结构映射。" },
   fun i =>
     let item2Target :=
       i.isProhibitedOrRestricted.or
         (match i.objectKind with
          | .goods => i.isDutiable
          | .articles => .negated)
     i.knowsSmuggledAndDirectPurchase.or (i.inBoundaryWatersWithoutProof.and item2Target)⟩

theorem art8_bridges_customsLaw_art83 (i : Art8Input) :
    art8DeemedSmuggling.expected i =
      quasiSmugglingRule.expected
        ⟨i.knowsSmuggledAndDirectPurchase, i.inBoundaryWatersWithoutProof,
         i.objectKind, i.isProhibitedOrRestricted, i.isDutiable⟩ := by
  cases i with
  | mk dp wb ok pr du =>
    cases dp <;> cases wb <;> cases ok <;> cases pr <;> cases du <;> rfl

theorem art8_dutiable_articles_omission :
    art8DeemedSmuggling.expected ⟨.negated, .established, .goods, .negated, .established⟩ = .established ∧
    art8DeemedSmuggling.expected ⟨.negated, .established, .articles, .negated, .established⟩ = .negated ∧
    art8DeemedSmuggling.expected ⟨.negated, .established, .articles, .established, .negated⟩ = .established ∧
    art8DeemedSmuggling.expected ⟨.undetermined, .negated, .goods, .negated, .negated⟩ = .undetermined := by
  decide

/-! ## 三、第 9 条走私行政处罚阶梯与运输工具/特制设备处置 -/

/-- 第 9 条第 1 款走私标的类目枚举（四细分项）。 -/
@[legal_model, legal_non_action] inductive Art9SmugglingCategory where
  | prohibitedGoods
  | prohibitedArticles
  | restrictedPermitOnly
  | dutiableTaxOnly
  deriving DecidableEq, Repr

@[legal_model] def art9SmugglingCategories : LegalModel (List Art9SmugglingCategory) :=
  ⟨{ source := ⟨implProvision 9 "1",
       "有本实施条例第七条、第八条所列行为之一的，依照下列规定处罚："⟩
     supporting :=
       [⟨⟨implProvision 9 "1.1",
          "（一）走私国家禁止进出口的货物的，没收走私货物及违法所得，可以并处100万元以下罚款；走私国家禁止进出境的物品的，没收走私物品及违法所得，可以并处10万元以下罚款；"⟩,
         .relatedProvision, "第9条第1项区分禁止进出口货物（100万元）与禁止进出境物品（10万元）。"⟩,
        ⟨⟨implProvision 9 "1.2",
          "（二）应当提交许可证件而未提交但未偷逃税款，走私国家限制进出境的货物、物品的，没收走私货物、物品及违法所得，可以并处走私货物、物品等值以下罚款；"⟩,
         .relatedProvision, "第9条第2项限制进出境未偷逃税款（等值以下）。"⟩,
        ⟨⟨implProvision 9 "1.3",
          "（三）偷逃应纳税款但未逃避许可证件管理，走私依法应当缴纳税款的货物、物品的，没收走私货物、物品及违法所得，可以并处偷逃应纳税款3倍以下罚款。"⟩,
         .relatedProvision, "第9条第3项偷逃应纳税款未逃避许可证件（3倍以下）。"⟩]
     methods := [.literal]
     conclusion := "第9条第1款全部三项四细分均采用“没收走私货物/物品及违法所得，可以并处……以下罚款”结构，无必处罚款。"
     scopeNote := "同时逃避许可证件管理与偷逃应纳税款的竞合情形未在本款单列，须依实务择一从重或另行核定。" },
   [.prohibitedGoods, .prohibitedArticles, .restrictedPermitOnly, .dutiableTaxOnly]⟩

@[legal_model] def art9SmugglingCategoryTerms :
    LegalModel.EnumerationMapping art9SmugglingCategories where
  entries :=
    [("禁止进出口的货物", [.prohibitedGoods]),
     ("禁止进出境的物品", [.prohibitedArticles]),
     ("限制进出境", [.restrictedPermitOnly]),
     ("依法应当缴纳税款", [.dutiableTaxOnly])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 第 9 条第 1 款行政处罚计算（金额单位：人民币分 `Nat`）。 -/
@[legal_model] def art9Penalty :
    LegalModel (Art9SmugglingCategory → FactStatus → Nat → Nat → CustomsSmugglingPenaltyOutcome) :=
  ⟨{ art9SmugglingCategories.reading with
     conclusion := "走私行为确证时强制没收走私货品及违法所得，罚款为裁量性“可以并处”且上限按四细分项精确计算（100万元、10万元、货值等值、偷逃税款3倍）。"
     scopeNote := "金额单位为整数人民币分（`Nat`），`goodsValueFen` 用于第(二)项等值上限，`evadedTaxFen` 用于第(三)项3倍上限。" },
   fun cat smugglingEstablished goodsValueFen evadedTaxFen =>
     let cap :=
       match cat with
       | .prohibitedGoods => 100_000_000
       | .prohibitedArticles => 10_000_000
       | .restrictedPermitOnly => goodsValueFen
       | .dutiableTaxOnly => 3 * evadedTaxFen
     { triggered := smugglingEstablished
       mandatoryConfiscation := smugglingEstablished
       mandatoryFine := .negated
       discretionaryFineAllowed := smugglingEstablished
       maxFineFen := cap }⟩

theorem art9_penalty_exact_caps_and_discretionary_fine
    (cat : Art9SmugglingCategory) (val tax : Nat) :
    let out := art9Penalty.expected cat .established val tax
    out.mandatoryConfiscation = .established ∧
    out.mandatoryFine = .negated ∧
    out.discretionaryFineAllowed = .established ∧
    out.maxFineFen =
      match cat with
      | .prohibitedGoods => 100_000_000
      | .prohibitedArticles => 10_000_000
      | .restrictedPermitOnly => val
      | .dutiableTaxOnly => 3 * tax := by
  cases cat <;> simp [art9Penalty]

theorem art9_penalty_undetermined_preserved (cat : Art9SmugglingCategory) (val tax : Nat) :
    (art9Penalty.expected cat .undetermined val tax).triggered = .undetermined ∧
    (art9Penalty.expected cat .undetermined val tax).mandatoryConfiscation = .undetermined ∧
    (art9Penalty.expected cat .undetermined val tax).discretionaryFineAllowed = .undetermined := by
  cases cat <;> exact ⟨rfl, rfl, rfl⟩

/-- 第 9 条第 2 款运输工具、掩护物及特制设备输入（2 年窗口按法定年域直接计数，不折算固定日数）。 -/
@[legal_model] structure Art9Para2Input where
  dedicatedToSmuggling : FactStatus
  /-- 2 年内用于走私的累计次数（按法定年域窗口直接计数，不折算固定日数）。 -/
  smugglingCountWithinTwoYears : Nat
  /-- 是否存在藏匿走私货物、物品的特制设备、夹层、暗格（独立触发应当没收或责令拆毁）。 -/
  hasConcealingSpecialDevice : FactStatus
  /-- 是否实际使用上述特制设备、夹层、暗格实施走私（独立触发应当从重处罚）。 -/
  usedSpecialDeviceInSmuggling : FactStatus
  deriving DecidableEq, Repr

/-- 第 9 条第 2 款附加处置规则。 -/
@[legal_model] def art9ConveyanceAndDeviceRule :
    LegalModel (Art9Para2Input → ConveyanceAndDeviceOutcome) :=
  ⟨{ source := ⟨implProvision 9 "2",
       "专门用于走私的运输工具或者用于掩护走私的货物、物品，2年内3次以上用于走私的运输工具或者用于掩护走私的货物、物品，应当予以没收。藏匿走私货物、物品的特制设备、夹层、暗格，应当予以没收或者责令拆毁。使用特制设备、夹层、暗格实施走私的，应当从重处罚。"⟩
     methods := [.literal]
     conclusion := "专门用于走私或2年内3次以上用于走私之运输工具/掩护物应当没收；存在藏匿用特制设备、夹层、暗格的应当没收或责令拆毁；实际使用其实施走私的应当从重处罚。"
     scopeNote := "2年内按法定年域窗口直接计数，不折算为固定日数；次数为2次且非专门使用时，不触发本款没收；存在藏匿设备与实际使用实施走私两要件独立判定。" },
   fun i =>
     let repeat3 := if 3 ≤ i.smugglingCountWithinTwoYears then .established else .negated
     { confiscateConveyanceOrCoverGoods := i.dedicatedToSmuggling.or repeat3
       confiscateOrDemolishSpecialDevice := i.hasConcealingSpecialDevice
       aggravatedPenaltyRequired := i.usedSpecialDeviceInSmuggling }⟩

theorem art9p2_three_times_threshold_and_special_device :
    (art9ConveyanceAndDeviceRule.expected ⟨.negated, 2, .negated, .negated⟩).confiscateConveyanceOrCoverGoods = .negated ∧
    (art9ConveyanceAndDeviceRule.expected ⟨.negated, 3, .negated, .negated⟩).confiscateConveyanceOrCoverGoods = .established ∧
    (art9ConveyanceAndDeviceRule.expected ⟨.established, 0, .negated, .negated⟩).confiscateConveyanceOrCoverGoods = .established ∧
    (art9ConveyanceAndDeviceRule.expected ⟨.undetermined, 1, .negated, .negated⟩).confiscateConveyanceOrCoverGoods = .undetermined ∧
    -- 仅存在藏匿设备而未使用实施走私：应当没收/拆毁，但不触发从重处罚
    (art9ConveyanceAndDeviceRule.expected ⟨.negated, 0, .established, .negated⟩).confiscateOrDemolishSpecialDevice = .established ∧
    (art9ConveyanceAndDeviceRule.expected ⟨.negated, 0, .established, .negated⟩).aggravatedPenaltyRequired = .negated ∧
    -- 实际使用特制设备实施走私：触发从重处罚
    (art9ConveyanceAndDeviceRule.expected ⟨.negated, 0, .established, .established⟩).aggravatedPenaltyRequired = .established ∧
    (art9ConveyanceAndDeviceRule.expected ⟨.negated, 0, .established, .undetermined⟩).aggravatedPenaltyRequired = .undetermined := by
  decide

/-! ## 四、第 10 条通谋共同当事人 vs 上位法《海关法》第 84 条“并处罚款”刚性口径冲突 -/

/-- 第 10 条通谋提供便利输入。 -/
@[legal_model] structure Art10ConspiracyInput where
  conspiredProvidingFinancialOrDocAid : FactStatus
  conspiredProvidingTransportStorageMailOrOtherAid : FactStatus
  constitutesCrime : FactStatus
  category : Art9SmugglingCategory
  goodsValueFen : Nat
  evadedTaxFen : Nat
  deriving DecidableEq, Repr

/-- 第 10 条规则：以走私的共同当事人论处，没收违法所得，并依照第 9 条规定予以处罚（第 9 条罚款均为“可以并处”）。 -/
@[legal_model] def art10ConspiracyRule :
    LegalModel (Art10ConspiracyInput → CustomsSmugglingPenaltyOutcome) :=
  ⟨{ source := ⟨implProvision 10 "1",
       "与走私人通谋为走私人提供贷款、资金、账号、发票、证明、海关单证的，与走私人通谋为走私人提供走私货物、物品的提取、发运、运输、保管、邮寄或者其他方便的，以走私的共同当事人论处，没收违法所得，并依照本实施条例第九条的规定予以处罚。"⟩
     supporting :=
       [⟨⟨implProvision 9 "1",
          "有本实施条例第七条、第八条所列行为之一的，依照下列规定处罚："⟩,
         .relatedProvision, "第10条转依第9条处罚，而第9条三项均仅规定“可以并处”罚款。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第10条在非犯罪行政处罚下仅强制没收违法所得，罚款随第9条降格为裁量性“可以并处”，与上位法《海关法》第84条强制“并处罚款”形成刚性口径冲突。"
     scopeNote := "仅针对尚不构成犯罪的行政处罚口径冲突；构成犯罪的依法追究刑事责任。" },
   fun i =>
     let act := i.conspiredProvidingFinancialOrDocAid.or i.conspiredProvidingTransportStorageMailOrOtherAid
     let nonCrim := act.and i.constitutesCrime.not
     art9Penalty.expected i.category nonCrim i.goodsValueFen i.evadedTaxFen⟩

/-- 跨位阶规范冲突定理：对同一“非犯罪、与走私人通谋提供便利”事实，上位法《海关法》第 84 条要求强制“并处罚款”，
而下位《海关行政处罚实施条例》第 10→9 条却将罚款降格为裁量性“可以并处”（允许不并处罚款）。 -/
theorem art10_vs_customsLaw_art84_mandatory_fine_conflict
    (cat : Art9SmugglingCategory) (val tax : Nat) :
    let upperOutcome := smugglingFacilitationRule.expected
      ⟨.negated, .negated, .established, .negated⟩
    let lowerOutcome := art10ConspiracyRule.expected
      ⟨.negated, .established, .negated, cat, val, tax⟩
    upperOutcome.mandatoryConfiscation = .established ∧
    upperOutcome.mandatoryFine = .established ∧
    lowerOutcome.mandatoryConfiscation = .established ∧
    lowerOutcome.mandatoryFine = .negated ∧
    lowerOutcome.discretionaryFineAllowed = .established := by
  cases cat <;> simp [art10ConspiracyRule, art9Penalty, smugglingFacilitationRule, FactStatus.and, FactStatus.or, FactStatus.not]

theorem art10_undetermined_conspiracy_preserved (cat : Art9SmugglingCategory) (val tax : Nat) :
    (art10ConspiracyRule.expected ⟨.negated, .undetermined, .negated, cat, val, tax⟩).triggered = .undetermined ∧
    (art10ConspiracyRule.expected ⟨.negated, .established, .undetermined, cat, val, tax⟩).triggered = .undetermined := by
  cases cat <;> exact ⟨rfl, rfl⟩

/-! ## 五、第 11 条（2022 国务院令第 752 号修订版）双主体资格罚刚性不对称 -/

/-- 第 11 条适用主体枚举。 -/
@[legal_model, legal_non_action] inductive Art11SubjectKind where
  | supervisedGoodsEnterprise
  | customsDeclarationEnterpriseOrStaff
  deriving DecidableEq, Repr

@[legal_model] def art11SubjectKinds : LegalModel (List Art11SubjectKind) :=
  ⟨{ source := ⟨implProvision 11 "1",
       "海关准予从事海关监管货物的运输、储存、加工、装配、寄售、展示等业务的企业，构成走私犯罪或者1年内有2次以上走私行为的，海关可以撤销其注册登记；报关企业、报关人员有上述情形的，禁止其从事报关活动。"⟩
     methods := [.literal]
     conclusion := "2022年修订版第11条区分准予从事监管货物业务之企业（可以撤销注册登记）与报关企业及报关人员（刚性禁止从事报关活动）。"
     scopeNote := "1年内按法定年域窗口直接计数，不折算为固定日数。" },
   [.supervisedGoodsEnterprise, .customsDeclarationEnterpriseOrStaff]⟩

@[legal_model] def art11SubjectKindTerms : LegalModel.EnumerationMapping art11SubjectKinds where
  entries :=
    [("运输、储存、加工、装配", [.supervisedGoodsEnterprise]),
     ("报关企业、报关人员", [.customsDeclarationEnterpriseOrStaff])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 第 11 条资格罚判定规则。 -/
@[legal_model] def art11QualificationRule :
    LegalModel (Art11SubjectKind → FactStatus → Nat → Art11QualificationOutcome) :=
  ⟨{ art11SubjectKinds.reading with
     conclusion := "构成走私犯罪或1年内有2次以上走私行为时，监管货物业务企业属裁量“可以撤销注册登记”，而报关企业、报关人员属刚性“禁止其从事报关活动”。"
     scopeNote := "1年窗口以法定年域计数，不折算为固定日数。" },
   fun subject smugglingCrime smugglingCountWithinOneYear =>
     let repeat2 := if 2 ≤ smugglingCountWithinOneYear then .established else .negated
     let trig := smugglingCrime.or repeat2
     match subject with
     | .supervisedGoodsEnterprise =>
         { mayRevokeRegistration := trig
           mandatoryProhibitDeclaration := .negated }
     | .customsDeclarationEnterpriseOrStaff =>
         { mayRevokeRegistration := .negated
           mandatoryProhibitDeclaration := trig }⟩

theorem art11_subject_rigidity_asymmetry :
    let ent := art11QualificationRule.expected .supervisedGoodsEnterprise .negated 2
    let decl := art11QualificationRule.expected .customsDeclarationEnterpriseOrStaff .negated 2
    let below := art11QualificationRule.expected .customsDeclarationEnterpriseOrStaff .negated 1
    ent.mayRevokeRegistration = .established ∧
    ent.mandatoryProhibitDeclaration = .negated ∧
    decl.mayRevokeRegistration = .negated ∧
    decl.mandatoryProhibitDeclaration = .established ∧
    below.mandatoryProhibitDeclaration = .negated ∧
    (art11QualificationRule.expected .customsDeclarationEnterpriseOrStaff .undetermined 1).mandatoryProhibitDeclaration = .undetermined := by
  decide

/-! ## 六、第 15 条违规申报五项阶梯（精确交叉相乘比例校验） -/

/-- 第 15 条五项影响法益枚举（据 2022 现行版官方原文第(五)项为“影响国家外汇、出口退税管理”）。 -/
@[legal_model, legal_non_action] inductive Art15DeclarationImpact where
  | customsStatistics
  | supervisionOrder
  | permitControl
  | taxCollection
  | fxAndExportRebate
  deriving DecidableEq, Repr

@[legal_model] def art15DeclarationImpacts : LegalModel (List Art15DeclarationImpact) :=
  ⟨{ source := ⟨implProvision 15 "1",
       "进出口货物的品名、税则号列、数量、规格、价格、贸易方式、原产地、启运地、运抵地、最终目的地或者其他应当申报的项目未申报或者申报不实的，分别依照下列规定予以处罚，有违法所得的，没收违法所得："⟩
     supporting :=
       [⟨⟨implProvision 15 "1.1",
          "（一）影响海关统计准确性的，予以警告或者处1000元以上1万元以下罚款；"⟩,
         .relatedProvision, "第15条第1项：1000元–1万元（或警告）。"⟩,
        ⟨⟨implProvision 15 "1.2",
          "（二）影响海关监管秩序的，予以警告或者处1000元以上3万元以下罚款；"⟩,
         .relatedProvision, "第15条第2项：1000元–3万元（或警告）。"⟩,
        ⟨⟨implProvision 15 "1.3",
          "（三）影响国家许可证件管理的，处货物价值5%以上30%以下罚款；"⟩,
         .relatedProvision, "第15条第3项：货物价值5%–30%。"⟩,
        ⟨⟨implProvision 15 "1.4",
          "（四）影响国家税款征收的，处漏缴税款30%以上2倍以下罚款；"⟩,
         .relatedProvision, "第15条第4项：漏缴税款30%–200%。"⟩,
        ⟨⟨implProvision 15 "1.5",
          "（五）影响国家外汇、出口退税管理的，处申报价格10%以上50%以下罚款。"⟩,
         .relatedProvision, "第15条第5项：申报价格10%–50%（以官方现行文本为准）。"⟩]
     methods := [.literal]
     conclusion := "第15条五项申报不实按受影响监管法益分档：前两项为定额且可警告，后三项分别为货值、漏缴税款与申报价格之精确比例区间。"
     scopeNote := "构成第7条、第8条走私行为的依法转依第二章走私罚则处理，不落入本条。" },
   [.customsStatistics, .supervisionOrder, .permitControl, .taxCollection, .fxAndExportRebate]⟩

@[legal_model] def art15DeclarationImpactTerms :
    LegalModel.EnumerationMapping art15DeclarationImpacts where
  entries :=
    [("影响海关统计准确性", [.customsStatistics]),
     ("影响海关监管秩序", [.supervisionOrder]),
     ("影响国家许可证件管理", [.permitControl]),
     ("影响国家税款征收", [.taxCollection]),
     ("影响国家外汇、出口退税管理", [.fxAndExportRebate])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 第 15 条罚款合法性精确检验（采用交叉相乘 `Nat` 不等式，零舍入误差；若构成走私则优先转致走私罚则返回 `.negated`）。 -/
@[legal_model] def art15FineWithinStatutoryRange :
    LegalModel (Art15DeclarationImpact → FactStatus → Nat → Nat → FactStatus) :=
  ⟨{ art15DeclarationImpacts.reading with
     conclusion := "构成逃避监管走私时排除第15条适用；不构成走私时，按五项定额或交叉相乘比例闭区间精确判定拟处罚款合法性（第(一)(二)项“予以警告”不罚款分支不在本函数数值校验范围内）。"
     scopeNote := "`baseFen` 按项别分别为：第(一)(二)项忽略、第(三)项为货物价值、第(四)项为漏缴税款、第(五)项为申报价格。" },
   fun impact constitutesSmuggling baseFen proposedFineFen =>
     match constitutesSmuggling with
     | .established => .negated
     | .undetermined => .undetermined
     | .negated =>
       let ok :=
         match impact with
         | .customsStatistics => decide (100_000 ≤ proposedFineFen ∧ proposedFineFen ≤ 1_000_000)
         | .supervisionOrder => decide (100_000 ≤ proposedFineFen ∧ proposedFineFen ≤ 3_000_000)
         | .permitControl => decide (5 * baseFen ≤ 100 * proposedFineFen ∧ 100 * proposedFineFen ≤ 30 * baseFen)
         | .taxCollection => decide (30 * baseFen ≤ 100 * proposedFineFen ∧ 100 * proposedFineFen ≤ 200 * baseFen)
         | .fxAndExportRebate => decide (10 * baseFen ≤ 100 * proposedFineFen ∧ 100 * proposedFineFen ≤ 50 * baseFen)
       if ok then .established else .negated⟩

theorem art15_overlap_and_exact_ratio_boundaries (f : Nat) :
    (art15FineWithinStatutoryRange.expected .customsStatistics .negated 0 f = .established →
      art15FineWithinStatutoryRange.expected .supervisionOrder .negated 0 f = .established) ∧
    art15FineWithinStatutoryRange.expected .permitControl .negated 1_000_000 50_000 = .established ∧
    art15FineWithinStatutoryRange.expected .permitControl .negated 1_000_000 49_999 = .negated ∧
    art15FineWithinStatutoryRange.expected .taxCollection .negated 1_000_000 2_000_000 = .established ∧
    art15FineWithinStatutoryRange.expected .taxCollection .negated 1_000_000 2_000_001 = .negated ∧
    art15FineWithinStatutoryRange.expected .fxAndExportRebate .negated 1_000_000 500_000 = .established ∧
    art15FineWithinStatutoryRange.expected .fxAndExportRebate .negated 1_000_000 500_001 = .negated ∧
    art15FineWithinStatutoryRange.expected .taxCollection .established 1_000_000 1_000_000 = .negated ∧
    art15FineWithinStatutoryRange.expected .taxCollection .undetermined 1_000_000 1_000_000 = .undetermined ∧
    art15FineWithinStatutoryRange.expected .supervisionOrder .negated 0 99_999 = .negated ∧
    art15FineWithinStatutoryRange.expected .supervisionOrder .negated 0 3_000_001 = .negated := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  intro h
  simp only [art15FineWithinStatutoryRange] at h ⊢
  by_cases h1 : 100_000 ≤ f ∧ f ≤ 1_000_000
  · have h2 : 100_000 ≤ f ∧ f ≤ 3_000_000 := ⟨h1.1, Nat.le_trans h1.2 (by decide)⟩
    simp [h2]
  · simp [h1] at h

/-! ## 七、第 22 条与第 26 条（2022 修订版）：违规监管边界与第 9 条对比 -/

/-- 第 22 条违反进出境运输工具与查验监管规定九项行为（统一罚则：警告，可处 5 万元以下罚款，有违法所得没收违法所得）。 -/
@[legal_model, legal_non_action] inductive Art22ViolationKind where
  | unauthorizedLoadingOrBoarding
  | unauthorizedDomesticOperation
  | unauthorizedSwitchToDomestic
  | manifestDataViolation
  | offDesignatedRouteCrossBorder
  | offDesignatedRouteSupervisedCargo
  | forceMajeureUnreportedStop
  | omittedArrivalOrMoveNotice
  | refusalOfInspection
  deriving DecidableEq, Repr

@[legal_model] def art22ViolationKinds : LegalModel (List Art22ViolationKind) :=
  ⟨{ source := ⟨implProvision 22 "1",
       "有下列行为之一的，予以警告，可以处5万元以下罚款，有违法所得的，没收违法所得："⟩
     supporting :=
       [⟨⟨implProvision 22 "1.1", "（一）未经海关同意，进出境运输工具擅自装卸进出境货物、物品或者上下进出境旅客的；"⟩, .relatedProvision, "第1项。"⟩,
        ⟨⟨implProvision 22 "1.2", "（二）未经海关同意，进出境运输工具擅自兼营境内客货运输或者用于进出境运输以外的其他用途的；"⟩, .relatedProvision, "第2项。"⟩,
        ⟨⟨implProvision 22 "1.3", "（三）未按照规定办理海关手续，进出境运输工具擅自改营境内运输的；"⟩, .relatedProvision, "第3项。"⟩,
        ⟨⟨implProvision 22 "1.4", "（四）未按照规定期限向海关传输舱单等电子数据、传输的电子数据不准确或者未按照规定期限保存相关电子数据，影响海关监管的；"⟩, .relatedProvision, "第4项。"⟩,
        ⟨⟨implProvision 22 "1.5", "（五）进境运输工具在进境以后向海关申报以前，出境运输工具在办结海关手续以后出境以前，不按照交通主管部门或者海关指定的路线行进的；"⟩, .relatedProvision, "第5项。"⟩,
        ⟨⟨implProvision 22 "1.6", "（六）载运海关监管货物的船舶、汽车不按照海关指定的路线行进的；"⟩, .relatedProvision, "第6项。"⟩,
        ⟨⟨implProvision 22 "1.7", "（七）进出境船舶和航空器，由于不可抗力被迫在未设立海关的地点停泊、降落或者在境内抛掷、起卸货物、物品，无正当理由不向附近海关报告的；"⟩, .relatedProvision, "第7项。"⟩,
        ⟨⟨implProvision 22 "1.8", "（八）无特殊原因，未将进出境船舶、火车、航空器到达的时间、停留的地点或者更换的时间、地点事先通知海关的；"⟩, .relatedProvision, "第8项。"⟩,
        ⟨⟨implProvision 22 "1.9", "（九）不按照规定接受海关对进出境运输工具、货物、物品进行检查、查验的。"⟩, .relatedProvision, "第9项。"⟩]
     methods := [.literal]
     conclusion := "第22条九项违规行为统一适用警告、可处5万元以下罚款、有违法所得没收违法所得，但不没收涉案货物或运输工具。"
     scopeNote := "构成第7条、第8条走私行为的转依第二章走私罚则处理；本条第(九)项不替代妨害公务等刑事责任。" },
   [.unauthorizedLoadingOrBoarding, .unauthorizedDomesticOperation, .unauthorizedSwitchToDomestic,
    .manifestDataViolation, .offDesignatedRouteCrossBorder, .offDesignatedRouteSupervisedCargo,
    .forceMajeureUnreportedStop, .omittedArrivalOrMoveNotice, .refusalOfInspection]⟩

@[legal_model] def art22ViolationKindTerms : LegalModel.EnumerationMapping art22ViolationKinds where
  entries :=
    [("擅自装卸进出境货物", [.unauthorizedLoadingOrBoarding]),
     ("擅自兼营境内客货运输", [.unauthorizedDomesticOperation]),
     ("擅自改营境内运输", [.unauthorizedSwitchToDomestic]),
     ("传输舱单等电子数据", [.manifestDataViolation]),
     ("办结海关手续以后", [.offDesignatedRouteCrossBorder]),
     ("船舶、汽车不按照", [.offDesignatedRouteSupervisedCargo]),
     ("不可抗力被迫", [.forceMajeureUnreportedStop]),
     ("停留的地点或者更换", [.omittedArrivalOrMoveNotice]),
     ("检查、查验", [.refusalOfInspection])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 第 22 条处罚规则（显式输入 `hasIllegalGains` 忠实体现“有违法所得的，没收违法所得”）。 -/
@[legal_model] def art22SanctionRule :
    LegalModel (Art22ViolationKind → FactStatus → FactStatus → RegulatorySanctionOutcome) :=
  ⟨{ art22ViolationKinds.reading with
     conclusion := "警告必处，5万元以下罚款为裁量，有违法所得方没收违法所得，不没收货物或运输工具，亦不触发暂停6个月业务。"
     scopeNote := "本条第(一)至(九)项均不没收运输工具或涉案货物；无违法所得时不触发没收违法所得。" },
   fun _violation committed hasIllegalGains =>
     { orderCorrection := .negated
       warningIssued := committed
       discretionaryFineAllowed := committed
       maxFineFen := 5_000_000
       confiscateIllegalGainsIfAny := committed.and hasIllegalGains
       confiscateGoodsOrConveyance := .negated
       maySuspendBusinessUpToSixMonths := .negated }⟩

/-- 第 26 条（2022 修订版）三项监管业务企业违规枚举。 -/
@[legal_model, legal_non_action] inductive Art26EnterpriseViolation where
  | taxArrearsOrNonPerformance
  | damagedOrLostSupervisedGoodsNoJustification
  | otherViolationRequiringSuspension
  deriving DecidableEq, Repr

@[legal_model] def art26EnterpriseViolations : LegalModel (List Art26EnterpriseViolation) :=
  ⟨{ source := ⟨implProvision 26 "1",
       "海关准予从事海关监管货物的运输、储存、加工、装配、寄售、展示等业务的企业，有下列情形之一的，责令改正，给予警告，可以暂停其6个月以内从事有关业务："⟩
     supporting :=
       [⟨⟨implProvision 26 "1.1", "（一）拖欠税款或者不履行纳税义务的；"⟩, .relatedProvision, "第1项。"⟩,
        ⟨⟨implProvision 26 "1.2", "（二）损坏或者丢失海关监管货物，不能提供正当理由的；"⟩, .relatedProvision, "第2项。"⟩,
        ⟨⟨implProvision 26 "1.3", "（三）有需要暂停其从事有关业务的其他违法行为的。"⟩, .relatedProvision, "第3项（2022年修订删去原报关企业出让名义项，精简为3项）。"⟩]
     methods := [.literal]
     conclusion := "2022年修订版第26条仅列3项情形，责令改正并给予警告，可暂停6个月以内从事有关业务（不没收货物或运输工具）。"
     scopeNote := "暂停期限上限以精确月数 6 个月建模，不折算日数。" },
   [.taxArrearsOrNonPerformance, .damagedOrLostSupervisedGoodsNoJustification,
    .otherViolationRequiringSuspension]⟩

@[legal_model] def art26EnterpriseViolationTerms :
    LegalModel.EnumerationMapping art26EnterpriseViolations where
  entries :=
    [("拖欠税款或者不履行纳税义务", [.taxArrearsOrNonPerformance]),
     ("损坏或者丢失海关监管货物", [.damagedOrLostSupervisedGoodsNoJustification]),
     ("需要暂停其从事有关业务", [.otherViolationRequiringSuspension])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 第 26 条（2022 修订版）处罚与暂停上限（≤ 6 个月）精确判定。 -/
@[legal_model] def art26SanctionRule :
    LegalModel (Art26EnterpriseViolation → FactStatus → Nat → RegulatorySanctionOutcome × FactStatus) :=
  ⟨{ art26EnterpriseViolations.reading with
     conclusion := "责令改正并警告，可暂停6个月以内从事有关业务；超过6个月之暂停决定超出第26条授权边界。"
     scopeNote := "仅限监管业务企业暂停决定合法性上限检查，不替代第27条撤销注册登记程序。" },
   fun _violation committed proposedSuspensionMonths =>
     let withinSix := if proposedSuspensionMonths ≤ 6 then committed else .negated
     ({ orderCorrection := committed
        warningIssued := committed
        discretionaryFineAllowed := .negated
        maxFineFen := 0
        confiscateIllegalGainsIfAny := .negated
        confiscateGoodsOrConveyance := .negated
        maySuspendBusinessUpToSixMonths := committed },
      withinSix)⟩

theorem art22_art26_vs_art9_confiscation_and_six_month_cap
    (v22 : Art22ViolationKind) (v26 : Art26EnterpriseViolation)
    (cat : Art9SmugglingCategory) (val tax : Nat) :
    (art22SanctionRule.expected v22 .established .negated).confiscateIllegalGainsIfAny = .negated ∧
    (art22SanctionRule.expected v22 .established .established).confiscateIllegalGainsIfAny = .established ∧
    (art22SanctionRule.expected v22 .established .undetermined).confiscateIllegalGainsIfAny = .undetermined ∧
    (art22SanctionRule.expected v22 .established .negated).confiscateGoodsOrConveyance = .negated ∧
    (art22SanctionRule.expected v22 .established .negated).maxFineFen = 5_000_000 ∧
    (art26SanctionRule.expected v26 .established 6).1.confiscateGoodsOrConveyance = .negated ∧
    (art26SanctionRule.expected v26 .established 6).2 = .established ∧
    (art26SanctionRule.expected v26 .established 7).2 = .negated ∧
    (art26SanctionRule.expected v26 .undetermined 6).2 = .undetermined ∧
    (art9Penalty.expected cat .established val tax).mandatoryConfiscation = .established := by
  cases v22 <;> cases v26 <;> cases cat <;> simp [art22SanctionRule, art26SanctionRule, art9Penalty, FactStatus.and]

/-! ## 八、全模块法源条号编译期锚点锁 -/

theorem anchor_locations :
    art7IsSmuggling.provision.article = .ordinary 7 ∧
    art8DeemedSmuggling.provision.article = .ordinary 8 ∧
    art9Penalty.provision.article = .ordinary 9 ∧
    art9ConveyanceAndDeviceRule.provision.article = .ordinary 9 ∧
    art10ConspiracyRule.provision.article = .ordinary 10 ∧
    art11QualificationRule.provision.article = .ordinary 11 ∧
    art15FineWithinStatutoryRange.provision.article = .ordinary 15 ∧
    art22SanctionRule.provision.article = .ordinary 22 ∧
    art26SanctionRule.provision.article = .ordinary 26 := by
  decide

end CnLaw.Semantics.Administrative.CustomsLaw.PenaltyImplementation
