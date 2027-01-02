import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Administrative.HainanFtp.AntiSmuggling
import CnLaw.Semantics.Administrative.HainanFtp.DutyFreeDiscredit
import CnLaw.Semantics.Administrative.HainanFtp.SecondLineCustomsCredit
import CnLaw.Semantics.Administrative.HainanFtp.SanwuVessels
import CnLaw.Semantics.Administrative.CustomsLaw.SupervisionAndLiability
import CnLaw.Semantics.Administrative.CustomsLaw.PenaltyImplementation
import CnLaw.Semantics.Criminal.GeneralProvisions.SmugglingOffences
import CnLaw.Semantics.Administrative.CrossReferenceRenumber.RenumberedCitations

/-!
# 海南自由贸易港离岛免税“套代购”与反走私三级贯通桥接（地方规定 → 海关行政处罚 → 刑法与司法解释）

本模块直接复用仓内已合入主干模块与同批 A1 模块，不新建重复法条覆盖分片：
1. **地方层**：`HainanFtp.{AntiSmuggling, DutyFreeDiscredit, SecondLineCustomsCredit, SanwuVessels}`；
2. **海关行政层**：`CustomsLaw.SupervisionAndLiability`（《海关法》第 82–84 条）与 `CustomsLaw.PenaltyImplementation`（2022 修订《海关行政处罚实施条例》第 7–11 条）；
3. **刑事层**：`Criminal.GeneralProvisions.SmugglingOffences`（《刑法》第 153–156 条＋《法释〔2014〕10号》第 16–23 条）。

阅读与核验导航：
1. **链条 1 · 离岛免税“套代购”无条件转致三级闭环**：他人额度/自身额度牟利再售绝不落入地方第 37 条罚款；未达起刑点且非一年内二次受罚时落入《实施条例》第 9 条裁量并罚；一年内二次走私行政处罚后第三次即使税额为 `0` 分亦触发第 153 条入罪并联动信用失信名单；
2. **链条 2 · 市场收购环节两读分歧与跨层倒挂**：直接向走私人非法收购且达入刑税额进入第 155→153 条；不构成走私且情节一般、货值超过 30 万元时，地方第 37 条读法 B 强制处等额罚款，严格高于海关第 9 条“可以并处”下限（允许不罚）；
3. **链条 3 · 帮助行为（提供便利）四档断崖**：无通谋非走私（地方第 39 条 30 万封顶、不没收货物）→ 有通谋非罪（《海关法》第 84 条必罚 vs 《实施条例》第 10→9 条裁量并罚冲突）→ 有通谋达罪（《刑法》第 156 条共犯）；
4. **链条 4 · “三无”船舶海上走私、信用惩戒与 2025 新《治安管理处罚法》第 136 条封存冲突接口**：纯治安处罚（无犯罪、无海关走私处罚）被地方失信名单公开公示 3 年之跨法冲突接口。

模型边界：不替代个案货值计价基准、走私主观故意及管辖分工之事实认定；涉及新《治安管理处罚法》第 136 条封存规则仅在本模块以显式三值接口锚定，避免跨在审分支耦合导入。
-/

namespace CnLaw.Semantics.Administrative.HainanFtp.AntiSmugglingThreeTierBridge

open CnLaw CnLaw.LawSource CnLaw.Organization
open CnLaw.Semantics.Administrative.HainanFtp.AntiSmuggling
open CnLaw.Semantics.Administrative.HainanFtp.DutyFreeDiscredit
open CnLaw.Semantics.Administrative.HainanFtp.SecondLineCustomsCredit
open CnLaw.Semantics.Administrative.HainanFtp.SanwuVessels
open CnLaw.Semantics.Administrative.CustomsLaw.SupervisionAndLiability
open CnLaw.Semantics.Administrative.CustomsLaw.PenaltyImplementation
open CnLaw.Semantics.Criminal.GeneralProvisions.SmugglingOffences
open CnLaw.Semantics.CrossReferenceRenumber

/-! ## 一、链条 1：离岛免税“套代购”无条件转致三级闭环 -/

/-- 套代购三级贯通处置结果标签。 -/
@[legal_auxiliary "离岛免税套代购三级贯通处置结果标签（非制定法独立枚举）"]
inductive ThreeTierResaleOutcome where
  | notApplicableNonProfit
  | localAntiSmugglingFine
  | customsNonSmugglingOrNoPenalty
  | customsAdminPenaltyDiscretionaryFine
  | criminalArt153Prosecution
  | undeterminedOutcome
  deriving DecidableEq, Repr

/-- 离岛免税再销售三级贯通路由模型：
1. 非以牟利为目的（`forProfit = false`）明确不适用第 15 条第 2 款 → `.notApplicableNonProfit`；关键事实待查 → `.undeterminedOutcome`；
2. 利用他人/自身额度套代购（第 15 条第 2 款第 1、2 项）依第 36 条**无条件转致海关→刑法**，绝不进入地方第 37 条；
3. 进入海关→刑法轨道后，经 `evaluateArt153NaturalPerson` 检验（含 10 万元/30 万元加重/一年内二次行政处罚零税额入罪）；
   仅在走私前提明确成立（`crimFacts.smugglingOrdinaryGoodsCommitted = .established`）且未达第 153 条入罪线时输出 `.customsAdminPenaltyDiscretionaryFine`；
   若走私行为前提被否定，输出 `.customsNonSmugglingOrNoPenalty`。 -/
@[legal_model] def resaleThreeTierRoute :
    LegalModel (Bool → Option Bool → DutyFreeResaleMode → Art153NaturalPersonFacts → ThreeTierResaleOutcome) :=
  ⟨{ source := ⟨⟨.pending "hainan_ftp_anti_smuggling_2025" "海南自由贸易港反走私条例（试行）",
       "2025-12-18", .ordinary 36, "1"⟩,
       "违反本条例第十四条，第十五条第二款第一项、第二项，第十九条规定的，依照《中华人民共和国海关法》等法律、行政法规的规定处理。"⟩
     supporting :=
       [⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.ordinary 153) "1.1"
          "（一）走私货物、物品偷逃应缴税额较大或者一年内曾因走私被给予二次行政处罚后又走私的，处三年以下有期徒刑或者拘役，并处偷逃应缴税额一倍以上五倍以下罚金。",
         .relatedProvision, "衔接刑法第153条第1款第1项普通货物物品走私入罪与二次受罚后又走私。"⟩]
     methods := [.systematic]
     conclusion := "利用他人或自身额度套代购无条件绕开地方行政罚款，直转海关行政处罚或刑法第153条追诉；非牟利独立返 `.notApplicableNonProfit`，非走私海关违规独立返 `.customsNonSmugglingOrNoPenalty`；一年内两次走私行政处罚后第三次零税额亦入罪。"
     scopeNote := "仅在市场收购环节明确不构成走私时才进入地方第37条行政罚款。" },
   fun forProfit constitutesSmuggling mode crimFacts =>
     if !forProfit then .notApplicableNonProfit
     else match classifyOffshoreResaleModel.expected true constitutesSmuggling mode with
     | none => .undeterminedOutcome
     | some .localAdministrativeSanction => .localAntiSmugglingFine
     | some .customsOrCriminalLaw =>
         match crimFacts.smugglingOrdinaryGoodsCommitted with
         | .negated => .customsNonSmugglingOrNoPenalty
         | .undetermined => .undeterminedOutcome
         | .established =>
             match (evaluateArt153NaturalPerson.expected crimFacts).1 with
             | .established => .criminalArt153Prosecution
             | .negated => .customsAdminPenaltyDiscretionaryFine
             | .undetermined => .undeterminedOutcome⟩

theorem quota_resale_never_local_and_repeat_zero_tax_criminalizes
    (s : Option Bool) (tax : Nat) (hBelow : tax < 10_000_000) :
    -- 1. 非牟利明确不适用第 15 条第 2 款，绝不与待查混淆
    resaleThreeTierRoute.expected false s .organizedQuotaResale
      ⟨.established, tax, [], none⟩ = .notApplicableNonProfit ∧
    -- 2. 利用他人/自身额度套代购无条件转致海关→刑法，绝不落入地方罚款
    resaleThreeTierRoute.expected true s .organizedQuotaResale
      ⟨.established, tax, [], none⟩ = .customsAdminPenaltyDiscretionaryFine ∧
    resaleThreeTierRoute.expected true s .selfQuotaResale
      ⟨.established, tax, [], none⟩ = .customsAdminPenaltyDiscretionaryFine ∧
    -- 3. 走私前提被否定时不误落入《实施条例》第 9 条走私行政并罚
    resaleThreeTierRoute.expected true s .organizedQuotaResale
      ⟨.negated, 0, [], none⟩ = .customsNonSmugglingOrNoPenalty ∧
    -- 4. 一年内二次走私行政处罚后再次套代购，即使偷逃税额为 0 分亦直接触发第 153 条入罪
    resaleThreeTierRoute.expected true s .organizedQuotaResale
      ⟨.established, 0, [], some ⟨2, false, 10, 50, 375, 100, true⟩⟩ = .criminalArt153Prosecution ∧
    -- 5. 同步触发免税失信名单与二线口岸个人重点关注名单
    art3Listed ⟨.naturalPerson, true, 2, false, false⟩ = true ∧
    classifyIndividualCredit true = .keyAttention ∧
    -- 6. 关键事实待查时保持未定，不坍缩为非罪或地方罚款
    resaleThreeTierRoute.expected true none .marketAcquisitionResale
      ⟨.established, 0, [], none⟩ = .undeterminedOutcome ∧
    resaleThreeTierRoute.expected true s .organizedQuotaResale
      ⟨.undetermined, 0, [], none⟩ = .undeterminedOutcome := by
  have h1 : ¬ 250_000_000 ≤ tax := by omega
  have h2 : ¬ 50_000_000 ≤ tax := by omega
  have h3 : ¬ 10_000_000 ≤ tax := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide, ?_⟩
  · simp [resaleThreeTierRoute]
  · simp [resaleThreeTierRoute, classifyOffshoreResaleModel, classifyOffshoreResale?,
      evaluateArt153NaturalPerson, h1, h2, h3]
  · simp [resaleThreeTierRoute, classifyOffshoreResaleModel, classifyOffshoreResale?,
      evaluateArt153NaturalPerson, h1, h2, h3]
  · simp [resaleThreeTierRoute, classifyOffshoreResaleModel, classifyOffshoreResale?]
  · simp [resaleThreeTierRoute, classifyOffshoreResaleModel, classifyOffshoreResale?,
      evaluateArt153NaturalPerson, qualifiesArt17RepeatSmuggling]
  · simp [resaleThreeTierRoute, classifyOffshoreResaleModel, classifyOffshoreResale?]

/-! ## 二、链条 2：市场收购两读分歧（30 万元断崖）vs 直接收购入刑与跨层倒挂 -/

/-- 市场收购环节“地方非走私强制等额罚款（读法 B）vs 海关走私裁量并罚”跨层级倒挂定理：
当货值为 `30_000_001` 分（30 万元 + 1 分）、情节一般时：
1. 若属市场收购但不构成走私（地方第 37 条读法 B），强制处 `30_000_001` 分等额罚款＋停业整顿（`discretionary = false`）；
2. 若升格构成海关走私行为（《实施条例》第 8 条第 1 项→第 9 条第 3 项，偷逃税款未达入刑线），罚款为裁量性“可以并处”（`mandatoryFine = .negated`，允许 0 元罚款）；
3. 若直接向走私人非法收购且达入刑税额，脱离地方第 37 条进入《刑法》第 155→153 条入罪。 -/
@[legal_model] def marketAcquisitionThreeTierCompare :
    LegalModel (ThresholdReading → Nat → Nat → Option FineDisposition × CustomsSmugglingPenaltyOutcome × (FactStatus × Option SmugglingOffenceCharge)) :=
  ⟨{ source := ⟨⟨.pending "hainan_ftp_anti_smuggling_2025" "海南自由贸易港反走私条例（试行）",
       "2025-12-18", .ordinary 37, "1"⟩,
       "违反本条例第十五条第二款第三项规定，在市场流通环节收购、倒卖离岛免税商品，构成走私的，依照《中华人民共和国海关法》等法律、行政法规的规定处理；不构成走私的，由公安机关、市场监督管理等部门和单位按照各自职责分工，没收收购倒卖的离岛免税商品、违法所得和专门用于违法活动的运输工具、设备，可以处三千元以上三万元以下罚款；情节严重的，处三万元以上三十万元以下罚款，货值金额超过三十万元的，处货值金额等额罚款，并责令违法经营者停业整顿。"⟩
     supporting :=
       [⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.ordinary 155) "1.1"
          "（一）直接向走私人非法收购国家禁止进口物品的，或者直接向走私人非法收购走私进口的其他货物、物品，数额较大的；",
         .relatedProvision, "直接向走私人非法收购达法定门槛按刑法第155条论处。"⟩]
     methods := [.systematic]
     conclusion := "并置呈现地方第37条读法B高货值强制等额罚款与海关第9条裁量并罚之间的刚性倒挂，以及达入刑线转入刑法第155条之边界。"
     scopeNote := "地方第37条“货值金额”计价基准仍待外部核定；刑事入罪门槛 `10_000_000` 分（10万元）仅限自然人走私普通货物物品标准（单位标准为 20 万元）；不替代第155条主观故意认定。" },
   fun reading goodsValueFen evadedTaxFen =>
     let localNonSmuggling := computeSmugglingNonCriminalFineModel.expected reading (some false) (some false) goodsValueFen
     let customsSmuggling := CustomsLaw.PenaltyImplementation.art9Penalty.expected .dutiableTaxOnly .established goodsValueFen evadedTaxFen
     let crimIndirect := evaluateArt155IndirectSmuggling.expected
       ⟨.directIllegalPurchaseFromSmuggler, .restrictedOrOtherSmuggledCargo, .art153OrdinaryGoods,
        .established, .established, decide (10_000_000 ≤ evadedTaxFen), .established⟩
     (localNonSmuggling, customsSmuggling, crimIndirect)⟩

theorem market_readingB_cliff_inverts_customs_discretion :
    let cmpB := marketAcquisitionThreeTierCompare.expected .standaloneThreshold 30_000_001 5_000_000
    let cmpA := marketAcquisitionThreeTierCompare.expected .requiresSerious 30_000_001 5_000_000
    let cmpCrim := marketAcquisitionThreeTierCompare.expected .standaloneThreshold 50_000_000 10_000_000
    -- 读法 B 情节一般跨 30 万元强制等额罚 30_000_001 分＋停业整顿
    cmpB.1 = some ⟨30_000_001, 30_000_001, false, true, true, true⟩ ∧
    -- 读法 A 情节一般仍保持裁量 3 千至 3 万元
    cmpA.1 = some ⟨300_000, 3_000_000, true, true, true, false⟩ ∧
    -- 同案进入海关第 9 条非罪走私时反而为裁量并处（mandatoryFine = .negated）
    cmpB.2.1.mandatoryFine = .negated ∧
    cmpB.2.1.discretionaryFineAllowed = .established ∧
    -- 偷逃税额达 10 万元直接向走私人非法收购升格进入刑法第 155→153 条
    cmpB.2.2 = (.negated, none) ∧
    cmpCrim.2.2 = (.established, some .art153OrdinaryGoods) := by
  decide

/-! ## 三、链条 3：帮助行为（提供便利）四档断崖与上位/下位/刑事衔接 -/

/-- 帮助行为三级贯通四档断崖对比结构。 -/
@[legal_auxiliary "提供便利帮助行为三级贯通四档对比结果结构"]
structure FacilitatorFourTierSummary where
  localMaxFineFen : Nat
  localConfiscatesGoodsAndTools : Bool
  customsUpperMandatoryFine : FactStatus
  customsLowerMandatoryFine : FactStatus
  criminalArt156Status : FactStatus
  criminalArt156Charge : Option SmugglingOffenceCharge
  deriving DecidableEq, Repr

/-- 帮助行为三级贯通模型：桥接地方第 39 条、上位《海关法》第 84 条、下位《实施条例》第 10→9 条与《刑法》第 156 条。 -/
@[legal_model] def facilitatorFourTierBridge :
    LegalModel (FactStatus → FactStatus → Nat → FacilitatorFourTierSummary) :=
  ⟨{ source := ⟨⟨.pending "hainan_ftp_anti_smuggling_2025" "海南自由贸易港反走私条例（试行）",
       "2025-12-18", .ordinary 39, "1"⟩,
       "违反本条例第十八条规定，知道或者应当知道他人走私违法行为、经营无合法来源证明进口货物行为，仍为其提供便利，构成走私的，依照《中华人民共和国海关法》等法律、行政法规的规定处理；不构成走私的，由公安机关、市场监督管理、邮政管理、烟草专卖等部门和单位按照各自职责分工责令停止违法行为，没收违法所得，可以处三千元以上三万元以下罚款；情节严重的，处三万元以上三十万元以下罚款，并责令停业整顿。"⟩
     supporting :=
       [⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.ordinary 156) "1"
          "与走私罪犯通谋，为其提供贷款、资金、帐号、发票、证明，或者为其提供运输、保管、邮寄或者其他方便的，以走私罪的共犯论处。",
         .relatedProvision, "衔接刑法第156条通谋共犯门槛。"⟩]
     methods := [.systematic]
     conclusion := "完整刻画帮助行为从地方30万元封顶（不没收货物）到非罪通谋上位必罚/下位裁量冲突，再到刑法第156条共犯的四档断崖。"
     scopeNote := "仅对比无通谋非罪地方顶档、有通谋非罪上下位冲突与正犯成罪下之第156条共犯门槛。" },
   fun principalCrime conspired evadedTaxFen =>
     let loc := facilitatorFineModel.expected (some false) true (some true)
     let upper := smugglingFacilitationRule.expected ⟨.negated, .negated, conspired, principalCrime⟩
     let lower := art10ConspiracyRule.expected ⟨.negated, conspired, principalCrime, .dutiableTaxOnly, 0, evadedTaxFen⟩
     let crim := evaluateArt156SmugglingAccomplice.expected
       ⟨.transportStorageMailingOrOtherConvenience, .art153OrdinaryGoods, principalCrime, conspired, .established⟩
     { localMaxFineFen := match loc with | some d => d.maxFineFen | none => 0
       localConfiscatesGoodsAndTools := match loc with | some d => d.confiscateGoodsAndTools | none => false
       customsUpperMandatoryFine := upper.mandatoryFine
       customsLowerMandatoryFine := lower.mandatoryFine
       criminalArt156Status := crim.1
       criminalArt156Charge := crim.2 }⟩

theorem facilitator_four_tier_cliff_and_conspiracy_gate :
    let nonCrimConsp := facilitatorFourTierBridge.expected .negated .established 5_000_000
    let crimConsp := facilitatorFourTierBridge.expected .established .established 10_000_000
    let crimNoConsp := facilitatorFourTierBridge.expected .established .negated 10_000_000
    let pendingConsp := facilitatorFourTierBridge.expected .established .undetermined 10_000_000
    -- 1. 地方不构成走私情节严重封顶 30 万元，且不没收货物与专门工具
    nonCrimConsp.localMaxFineFen = 30_000_000 ∧
    nonCrimConsp.localConfiscatesGoodsAndTools = false ∧
    -- 2. 有通谋但非罪：上位《海关法》第84条必罚 vs 下位《实施条例》第10→9条裁量冲突
    nonCrimConsp.customsUpperMandatoryFine = .established ∧
    nonCrimConsp.customsLowerMandatoryFine = .negated ∧
    -- 3. 正犯达罪：有通谋构成第156条共犯，无通谋严格排除第156条，通谋待查保持待定
    crimConsp.criminalArt156Status = .established ∧
    crimConsp.criminalArt156Charge = some .art153OrdinaryGoods ∧
    crimNoConsp.criminalArt156Status = .negated ∧
    crimNoConsp.criminalArt156Charge = none ∧
    pendingConsp.criminalArt156Status = .undetermined := by
  decide

/-! ## 四、链条 4：“三无”船舶海上非设关地走私与信用惩戒/治安封存冲突接口 -/

/-- “三无”船舶与海上非设关地走私联动以及 2025 新《治安管理处罚法》第 136 条封存冲突接口。
注：为避免跨在审分支耦合，仅在本模块以集中版别家族 `.fromFamily securityFamily .v2025 136 "1"` 引用第 136 条封存原则，
对接 `DutyFreeDiscredit.art3Listed` 与 `publicityPeriod`（3 年）。
`purePublicSecurityOnly` 取三值 `FactStatus`：`.established` 表确系纯治安处罚、`.negated` 表确非纯治安处罚（如海关走私行政处罚）、`.undetermined` 表来源性质待查。 -/
@[legal_model] def publicSecurityOnlySealingConflictInterface :
    LegalModel (Art3Input → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily securityFamily .v2025 136 "1"
       "违反治安管理的记录应当予以封存，不得向任何单位和个人提供或者公开，但有关国家机关为办案需要或者有关单位根据国家规定进行查询的除外。依法进行查询的单位，应当对被封存的违法记录的情况予以保密。"
     supporting :=
       [⟨⟨⟨.pending "hainan_ftp_duty_free_discredit_2022" "海南自由贸易港免税购物失信惩戒若干规定",
          "2022-09-01", .ordinary 5, "2"⟩,
          "严重失信主体名单公示期为三年。"⟩,
         .relatedProvision, "对接海南免税购物失信名单三年公开公示规则（DutyFreeDiscredit.publicityPeriod）。"⟩]
     methods := [.systematic]
     conclusion := "仅因违反治安管理受罚（无犯罪处罚、无海关走私处罚）却被纳入地方失信名单面向社会公开公示三年时，与新《治安管理处罚法》第136条记录封存禁止公开原则形成规范冲突接口（但书所涉国家机关办案需要与单位依国家规定查询除外）；来源性质待查时保持 `.undetermined`。"
     scopeNote := "仅判断是否存在“纯治安处罚记录被公开公示”的跨法冲突接口；不折算3年为固定日数。" },
   fun discreditInput purePublicSecurityOnly =>
     if !art3Listed discreditInput || discreditInput.criminalPunishmentOrExemption then
       .negated
     else
       purePublicSecurityOnly⟩

theorem sanwu_maritime_and_sealing_conflict_interface :
    -- 1. 三无船舶（三无且水上作业）触发定义，非法制造另触发第 9 条没收船舶
    art2SanwuVesselDefinition.expected ⟨true, true, false, false, false⟩ = .established ∧
    (SanwuVessels.art9Penalty.expected ⟨true, true, true⟩).confiscateVessel = true ∧
    -- 2. 三无船舶在内海无合法证明运销国家限制进出口货物/物品（数额较大）触发第 155 条第 2 项→第 153 条
    --    （对照行政层《海关法》第 83 条第 2 项/《实施条例》第 8 条第 2 项涵盖应税“货物”不含“物品”）
    evaluateArt155IndirectSmuggling.expected
      ⟨.inlandTerritorialWaterBoundaryTransportTrade, .restrictedOrOtherSmuggledCargo,
       .art153OrdinaryGoods, .established, .established, true, .established⟩ =
      (.established, some .art153OrdinaryGoods) ∧
    -- 3. 2 年内 3 次用于走私触发《实施条例》第 9 条第 2 款强制没收运输工具
    (art9ConveyanceAndDeviceRule.expected ⟨.negated, 3, .negated, .negated⟩).confiscateConveyanceOrCoverGoods = .established ∧
    -- 4. 免税失信公示期保持法定 3 年单位（PeriodSpec.years 3）
    publicityPeriod = .years 3 ∧
    -- 5. 纯治安处罚记录被列入失信名单公开公示触发第 136 条冲突接口；确非纯治安、刑事犯罪或未列入时否定；来源性质待查且已列入时保持未定
    publicSecurityOnlySealingConflictInterface.expected ⟨.naturalPerson, false, 2, false, false⟩ .established = .established ∧
    publicSecurityOnlySealingConflictInterface.expected ⟨.naturalPerson, false, 2, false, false⟩ .negated = .negated ∧
    publicSecurityOnlySealingConflictInterface.expected ⟨.naturalPerson, true, 2, false, false⟩ .established = .negated ∧
    publicSecurityOnlySealingConflictInterface.expected ⟨.naturalPerson, false, 1, false, false⟩ .established = .negated ∧
    publicSecurityOnlySealingConflictInterface.expected ⟨.naturalPerson, false, 2, false, false⟩ .undetermined = .undetermined := by
  decide

/-! ## 五、编译期法源条号锚点锁 -/

theorem anchor_locations :
    resaleThreeTierRoute.provision.article = .ordinary 36 ∧
    (resaleThreeTierRoute.supporting.map (fun s => s.provision.article)) = [.ordinary 153] ∧
    marketAcquisitionThreeTierCompare.provision.article = .ordinary 37 ∧
    (marketAcquisitionThreeTierCompare.supporting.map (fun s => s.provision.article)) = [.ordinary 155] ∧
    facilitatorFourTierBridge.provision.article = .ordinary 39 ∧
    (facilitatorFourTierBridge.supporting.map (fun s => s.provision.article)) = [.ordinary 156] ∧
    publicSecurityOnlySealingConflictInterface.provision.article = .ordinary 136 ∧
    (publicSecurityOnlySealingConflictInterface.supporting.map (fun s => s.provision.article)) = [.ordinary 5] := by
  decide

end CnLaw.Semantics.Administrative.HainanFtp.AntiSmugglingThreeTierBridge
