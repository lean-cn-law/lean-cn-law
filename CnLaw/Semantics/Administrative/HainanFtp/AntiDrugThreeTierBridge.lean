import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Administrative.HainanFtp.AntiDrug
import CnLaw.Semantics.Administrative.HainanFtp.SanwuVessels
import CnLaw.Semantics.Administrative.DrugControl.Definitions
import CnLaw.Semantics.Administrative.DrugControl.Precursors
import CnLaw.Semantics.Administrative.DrugControl.Treatment
import CnLaw.Semantics.Criminal.GeneralProvisions.NarcoticsOffences

/-!
# 海南自由贸易港封关非设关地禁毒三级贯通桥接（地方规定 → 禁毒行政法 → 刑法与司法解释）

本模块直接复用仓内已合入主干模块，不新建重复法条覆盖分片：
1. **地方层**：`HainanFtp.AntiDrug`（第 21、25–27、44、47–48、53 条）与 `HainanFtp.SanwuVessels`（第 2、9 条）；
2. **禁毒行政层**：`DrugControl.Definitions`（第 2 条毒品定义与合法使用）、`DrugControl.Precursors`（《禁毒法》第 21 条易制毒化学品与麻精药品许可制度）与 `DrugControl.Treatment`（《禁毒法》第 33 条社区戒毒 3 年固定期限）；
3. **刑事层**：`Criminal.GeneralProvisions.NarcoticsOffences`（《刑法》第 347、348、350、357 条及《法释〔2016〕8号》）。

阅读与核验导航：
1. **链条 1 · 非设关地/对外开放口岸/“二线口岸”/海上查缉权责矩阵 × 第 347 条 1 毫克走私、贩卖、运输、制造入罪 vs 第 348 条持有门槛鸿沟**（真实调用 `evalArt347UniversalLiability` 与 `evalArt348Disposition`，依第 357 条隔离省级临时监控物质，普通非列管物品独立返 `.noAntiDrugViolation`）；
2. **链条 2 · 物流企业行政罚则（海南第 53 条）与“三无”船舶非设关地涉毒双轨分流**（主观明知采用 `FactStatus`，`.undetermined` 严格保持待查）；
3. **链条 3 · 易制毒化学品三级闭环**（海南第 25 条跨境许可 × 《禁毒法》第 21 条 `Precursors.regimes` × 《刑法》第 350 条第 1 款四阶克重与第 2 款三值明知制毒优先跳转第 347 条共犯）；
4. **链条 4 · 非罪涉毒 3 年期行政处置边界**（显式分离 `rehabTermMonths` 决定期限与 `monthsSinceRelease` 解除后已满月数，外层传导 `released` 三值状态，严格按 36 个日历月域计量）。

模型边界：不替代个案毒品鉴定、纯度测定及主观明知证据认定；省级临时监控清单物质在尚未被国家规定管制为毒品前不适用《刑法》第 347 条。
-/

namespace CnLaw.Semantics.Administrative.HainanFtp.AntiDrugThreeTierBridge

open CnLaw CnLaw.LawSource CnLaw.Organization
open CnLaw.Semantics.Administrative.HainanFtp.AntiDrug
open CnLaw.Semantics.Administrative.HainanFtp.SanwuVessels
open CnLaw.Semantics.DrugControlDefinitions
open CnLaw.Semantics.DrugControl.Precursors
open CnLaw.Semantics.DrugControl.Treatment
open CnLaw.Semantics.Criminal.GeneralProvisions.NarcoticsOffences

/-! ## 一、链条 1：查缉权责矩阵 × 第 347 条 1 毫克入罪 vs 第 348 条持有门槛鸿沟与临时列管隔离 -/

/-- 查缉现场涉毒物质处置轨道标签。 -/
@[legal_auxiliary "海南封关涉毒查缉三级贯通处置轨道标签（非制定法独立枚举）"]
inductive AntiDrugThreeTierRoute where
  | noAntiDrugViolation
  | localTempControlAdminOnly
  | administrativePossessionOrControl
  | criminalArt347Referral
  | criminalArt348PossessionReferral
  | undeterminedRoute
  deriving DecidableEq, Repr

/-- 非设关地/口岸/“二线口岸”/海上涉毒物质三级贯通分流模型：
返回 `(agencyAuthorizedAtVenue, route)`：
1. 第一分量直接由 `inspectionAgencyAuthorized venue agency` 核验查缉机关在该场所的法定职权；
2. 非国家列管且非省级临时监控之普通物品直接返回 `.noAntiDrugViolation`；
3. 国家尚未规定管制而符合省级临时监控清单要件时严格隔离于 `.localTempControlAdminOnly`，依据为《刑法》第 357 条第 1 款“国家规定管制的”；
4. 国家规定管制毒品且确证走私/贩卖/运输/制造时，直接调用 `evalArt347UniversalLiability`（1 毫克即触发 `.criminalArt347Referral`）；
5. 排除走私贩运制造意图而仅单纯持有时，直接调用 `evalArt348Disposition`（以海洛因为例 10 克入 `.criminalArt348PossessionReferral`，亚门槛回流 `.administrativePossessionOrControl`）；
6. 关键状态待查时保持 `.undeterminedRoute`。 -/
@[legal_model] def venueAndSubstanceThreeTierRoute :
    LegalModel (InspectionVenue → InspectionAgency → FactStatus → FactStatus → FactStatus → Nat → Bool × AntiDrugThreeTierRoute) :=
  ⟨{ source := ⟨⟨.pending "hainan_ftp_anti_drug_2026" "海南自由贸易港禁毒条例",
       "2026-03-01", .ordinary 21, "1"⟩,
       "对国家尚未规定管制、具有成瘾性且易被滥用的或者可能用于制造毒品的物质，由省人民政府公安机关会同卫生健康、药品监督管理、应急管理等部门以及专家进行风险评估，编制临时监控清单，加强流向监控和预警，防止其流向涉毒渠道。"⟩
     supporting :=
       [⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.ordinary 347) "1"
          "走私、贩卖、运输、制造毒品，无论数量多少，都应当追究刑事责任，予以刑事处罚。",
         .relatedProvision, "衔接刑法第347条第1款零起点（1毫克即入罪）追责规则。"⟩,
        ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.ordinary 348) "1"
          "非法持有鸦片一千克以上、海洛因或者甲基苯丙胺五十克以上或者其他毒品数量大的，处七年以上有期徒刑或者无期徒刑，并处罚金；非法持有鸦片二百克以上不满一千克、海洛因或者甲基苯丙胺十克以上不满五十克或者其他毒品数量较大的，处三年以下有期徒刑、拘役或者管制，并处罚金；情节严重的，处三年以上七年以下有期徒刑，并处罚金。",
         .relatedProvision, "衔接刑法第348条非法持有毒品罪起刑门槛（海洛因10克）。"⟩,
        ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.ordinary 357) "1"
          "本法所称的毒品，是指鸦片、海洛因、甲基苯丙胺（冰毒）、吗啡、大麻、可卡因以及国家规定管制的其他能够使人形成瘾癖的麻醉药品和精神药品。",
         .relatedProvision, "省级临时监控物质在未被国家规定管制前不属于刑法第357条第1款之毒品。"⟩]
     methods := [.systematic]
     conclusion := "同步核验场所查缉权限与实体分流：普通非列管非临时监控物无涉毒违法；临时监控物质依刑法第357条隔离于第347条之外；国家管制毒品走私贩运制造1毫克即调用evalArt347UniversalLiability移送，单纯持有调用evalArt348Disposition。"
     scopeNote := "本函数以海洛因克重档位作亚门槛与第348条入罪门槛对比，其他毒种折算复用 `NarcoticsOffences.portfolioEquivalentUnits`；`heroinMg = 0` 表示已核定不含毒品。" },
   fun venue agency stateControlled addictiveOrPrecursor coreConductEstablished heroinMg =>
     let auth := inspectionAgencyAuthorized venue agency
     let portfolio : MultiDrugPortfolio := ⟨[⟨.heroin, heroinMg, true⟩], []⟩
     let route :=
       match stateControlled with
       | .undetermined => .undeterminedRoute
       | .negated =>
           match tempControlEligibleModel.expected .negated addictiveOrPrecursor with
           | .established => .localTempControlAdminOnly
           | .negated => .noAntiDrugViolation
           | .undetermined => .undeterminedRoute
       | .established =>
           match coreConductEstablished with
           | .undetermined => .undeterminedRoute
           | .established =>
               let art347 := evalArt347UniversalLiability
                 ⟨.smuggling, .established, portfolio,
                  ⟨.negated, none, .negated, .negated, 0, 0, .negated, .negated, .negated⟩,
                  none, false, false, false, false⟩
               match art347 with
               | .established => .criminalArt347Referral
               | .negated => .administrativePossessionOrControl
               | .undetermined => .undeterminedRoute
           | .negated =>
               let art348 := (evalArt348Disposition
                 ⟨.established, .established, portfolio, none⟩).criminalLiability
               match art348 with
               | .established => .criminalArt348PossessionReferral
               | .negated => .administrativePossessionOrControl
               | .undetermined => .undeterminedRoute
     (auth, route)⟩

theorem non_customs_one_mg_gap_and_temp_control_isolation :
    -- 1. 查缉权限矩阵真耦合：非设关地属公安（非海关），开放口岸与二线口岸属海关，海上属海警
    venueAndSubstanceThreeTierRoute.expected .nonCustomsArea .publicSecurity .established .established .established 1 =
      (true, .criminalArt347Referral) ∧
    venueAndSubstanceThreeTierRoute.expected .nonCustomsArea .customs .established .established .established 1 =
      (false, .criminalArt347Referral) ∧
    venueAndSubstanceThreeTierRoute.expected .openPort .customs .established .established .established 1 =
      (true, .criminalArt347Referral) ∧
    venueAndSubstanceThreeTierRoute.expected .secondLinePort .customs .established .established .established 1 =
      (true, .criminalArt347Referral) ∧
    venueAndSubstanceThreeTierRoute.expected .seaArea .coastGuard .established .established .established 1 =
      (true, .criminalArt347Referral) ∧
    -- 2. 第 347 条 1 毫克走私入罪 vs 第 348 条 9999 毫克/10000 毫克持有临界鸿沟
    venueAndSubstanceThreeTierRoute.expected .nonCustomsArea .publicSecurity .established .established .established 0 =
      (true, .administrativePossessionOrControl) ∧
    venueAndSubstanceThreeTierRoute.expected .nonCustomsArea .publicSecurity .established .established .negated 9_999 =
      (true, .administrativePossessionOrControl) ∧
    venueAndSubstanceThreeTierRoute.expected .nonCustomsArea .publicSecurity .established .established .negated 10_000 =
      (true, .criminalArt348PossessionReferral) ∧
    -- 3. 省级临时监控物质隔离在地方行政轨道；既非国家管制亦非临时监控的普通物品返 .noAntiDrugViolation
    venueAndSubstanceThreeTierRoute.expected .nonCustomsArea .publicSecurity .negated .established .established 50_000 =
      (true, .localTempControlAdminOnly) ∧
    venueAndSubstanceThreeTierRoute.expected .nonCustomsArea .publicSecurity .negated .negated .established 50_000 =
      (true, .noAntiDrugViolation) ∧
    venueAndSubstanceThreeTierRoute.expected .nonCustomsArea .publicSecurity .negated .undetermined .established 50_000 =
      (true, .undeterminedRoute) ∧
    -- 4. 待查状态严格保持未定
    venueAndSubstanceThreeTierRoute.expected .nonCustomsArea .publicSecurity .undetermined .established .established 100 =
      (true, .undeterminedRoute) ∧
    venueAndSubstanceThreeTierRoute.expected .nonCustomsArea .publicSecurity .established .established .undetermined 100 =
      (true, .undeterminedRoute) := by
  decide

/-! ## 二、链条 2：物流企业（第 53 条）与“三无”船舶涉毒双轨分流 -/

/-- 物流企业或“三无”船舶涉毒双轨分流输出。 -/
@[legal_auxiliary "物流企业与三无船舶涉毒双轨分流结果标签"]
inductive CarrierDrugReferralOutcome where
  | localAdminSanctionOnly
  | criminalArt347AccompliceOrSmugglingReferral
  | undeterminedMensRea
  deriving DecidableEq, Repr

/-- 物流企业或“三无”船舶承运人涉毒分流模型：
前提：涉案行为已触发相应监管违章检查，且涉案物经鉴定属国家规定管制毒品；`drugMg = 0` 表示已核定不含毒品。
主观明知涉毒（`knowingNarcotics`）使用三值 `FactStatus`：
- `.established`（明知仍协助走私/运输）且毒品 ≥ 1 毫克 → 进入《刑法》第 347 条涉刑移送；
- `.negated`（仅违背安全核验义务，无通谋明知）→ 留置地方行政罚则（海南第 53 条或《“三无”船舶规定》）；
- `.undetermined`（明知待查）→ 严格保留 `.undeterminedMensRea`，不静默坍缩。 -/
@[legal_model] def carrierNarcoticsDualTrack :
    LegalModel (FactStatus → Nat → CarrierDrugReferralOutcome) :=
  ⟨{ source := ⟨⟨.pending "hainan_ftp_anti_drug_2026" "海南自由贸易港禁毒条例",
       "2026-03-01", .ordinary 53, "1"⟩,
       "物流企业违反本条例规定，未建立并落实禁毒安全保障制度的，由公安机关责令改正，给予警告，处五万元以上二十万元以下罚款；导致发生涉毒案件的，处二十万元以上五十万元以下罚款，并可以责令停业整顿。"⟩
     supporting :=
       [⟨⟨⟨.pending "hainan_ftp_sanwu_vessels_2023" "海南自由贸易港“三无”船舶综合治理规定",
          "2023-12-01", .ordinary 2, "1"⟩,
          "本规定所称“三无”船舶，是指具有无船名船号、无船舶证书、无船籍港等情形，在水上航行、停泊、作业的各类机动、非机动船舶以及其他按照船舶管理的水上移动或漂浮设施、装置。"⟩,
         .relatedProvision, "衔接非设关地“三无”船舶监管定义。"⟩,
        ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.ordinary 347) "1"
          "走私、贩卖、运输、制造毒品，无论数量多少，都应当追究刑事责任，予以刑事处罚。",
         .relatedProvision, "明知系毒品仍协助走私运输即进入刑法第347条涉刑移送。"⟩]
     methods := [.systematic]
     conclusion := "物流企业与“三无”船舶主体缺乏通谋明知时适用地方行政罚则，明知涉毒仍协助走私运输即进入第347条涉刑移送，明知待查严格保留待定。"
     scopeNote := "第53条细化罚则复用 `AntiDrug.logisticsPenalty? .logistics`；“三无”船舶定义复用 `SanwuVessels.art2SanwuVesselDefinition`；`drugMg = 0` 表示已核定无毒品。" },
   fun knowingNarcotics drugMg =>
     match knowingNarcotics with
     | .undetermined => .undeterminedMensRea
     | .negated => .localAdminSanctionOnly
     | .established =>
         if 1 ≤ drugMg then .criminalArt347AccompliceOrSmugglingReferral
         else .localAdminSanctionOnly⟩

theorem carrier_and_sanwu_narcotics_dual_track :
    (∃ d, logisticsPenalty? .logistics .failsSafetySystem (some true) = some d ∧
      d.minFineFen = 20_000_000 ∧ d.maxFineFen = 50_000_000) ∧
    art2SanwuVesselDefinition.expected ⟨true, true, false, false, false⟩ = .established ∧
    carrierNarcoticsDualTrack.expected .established 1 = .criminalArt347AccompliceOrSmugglingReferral ∧
    carrierNarcoticsDualTrack.expected .established 0 = .localAdminSanctionOnly ∧
    carrierNarcoticsDualTrack.expected .negated 100 = .localAdminSanctionOnly ∧
    carrierNarcoticsDualTrack.expected .undetermined 100 = .undeterminedMensRea := by
  refine ⟨⟨_, rfl, rfl, rfl⟩, by decide, by decide, by decide, by decide, by decide⟩

/-! ## 三、链条 3：易制毒化学品三级闭环（海南第 25 条 → 《禁毒法》第 21 条 → 《刑法》第 350/347 条） -/

/-- 易制毒化学品三级贯通输出。 -/
@[legal_auxiliary "易制毒化学品三级贯通处置标签"]
inductive PrecursorThreeTierOutcome where
  | lawfulPermitted
  | administrativePrecursorControl
  | criminalArt350Precursor
  | criminalArt347ManufacturingAccomplice
  | undeterminedOutcome
  deriving DecidableEq, Repr

/-- 易制毒化学品三级闭环模型（`knewManufacturing` 采用三值 `FactStatus` 并优先检验）：
1. 若 `knewManufacturing = .established`（明知他人制造毒品而为其生产、买卖、运输前款物品），
   无论行政违规标记如何均优先跳转《刑法》第 347 条制造毒品罪共犯；
2. 若 `knewManufacturing = .undetermined`，严格保持 `.undeterminedOutcome`（防刑转行假阴性）；
3. 仅在明确 `knewManufacturing = .negated` 时，按行政违规状态与 `evalArt350Disposition`（不含《法释〔2016〕8号》第 7 条第 2 款数量减半加重情形）分流。 -/
@[legal_model] def precursorThreeTierRoute :
    LegalModel (FactStatus → FactStatus → PrecursorChemicalSchedule → Nat → PrecursorThreeTierOutcome) :=
  ⟨{ source := ⟨⟨.pending "hainan_ftp_anti_drug_2026" "海南自由贸易港禁毒条例",
       "2026-03-01", .ordinary 25, "1"⟩,
       "境外与海南自由贸易港之间、海南自由贸易港与内地之间，麻醉药品、精神药品和易制毒化学品应当按照国家和本省有关规定进出。"⟩
     supporting :=
       [⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.ordinary 350) "1"
          "违反国家规定，非法生产、买卖、运输醋酸酐、乙醚、三氯甲烷或者其他用于制造毒品的原料、配剂，或者携带上述物品进出境，情节较重的，处三年以下有期徒刑、拘役或者管制，并处罚金；情节严重的，处三年以上七年以下有期徒刑，并处罚金；情节特别严重的，处七年以上有期徒刑，并处罚金或者没收财产。",
         .relatedProvision, "衔接刑法第350条第1款制毒物品四阶克重。"⟩,
        ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.ordinary 350) "2"
          "明知他人制造毒品而为其生产、买卖、运输前款规定的物品的，以制造毒品罪的共犯论处。",
         .relatedProvision, "衔接刑法第350条第2款明知制毒转制造毒品罪共犯跳转。"⟩,
        ⟨.inEdition ⟨"cn_04_051", "2008-06-01"⟩ (.ordinary 21) "2"
          "国家对易制毒化学品的生产、经营、购买、运输实行许可制度。",
         .relatedProvision, "衔接《禁毒法》第21条第2款许可制度（联动 Precursors.regimes）。"⟩]
     methods := [.systematic]
     conclusion := "优先检验第350条第2款三值明知要件：明知制毒即跳转第347条共犯，待查保待定；排除明知制毒后，合法进出放行，违法且未达第350条基准留置行政监管，达阈值按第350条定罪。"
     scopeNote := "第25条与《禁毒法》第2条第2款权限映射由 `AntiDrug.art25_controlledMovement_permissions_bridge` 证成；《禁毒法》第21条许可差异联动 `DrugControl.Precursors.regimes`；麻黄碱 999g/1000g 演示未含《法释〔2016〕8号》第7条第2款减半加重情形。" },
   fun violatedRegulation knewManufacturing schedule grams =>
     match knewManufacturing with
     | .established => .criminalArt347ManufacturingAccomplice
     | .undetermined => .undeterminedOutcome
     | .negated =>
         match violatedRegulation with
         | .undetermined => .undeterminedOutcome
         | .negated => .lawfulPermitted
         | .established =>
             let disp := evalArt350Disposition
               ⟨.established, schedule, grams, false, false, none, false, false, false⟩
             match disp.outcome with
             | some .manufacturingAccompliceArt347 => .criminalArt347ManufacturingAccomplice
             | some _ => .criminalArt350Precursor
             | none => .administrativePrecursorControl⟩

theorem precursor_three_tier_and_art347_accomplice_jump :
    (∀ f : LawfulUseFacts, crossBorderControlledMovementAllowed f = permissions2p2 f) ∧
    regimes.expected .purchase = (false, true) ∧
    regimes.expected .transport = (true, true) ∧
    -- 1. 排除明知制毒时：999 g 行政监管、1000 g 入第 350 条、合法放行、违法待查保待定
    precursorThreeTierRoute.expected .established .negated .ephedrineTier1kg 999 = .administrativePrecursorControl ∧
    precursorThreeTierRoute.expected .established .negated .ephedrineTier1kg 1_000 = .criminalArt350Precursor ∧
    precursorThreeTierRoute.expected .negated .negated .ephedrineTier1kg 2_000 = .lawfulPermitted ∧
    precursorThreeTierRoute.expected .undetermined .negated .ephedrineTier1kg 2_000 = .undeterminedOutcome ∧
    -- 2. 明知他人制造毒品优先跳转第 347 条制造毒品罪共犯（含 violatedRegulation=.negated 防漏放）
    precursorThreeTierRoute.expected .established .established .ephedrineTier1kg 500 = .criminalArt347ManufacturingAccomplice ∧
    precursorThreeTierRoute.expected .negated .established .ephedrineTier1kg 500 = .criminalArt347ManufacturingAccomplice ∧
    -- 3. 明知待查严格保持未定，不坍缩为行政监管
    precursorThreeTierRoute.expected .established .undetermined .ephedrineTier1kg 500 = .undeterminedOutcome := by
  refine ⟨fun f => rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## 四、链条 4：非罪涉毒 3 年期行政处置与《禁毒法》一致性（分离期限量纲，严格 36 个日历月） -/

/-- 非罪涉毒 3 年期行政处置边界联合验证模型：
显式分离两个独立时间量纲：
- `rehabTermMonths`：海南第 44 条拟责令社区康复的**决定期限**（≤ 36 个月）；
- `monthsSinceRelease`：海南第 47、48 条解除强制隔离戒毒后**已满月数**（< 36 个月仍受限，≥ 36 个月解除）。
且将 `released`（是否已解除强制隔离戒毒）外层传导至全部三项输出（无近三年吸毒及长期依赖前提下）。 -/
@[legal_model] def nonCriminalThreeYearControlCheck :
    LegalModel (FactStatus → Option Nat → Option Nat → FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.pending "hainan_ftp_anti_drug_2026" "海南自由贸易港禁毒条例",
       "2026-03-01", .ordinary 44, "1"⟩,
       "对被解除强制隔离戒毒的人员，作出强制隔离戒毒决定的公安机关可以责令其在户籍所在地或者现居住地接受不超过三年的社区康复，并出具戒毒人员社区康复决定书。"⟩
     supporting :=
       [⟨⟨⟨.pending "hainan_ftp_anti_drug_2026" "海南自由贸易港禁毒条例",
          "2026-03-01", .ordinary 47, "1"⟩,
          "三年内有吸食、注射毒品行为或者解除强制隔离戒毒措施未满三年的人员，用人单位不得安排其从事下列工作："⟩,
         .relatedProvision, "衔接第47条从业禁止36个日历月边界。"⟩,
        ⟨⟨⟨.pending "hainan_ftp_anti_drug_2026" "海南自由贸易港禁毒条例",
          "2026-03-01", .ordinary 48, "1"⟩,
          "对三年内有吸毒行为，解除强制隔离戒毒措施未满三年，或者长期服用依赖性精神药品成瘾尚未戒除的人员，不得驾驶交通运输工具，其机动车驾驶证的申请依法不予受理。"⟩,
         .relatedProvision, "衔接第48条第1款驾驶证申请不予受理36个日历月边界。"⟩,
        ⟨.inEdition ⟨"cn_04_051", "2008-06-01"⟩ (.ordinary 33) "1"
          "社区戒毒的期限为三年。",
         .relatedProvision, "区分《禁毒法》第33条固定36个月社区戒毒与海南第44条不超过36个月社区康复。"⟩]
     methods := [.literal, .systematic]
     conclusion := "严格区分《禁毒法》第33条固定36个月社区戒毒与海南第44条不超过36个月社区康复决定期限，并独立检验第47/48条解除强戒后已满月数；未解除时（无其他独立事由前提下）全返否定，解除状态待查时全返待定。"
     scopeNote := "所有三年期间均按 36 个日历月精确计量，不作 1095 天近似；本函数仅针对解除强制隔离戒毒这一分支（不含近三年吸毒或长期依赖等独立事由）。" },
   fun released rehabTermMonths monthsSinceRelease =>
     match released with
     | .negated => (.negated, .negated, .negated, .negated)
     | .undetermined => (.undetermined, .undetermined, .undetermined, .undetermined)
     | .established =>
         let rehabOk :=
           match rehabTermMonths with
           | none => .undetermined
           | some r => art44CommunityRehab .established .established r
         let empBar := art47EmploymentRestriction .negated monthsSinceRelease
         let lic := art48LicenseAction .negated monthsSinceRelease .negated .negated .negated
         (rehabOk, empBar, lic.1, lic.2)⟩

theorem three_year_admin_control_and_drug_control_bridge :
    communityTerm.expected (some (36, false)) = .established ∧
    communityTerm.expected (some (35, false)) = .negated ∧
    -- 1. 两时间量纲独立组合：刚解除 1 个月但拟责令 37 个月康复（超限）vs 已解除 37 个月但原康复期 36 个月（合法且已解禁）
    nonCriminalThreeYearControlCheck.expected .established (some 37) (some 1) =
      (.negated, .established, .established, .negated) ∧
    nonCriminalThreeYearControlCheck.expected .established (some 36) (some 37) =
      (.established, .negated, .negated, .negated) ∧
    nonCriminalThreeYearControlCheck.expected .established (some 36) (some 35) =
      (.established, .established, .established, .negated) ∧
    nonCriminalThreeYearControlCheck.expected .established (some 36) (some 36) =
      (.established, .negated, .negated, .negated) ∧
    -- 2. released 三值传导：未解除全否定、解除待查全待定、月数待查保留待定
    nonCriminalThreeYearControlCheck.expected .negated none none =
      (.negated, .negated, .negated, .negated) ∧
    nonCriminalThreeYearControlCheck.expected .undetermined (some 36) (some 12) =
      (.undetermined, .undetermined, .undetermined, .undetermined) ∧
    nonCriminalThreeYearControlCheck.expected .established none none =
      (.undetermined, .undetermined, .undetermined, .negated) := by
  decide

/-! ## 五、全模块法源条号与 supporting 锚点编译期锁 -/

theorem anchor_locations :
    venueAndSubstanceThreeTierRoute.provision.article = .ordinary 21 ∧
    (venueAndSubstanceThreeTierRoute.supporting.map (fun s => s.provision.article)) =
      [.ordinary 347, .ordinary 348, .ordinary 357] ∧
    carrierNarcoticsDualTrack.provision.article = .ordinary 53 ∧
    (carrierNarcoticsDualTrack.supporting.map (fun s => s.provision.article)) =
      [.ordinary 2, .ordinary 347] ∧
    precursorThreeTierRoute.provision.article = .ordinary 25 ∧
    (precursorThreeTierRoute.supporting.map (fun s => s.provision.article)) =
      [.ordinary 350, .ordinary 350, .ordinary 21] ∧
    nonCriminalThreeYearControlCheck.provision.article = .ordinary 44 ∧
    (nonCriminalThreeYearControlCheck.supporting.map (fun s => s.provision.article)) =
      [.ordinary 47, .ordinary 48, .ordinary 33] := by
  decide

end CnLaw.Semantics.Administrative.HainanFtp.AntiDrugThreeTierBridge
