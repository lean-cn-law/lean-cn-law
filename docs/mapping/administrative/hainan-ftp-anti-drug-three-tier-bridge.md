# 海南自贸港封关非设关地禁毒三级贯通桥接映射

- **模块路径**：`CnLaw/Semantics/Administrative/HainanFtp/AntiDrugThreeTierBridge.lean`
- **命名空间**：`CnLaw.Semantics.Administrative.HainanFtp.AntiDrugThreeTierBridge`
- **复用模块**：`HainanFtp.{AntiDrug, SanwuVessels}`、`DrugControl.{Definitions, Precursors, Treatment}`、`Criminal.GeneralProvisions.NarcoticsOffences`

## 一、核心桥接链条与定理映射表

| 贯通链条 | 核心模型与定理 | 核验结论与边界 |
| :--- | :--- | :--- |
| 1 毫克入罪 vs 持有门槛鸿沟与临时监控隔离 | `venueAndSubstanceThreeTierRoute`、`non_customs_one_mg_gap_and_temp_control_isolation` | 真实耦合 `inspectionAgencyAuthorized` 核验非设关地/开放口岸/“二线口岸”/海上查缉权限；直接调用 `evalArt347UniversalLiability`（1 毫克走私/贩卖/运输/制造即移送）与 `evalArt348Disposition`（海洛因 9,999 mg 回流行政、≥10,000 mg 入刑）；依《刑法》第 357 条隔离省级临时监控物质；非列管非临时监控普通物品独立返 `.noAntiDrugViolation` |
| 物流企业与“三无”船舶双轨分流 | `carrierNarcoticsDualTrack`、`carrier_and_sanwu_narcotics_dual_track` | 桥接海南第 53 条“物流企业”（20 万–50 万元罚则）、《“三无”船舶规定》第 2 条与《刑法》第 347 条；无明知留置地方行政罚则，明知涉毒 ≥ 1 毫克转第 347 条移送，明知待查保持 `.undeterminedMensRea` |
| 易制毒化学品三级闭环 | `precursorThreeTierRoute`、`precursor_three_tier_and_art347_accomplice_jump` | 海南第 25 条恒等桥接《禁毒法》第 2 条第 2 款，并联动《禁毒法》第 21 条 `Precursors.regimes`；优先检验《刑法》第 350 条第 2 款三值明知制毒（成立即优先跳转第 347 条共犯，待查保 `.undeterminedOutcome`）；排除明知制毒后，麻黄碱 999 g 行政监管、1,000 g 入第 350 条第 1 款（不含减半加重情形） |
| 3 年期非罪行政处置月域对齐 | `nonCriminalThreeYearControlCheck`、`three_year_admin_control_and_drug_control_bridge` | 显式分离第 44 条社区康复决定期限（`rehabTermMonths ≤ 36`）与第 47/48 条解除强戒后已满月数（`monthsSinceRelease`），外层传导 `released` 三值状态，区分《禁毒法》第 33 条固定 36 个月社区戒毒与海南第 44 条不超过 36 个月社区康复 |

## 二、规范边界声明

- 不新建重复法条覆盖分片，不替代个案毒品鉴定、纯度检测及主观明知之证据认定。
