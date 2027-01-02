# 海南自贸港离岛免税“套代购”与反走私三级贯通桥接映射

- **模块路径**：`CnLaw/Semantics/Administrative/HainanFtp/AntiSmugglingThreeTierBridge.lean`
- **命名空间**：`CnLaw.Semantics.Administrative.HainanFtp.AntiSmugglingThreeTierBridge`
- **复用模块**：`HainanFtp.{AntiSmuggling, DutyFreeDiscredit, SecondLineCustomsCredit, SanwuVessels}`、`CustomsLaw.{SupervisionAndLiability, PenaltyImplementation}`、`Criminal.GeneralProvisions.SmugglingOffences`

## 一、核心桥接链条与定理映射表

| 贯通链条 | 核心模型与定理 | 核验结论与边界 |
| :--- | :--- | :--- |
| 离岛免税“套代购”无条件转致 | `resaleThreeTierRoute`、`quota_resale_never_local_and_repeat_zero_tax_criminalizes` | 他人/自身额度牟利再售绝不落入地方第 37 条罚款；非牟利独立返 `.notApplicableNonProfit`，走私前提被否定独立返 `.customsNonSmugglingOrNoPenalty`；一年内二次走私行政处罚后第三次即使税额为 `0` 分亦触发《刑法》第 153 条入罪，并同步联动免税失信与个人重点关注名单；待查状态保持 `.undeterminedOutcome` |
| 市场收购两读分歧与跨层倒挂 | `marketAcquisitionThreeTierCompare`、`market_readingB_cliff_inverts_customs_discretion` | 货值 `30_000_001` 分、情节一般时，地方第 37 条读法 B 强制处等额罚款＋停业整顿，严格高于海关第 9 条“可以并处”下限（允许不罚）；直接向走私人非法收购且达**自然人**入刑税额（10 万元，单位门槛为 20 万元）则转入《刑法》第 155→153 条 |
| 帮助行为四档断崖 | `facilitatorFourTierBridge`、`facilitator_four_tier_cliff_and_conspiracy_gate` | 桥接地方第 39 条（30 万封顶、不没收货物）、上位《海关法》第 84 条（必罚）、下位《实施条例》第 10→9 条（裁量并罚）与《刑法》第 156 条（通谋共犯 vs 无通谋排除） |
| “三无”船舶与治安封存冲突接口 | `publicSecurityOnlySealingConflictInterface`、`sanwu_maritime_and_sealing_conflict_interface` | 衔接“三无”船舶定义与海上准走私（第 155→153 条）、2 年 3 次强制没收工具；以 `fromFamily securityFamily .v2025` 与三值 `FactStatus` 来源参数显式锚定新《治安管理处罚法》第 136 条封存与地方失信三年公开公示的规范冲突接口（保持 `PeriodSpec.years 3` 原单位） |

## 二、规范边界声明

- 不新建重复法条覆盖分片，不耦合导入未合入主干的在审分支模块。
- 三值判定严格保留未定状态，不替代个案货值计价方法或主观故意之事实认定。
