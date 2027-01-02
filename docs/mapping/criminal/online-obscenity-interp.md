# 网络淫秽电子信息司法解释三部曲（法释〔2004〕11号、法释〔2010〕3号、法释〔2017〕19号）形式化映射

- **模块路径**：`CnLaw/Semantics/Criminal/GeneralProvisions/OnlineObscenityInterp.lean`
- **命名空间**：`CnLaw.Semantics.Criminal.GeneralProvisions.OnlineObscenityInterp`
- **主法源**：`法释〔2004〕11号`（2004-09-06 施行）、`法释〔2010〕3号`（2010-02-04 施行）、`法释〔2017〕19号` 云盘批复（2017-12-01 施行）
- **关联主法**：《中华人民共和国刑法》（`cn_08_001`）第 363 条第 1 款、第 364 条第 1 款、第 367 条第 1 款，桥接 `ObscenePublicationsCrimes`

## 一、核心规则与定理映射表

| 法条范围 | 核心模型与定理 | 法学含义与核验边界 |
| :--- | :--- | :--- |
| 2004 年解释第 1、2 条 × 2010 年解释第 1 条 | `profitBaseThreshold`、`evaluateProfitObscenityTier`、`profitTier_anchor_and_multipliers` | 牟利型 6 项基本标准及 5 倍情节严重、25 倍情节特别严重倍率；内容含不满 14 周岁未成年人时全部精确减半；存在**无明确否定**但严重后果待查时保持待查明状态 |
| 2004 年解释第 3 条 × 2010 年解释第 2、3 条 | `evaluateNonProfitDissemination`、`nonProfit_anchor_and_iff`、`nonProfit_boundaries_and_undetermined` | 非牟利型标准为牟利型 2 倍（视频 40 等），内容含不满 14 周岁减半（视频 20 等）；30 人以上群组建立/管理/主要传播者入罪；严重后果无明确否定时保持待查明状态 |
| 2004 年解释第 6、9 条 × 2010 年解释第 11 条 × 2017 年批复 | `art6AggravationUnder18`、`art9Exclusions`、`art11ProfitFineBoundsFen`、`cloudDriveComprehensiveReviewRequired` | 从重涵盖不满 18 周岁；排除清单仅含医学知识与艺术作品；牟利罚金一般为违法所得 1 至 5 倍；云盘牟利禁止单纯按数量升格 |
| 三大跨条文发现定理 | `targeted_private_adult_intimate_media_structural_gap`、`age_14_to_17_minor_media_threshold_cliff`、`art9_no_good_faith_evidence_preservation_exclusion` | 机器证明定向私发少量成年人私密影像在现行第 363、364 条下严格不成立；揭示 14 至 18 周岁涉性影像受一般成人高门槛制约而与第 6 条不满 18 周岁从重错位；确认原文排除清单不含善意救助或固定证据阻却 |

## 二、规范边界声明

- 本模块忠实刻画三部司法解释原文及与刑法第 363 条、第 364 条的衔接逻辑，不替代司法机关对“造成严重后果”或个案总则正当性出罪事由的审查。
- 三值强克莱尼判定函数仅在法定要件被明确否定时返回否定结果；若各要件无明确否定而仍有事实待查，一律保持待查明状态。
