# 《审理未成年人刑事案件司法解释》（法释〔2006〕1号）形式化映射

- **模块路径**：`CnLaw/Semantics/Criminal/GeneralProvisions/JuvenileCriminalCasesInterp.lean`
- **命名空间**：`CnLaw.Semantics.Criminal.GeneralProvisions.JuvenileCriminalCasesInterp`
- **主法源**：《最高人民法院关于审理未成年人刑事案件具体应用法律若干问题的解释》（法释〔2006〕1号，2006-01-23 施行）
- **关联主法**：《中华人民共和国刑法》（`cn_08_001`）第 17、37、72、236、237、269 条，桥接 `PersonalRightsAndSelfDefense`

## 一、核心规则与定理映射表

| 法条范围 | 核心模型与定理 | 法学含义与核验边界 |
| :--- | :--- | :--- |
| 第 1、2、4 条 | `reachedFullAge`、`isJuvenileCriminalCase`、`art4DeterminesReachedAge`、`art2_birthday_vs_next_day_boundaries` | 公历周岁自生日次日起算；未成年人刑事案件限 14 至 18 周岁；年龄确实无法查明推定未达龄，确已达龄但具体出生日期不明仍认定达龄 |
| 第 5、10 条 | `art17Para2Offences`、`art5LiableAge14To16`、`art10EvaluateConversion`、`art10_anchor_and_exact_branches` | 14 至 16 周岁仅对 8 类犯罪负刑责（不含一般猥亵罪；注明 2021 年《刑法修正案（十一）》新增 12 至 14 周岁核准追诉不在本 2006 年解释字面内）；14 至 16 周岁不适用转化抢劫，仅故意杀人或致重伤死亡时分别追责 |
| 第 6 条 × 刑法第 236 条第 2 款 | `art6CloseAgeSexExemption`、`art6_established_iff`、`art6_negated_iff`、`art6_sixteen_year_single_day_cliff_bridge`、`art6_literal_girl_intercourse_asymmetry` | “两小无猜”条款在全部要件成立时出罪，存在**无明确否定**时保持待查明状态；机器证明 16 周岁生日当日出罪、次日即翻转为不适用并落入第 236 条第 2 款强奸从重档，且字面仅限与幼女发生性行为 |
| 第 7、9 条 | `art7EvaluateMinorDemand`、`art9TheftExemptionEligible`、`art9_three_times_boundary_and_undetermined` | 校园轻微强拿硬要区分 14 至 16 周岁不认为犯罪与 16 至 18 周岁一般不认为犯罪；16 至 18 周岁盗窃未超过三次、如实供述并积极退赃叠加法定三类情形之一可不出罪，任一要件无明确否定时保持待查明 |
| 第 15、16、17 条 | `art15FineFloorFen`、`art15FineValidFen`、`art16ShallGrantProbation`、`art17ShallExemptPunishment` | 罚金最低不少于人民币 500 元（50,000 分）；符合法定前提且无明确否定时按三值逻辑准确传递待查明、应当缓刑与应当免刑状态 |

## 二、规范边界声明

- 本模块仅刻画 `法释〔2006〕1号` 公布原文的逻辑结构与年龄、数额边界，不替代司法机关对“情节轻微”“严重后果”“如实供述”等事实的个案裁量。
- 涉及三值强克莱尼逻辑的判定函数，仅在法定前提存在明确否定时返回否定结论；若各项要件无明确否定但仍有事实待查，一律保持待查明状态而不作推定。
