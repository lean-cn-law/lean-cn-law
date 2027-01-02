# 《关于依法适用正当防卫制度的指导意见》（法发〔2020〕31号）形式化映射

- **模块路径**：`CnLaw/Semantics/Criminal/GeneralProvisions/SelfDefenseGuidance2020.lean`
- **命名空间**：`CnLaw.Semantics.Criminal.GeneralProvisions.SelfDefenseGuidance2020`
- **主法源**：《最高人民法院 最高人民检察院 公安部关于依法适用正当防卫制度的指导意见》（`法发〔2020〕31号`，2020-08-28 印发，全文 22 项，待登记标识 `fafa_2020_31`）
- **关联主法与跨法桥接**：《中华人民共和国刑法》（`cn_08_001`）第 18 条（`CriminalCapacityLeniency`）、第 20 条（`PersonalRightsAndSelfDefense`）、第 21 条（`CriminalNecessity`）；《中华人民共和国民法典》（`cn_03_001`）第 181 条（`CivilCodeDefenses`）

## 一、核心规则与定理映射表

| 法条范围 | 核心模型与定理 | 法学含义与核验边界 |
| :--- | :--- | :--- |
| 第 5–6 项 | `art5QualifiesUnlawfulInfringement`、`art6IsOngoingInfringement`、`art5_art6_iff` | 第 5 项作四类列举权益的正向识别器（不否定未列举之国家/其他公共利益）；第 6 项涵盖现实紧迫危险、暂时中断仍有继续可能与财产追赶允许认定支，侵害确已结束时优先否定 |
| 第 7 项（句群索引 2） | `art7CounterattackAgainstIncapableAllowed`、`art7_retreat_threshold_pointwise_matches_art21_necessity` | 明知侵害人无/限制责任能力且严重人身危险被排除时，附加退避门槛在预设第 21 条其余七项输入与同一“不得已”编码下点态相等（附 `K=T,S=T,N=F` 反例证伪无条件等价） |
| 第 8–10 项 | `art8_10ValidDefenseCharacter`、`art8_10_specs_and_prior_prep_non_veto` | 排除防卫挑拨与第 10 项两类滥用；第 9 项第 2 路径拆分“先动手＋努力避免＋继续侵害”三元合取；未命中三类正面路径时返回 `.undetermined`（防假阴性）；事先防卫准备不作为独立否决事由 |
| 第 13、18 项 | `art13IsMajorHarm`、`art18GeneralDefenseFallbackBridge`、`art13_and_art18_core_theorems` | 已定级且可归因的不法侵害人轻伤及以下非重大损害；第 15 项仅条文引据；在一般防卫基础条件已成立前提下，非特殊防卫且未明显超限时仍属一般正当防卫免责 |
| 示例与合成回归 | `eight_official_benchmark_cases_calibrated`、`synthetic_boundary_and_ablation_regressions` | 8 件公开入库案例背景定值回归（第 7 案杨建平修正为保护胞弟 `.otherPersonRights`）；另设不挂真实案名的合成单因素对照测试（含第 13 项轻伤阈值、第 9 项负向与防假阴性、第 18 项前提隔离、第 6 项终止优先） |

## 二、规范边界声明

- 本模块对 `法发〔2020〕31号` 第 5–10、13、18 项部分规则作形式化表达并与既有模型作条件性连接（第 15 项仅条文引据），不替代司法机关对“社会公众一般认知”“综合考量”等个案评价性事实的实质审查。
- 三值强克莱尼判定函数中，未定值仅在可能决定当前输出时保持待查，不被静默坍缩为否定（强克莱尼真值序并非刑事证明标准）。
