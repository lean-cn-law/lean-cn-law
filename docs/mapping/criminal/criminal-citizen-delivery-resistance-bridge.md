# 公民扭送（《刑诉法》第 84 条）× 2025《袭警解释》× 《刑法》第 20 条跨法桥接映射

- **模块路径**：`CnLaw/Semantics/Criminal/GeneralProvisions/CitizenDeliveryAndResistanceBridge.lean`
- **命名空间**：`CnLaw.Semantics.Criminal.GeneralProvisions.CitizenDeliveryAndResistanceBridge`
- **复用主干**：`CoerciveMeasuresPartA`（《刑诉法》第 84 条）、`PublicOrderAndJudicialIntegrity`（2025《袭警解释》第 1、8 条）、`PersonalRightsAndSelfDefense`（《刑法》第 20 条）

## 一、核心规则与定理映射表

| 桥接节点 | 核心模型与定理 | 法学含义与核验边界 |
| :--- | :--- | :--- |
| 合法公民扭送门控 | `citizenDeliveryLawfulness`、`citizen_delivery_lawfulness_iff` | 须同时具备第 84 条四项法定情形之一且手段处于扭送必要限度内；否则输出 `.negated` |
| 主体分轨与袭警排除 | `citizenDeliveryResistanceRouting`、`citizen_delivery_bridge_and_assault_police_exclusion` | 抗拒普通公民扭送与现场仅有警务辅助人员（辅警不属袭警罪对象；第 8 条第 1 款明文针对配合执勤警察的辅警）均排除袭警罪；合法扭送阻断正当防卫前提；无权或超限扭送转为不法侵害进入第 20 条防卫评价；执勤警察一般性挣脱（危害不大）排除暴力袭击 |

## 二、规范边界声明

- 不新建重复法条覆盖分片；不对“公民扭送权性质属公权代行抑或私力救助”作单方学说预设。
- 三值强克莱尼判定函数中，未定值仅在可能决定当前输出时保持待查，不被静默坍缩为否定（强克莱尼并非刑事证明标准）。
