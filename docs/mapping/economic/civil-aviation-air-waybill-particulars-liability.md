## 《民用航空法》第一百二十一条：航空货运单说明和声明的正确性责任

《中华人民共和国民用航空法》（cn_05_024，2025-12-27 修订，2026-07-01 施行）第一百二十一条：

托运人应当对航空货运单上关于货物的说明和声明的正确性负责。

因航空货运单上的说明和声明不符合规定、不正确或者不完全，给承运人或者承运人对之负责的其他人造成损失的，托运人应当承担赔偿责任。

因承运人在航空货运单上填写的说明和声明不符合规定、不正确或者不完全，给托运人或者托运人对之负责的其他人造成损失的，承运人应当承担赔偿责任。

模块 `CnLaw.Semantics.Economic.CivilAviation.AirWaybillParticularsLiability`，命名空间 `CnLaw.Semantics.Economic.CivilAviation.AirWaybillParticularsLiability`。与既有 `CivilAviation` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第121条第1款（正确性责任） | 托运人对航空货运单上关于货物的说明和声明的正确性负责 → 第121条第1款要求成立。 | `art121_consignor_accuracy_iff`, `art121_consignor_accuracy_negated_iff`, `art121_consignor_accuracy_edges` |
| 第121条第2款（托运人赔偿责任） | 航空货运单上的说明和声明不符合规定、不正确或者不完全 ∧ 给承运人或者承运人对之负责的其他人造成损失 → 托运人承担赔偿责任，第121条第2款要求成立。 | `art121_consignor_liability_iff`, `art121_consignor_liability_negated_iff`, `art121_consignor_liability_edges` |
| 第121条第3款（承运人赔偿责任） | 承运人在航空货运单上填写的说明和声明不符合规定、不正确或者不完全 ∧ 给托运人或者托运人对之负责的其他人造成损失 → 承运人承担赔偿责任，第121条第3款要求成立。 | `art121_carrier_liability_iff`, `art121_carrier_liability_negated_iff`, `art121_carrier_liability_edges` |

**未纳入本模块。** 说明和声明的符合性、正确性、完整性，损失及因果关系，以及责任主体与第三人的具体认定，均由外部事实或有权解释核定。

**适用说明。** 三款分别建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.CivilAviation.AirWaybillParticularsLiability`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/CivilAviation/AirWaybillParticularsLiability.lean --check-downstream`（生成 14 个候选：14 有效、0 无效；拦截 14/14，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_024/articles/第121条.md`；全国覆盖登记见 [`data/semantic_coverage/civil-aviation-air-waybill-particulars-liability.json`](../../../data/semantic_coverage/civil-aviation-air-waybill-particulars-liability.json)。
