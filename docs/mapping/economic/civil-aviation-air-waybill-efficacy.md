## 《民用航空法》第一百一十八条：航空货运单的出具与效力

《中华人民共和国民用航空法》（cn_05_024，2025-12-27 修订，2026-07-01 施行）第一百一十八条：

货物运输应当出具航空货运单，并经双方签名、盖章后生效。

托运人未能出示航空货运单、航空货运单不符合规定或者遗失，不影响运输合同的存在或者有效。

模块 `CnLaw.Semantics.Economic.CivilAviation.AirWaybillEfficacy`，命名空间 `CnLaw.Semantics.Economic.CivilAviation.AirWaybillEfficacy`。与既有 `CivilAviation` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第118条第1款（出具与生效） | 货物运输 ∧ 出具航空货运单 ∧ 经双方签名、盖章 → 第118条第1款要求成立。 | `art118_air_waybill_issuance_iff`, `art118_air_waybill_issuance_negated_iff`, `art118_air_waybill_issuance_edges` |
| 第118条第2款（三种情形不影响合同） | 托运人未能出示、航空货运单不符合规定或遗失，不影响运输合同存在或者有效 → 第118条第2款输出运输合同存在或者有效状态本身，与三种情形独立。 | `art118_air_waybill_effect_iff`, `art118_air_waybill_effect_negated_iff`, `art118_air_waybill_effect_edges` |

**未纳入本模块。** 货物运输、航空货运单的出具与签章、三种情形及运输合同存在或者有效的认定，均由外部事实或有权解释核定。第2款仅排除三种情形对合同存在或者有效的影响，不判断其他合同效力规则。

**适用说明。** 两款分别建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.CivilAviation.AirWaybillEfficacy`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/CivilAviation/AirWaybillEfficacy.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_024/articles/第118条.md`；全国覆盖登记见 [`data/semantic_coverage/civil-aviation-air-waybill-efficacy.json`](../../../data/semantic_coverage/civil-aviation-air-waybill-efficacy.json)。
