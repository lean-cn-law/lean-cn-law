## 《民用航空法》第一百一十九条：航空货运单的填写

《中华人民共和国民用航空法》（cn_05_024，2025-12-27 修订，2026-07-01 施行）第一百一十九条：

托运人应当填写航空货运单，连同货物交给承运人。

承运人根据托运人的请求填写航空货运单的，在没有相反证据的情况下，应当视为代托运人填写。

模块 `CnLaw.Semantics.Economic.CivilAviation.AirWaybillFilling`，命名空间 `CnLaw.Semantics.Economic.CivilAviation.AirWaybillFilling`。与既有 `CivilAviation` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第119条第1款（托运人填写并交付） | 托运人填写航空货运单 ∧ 连同货物交给承运人 → 第119条第1款要求成立。 | `art119_consignor_filling_iff`, `art119_consignor_filling_negated_iff`, `art119_consignor_filling_edges` |
| 第119条第2款（承运人代为填写） | 承运人根据托运人的请求填写航空货运单 ∧ 没有相反证据 → 视为代托运人填写，第119条第2款要求成立。 | `art119_carrier_filling_iff`, `art119_carrier_filling_negated_iff`, `art119_carrier_filling_edges` |

**未纳入本模块。** 填写航空货运单、连同货物交给承运人、根据托运人请求填写及没有相反证据的认定，均由外部事实或有权解释核定。

**适用说明。** 两款分别建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.CivilAviation.AirWaybillFilling`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/CivilAviation/AirWaybillFilling.lean --check-downstream`（生成 12 个候选：12 有效、0 无效；拦截 12/12，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_024/articles/第119条.md`；全国覆盖登记见 [`data/semantic_coverage/civil-aviation-air-waybill-filling.json`](../../../data/semantic_coverage/civil-aviation-air-waybill-filling.json)。
