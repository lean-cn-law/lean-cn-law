## 《民用航空法》第一百二十二条：航空货运单的初步证据效力

《中华人民共和国民用航空法》（cn_05_024，2025-12-27 修订，2026-07-01 施行）第一百二十二条：

航空货运单是航空货物运输合同订立和运输条件以及承运人接受货物的初步证据。

航空货运单上关于货物的重量、尺寸、包装和包装件数的说明具有初步证据的效力。除经过承运人和托运人当面查对并在航空货运单上注明经过查对或者书写关于货物的外表情况的说明外，航空货运单上关于货物的数量、体积和情况的说明不能构成不利于承运人的证据。

模块 `CnLaw.Semantics.Economic.CivilAviation.AirWaybillEvidentiaryEffect`，命名空间 `CnLaw.Semantics.Economic.CivilAviation.AirWaybillEvidentiaryEffect`。与既有 `CivilAviation` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第122条第1款（合同及接受货物的初步证据） | 航空货运单是航空货物运输合同订立和运输条件以及承运人接受货物的初步证据 → 第122条第1款要求成立。 | `art122_air_waybill_prima_facie_iff`, `art122_air_waybill_prima_facie_negated_iff`, `art122_air_waybill_prima_facie_edges` |
| 第122条第2款第一句（重量、尺寸、包装及件数说明） | 航空货运单上关于货物的重量、尺寸、包装和包装件数的说明具有初步证据的效力 → 本句要求成立。 | `art122_weight_packing_prima_facie_iff`, `art122_weight_packing_prima_facie_negated_iff`, `art122_weight_packing_prima_facie_edges` |
| 第122条第2款第二句（数量、体积和情况说明的排除） | 数量、体积和情况的说明存在 ∧ 未（经过承运人和托运人当面查对 ∧ 在航空货运单上注明经过查对或者书写关于货物的外表情况的说明）→ 不能构成不利于承运人的证据，本句要求成立。 | `art122_quantity_volume_condition_evidence_iff`, `art122_quantity_volume_condition_evidence_negated_iff`, `art122_quantity_volume_condition_evidence_edges` |

**未纳入本模块。** 初步证据、当面查对、注明或书写外表情况说明及有利于/不利于承运人的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第1款独立建模，第2款两句分别建模并共用第122条第2款完整引文。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.CivilAviation.AirWaybillEvidentiaryEffect`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/CivilAviation/AirWaybillEvidentiaryEffect.lean --check-downstream`（生成 12 个候选：12 有效、0 无效；拦截 12/12，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_024/articles/第122条.md`；全国覆盖登记见 [`data/semantic_coverage/civil-aviation-air-waybill-evidentiary-effect.json`](../../../data/semantic_coverage/civil-aviation-air-waybill-evidentiary-effect.json)。
