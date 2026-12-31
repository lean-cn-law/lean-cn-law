## 《民用航空法》第一百二十六条：托运人提供资料文件的义务与责任

《中华人民共和国民用航空法》（cn_05_024，2025-12-27 修订，2026-07-01 施行）第一百二十六条规定托运人提供必需资料文件的义务及违反致损责任，以及承运人无检查义务的例外。

模块 `CnLaw.Semantics.Economic.CivilAviation.ConsignorDocumentsAndLiability`，命名空间 `CnLaw.Semantics.Economic.CivilAviation.ConsignorDocumentsAndLiability`。与既有 `CivilAviation` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第126条第1款第一句（提供资料文件） | 托运人提供必需的资料和文件以便在交付收货人前完成法定手续 → 第1句要求成立。 | `art126_provide_materials_iff`, `art126_provide_materials_negated_iff`, `art126_provide_materials_edges` |
| 第126条第1款第二句（托运人责任） | （没有此类资料文件 ∨ 不充足 ∨ 不符合规定）∧ 造成损失 ∧ 非由于承运人或者其受雇人、代理人的过错造成 → 托运人对承运人承担责任。 | `art126_consignor_documents_liability_iff`, `art126_consignor_documents_liability_negated_iff`, `art126_consignor_documents_liability_edges` |
| 第126条第2款（承运人无检查义务） | 非法律、行政法规另有规定 ∧ 承运人没有对前款资料或者文件进行检查的义务 → 第2款要求成立。 | `art126_carrier_inspection_duty_iff`, `art126_carrier_inspection_duty_negated_iff`, `art126_carrier_inspection_duty_edges` |

**未纳入本模块。** 必需资料文件的范围、法定手续、损失、承运人或其受雇人、代理人的过错及法律、行政法规另有规定的认定，均由外部事实或有权解释核定。

**适用说明。** 分款及分句建模，第1款两句共用第1款完整引文。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。本 PR 与此前第118、119、121、122、123、124条 PR 一并覆盖《民用航空法》原本未登记的 7 条，使该法覆盖达到 262/262。

**验证。** `lake build CnLaw.Semantics.Economic.CivilAviation.ConsignorDocumentsAndLiability`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/CivilAviation/ConsignorDocumentsAndLiability.lean --check-downstream`（生成 16 个候选：16 有效、0 无效；拦截 16/16，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_024/articles/第126条.md`；全国覆盖登记见 [`data/semantic_coverage/civil-aviation-consignor-documents-liability.json`](../../../data/semantic_coverage/civil-aviation-consignor-documents-liability.json)。
