## 《保险法》第二十八条：再保险的定义与书面告知义务

《中华人民共和国保险法》（cn_03_010，2015-04-24 修正并施行）第二十八条规定再保险的定义及再保险分出人应接受人要求的书面告知义务。

模块 `CnLaw.Semantics.CivilCommercial.Insurance.ReinsuranceDefinitionAndDisclosure`，命名空间 `CnLaw.Semantics.CivilCommercial.Insurance.ReinsuranceDefinitionAndDisclosure`。与既有 `Insurance` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第28条第1款（再保险定义） | 保险人将其承担的保险业务 ∧ 以分保形式部分转移给其他保险人 → 为再保险。 | `art28_reinsurance_definition_iff`, `art28_reinsurance_definition_negated_iff`, `art28_reinsurance_definition_edges` |
| 第28条第2款（书面告知义务） | 应再保险接受人的要求 ∧ 再保险分出人书面告知其自负责任及原保险有关情况 → 第2款要求成立。 | `art28_reinsurance_disclosure_iff`, `art28_reinsurance_disclosure_negated_iff`, `art28_reinsurance_disclosure_edges` |

**未纳入本模块。** 业务承担、分保形式部分转移、接受人要求及书面告知内容的认定，均由外部事实或有权解释核定。

**适用说明。** 分款建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.Insurance.ReinsuranceDefinitionAndDisclosure`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Insurance/ReinsuranceDefinitionAndDisclosure.lean --check-downstream`（生成 12 个候选：12 有效、0 无效；拦截 12/12，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_010/articles/第028条.md`；全国覆盖登记见 [`data/semantic_coverage/insurance-reinsurance-definition-disclosure.json`](../../../data/semantic_coverage/insurance-reinsurance-definition-disclosure.json)。
