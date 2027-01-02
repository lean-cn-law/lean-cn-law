## 《环境保护税法》第二十三条：违反本法的法律责任

《中华人民共和国环境保护税法》（cn_05_049，2025-10-28 修正并施行文本）第二十三条：纳税人和税务机关、生态环境主管部门及其工作人员违反本法规定的，依照《中华人民共和国税收征收管理法》、《中华人民共和国环境保护法》和有关法律法规的规定追究法律责任。

模块 `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxLiability`，命名空间 `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxLiability`。与既有 `EnvironmentalTaxDischarge` 等模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第23条 | 纳税人、税务机关、生态环境主管部门及其工作人员违反本法规定成立时，须依照所列法律和有关法律法规追究法律责任；违反不成立视为未触发。 | `art23_iff`, `art23_negated_iff`, `art23_edges` |

**未纳入本模块。** 违反本法与否、所列法律法规适用范围及具体法律责任承担，由外部事实或有权解释核定；责任主体包括纳税人和税务机关、生态环境主管部门及其工作人员。

**适用说明。** 采用强克莱尼条件规范模型 `condition.not.or consequence`；模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxLiability`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxLiability.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_049/articles/第023条.md`；全国覆盖登记见 [`data/semantic_coverage/environmental-tax-liability.json`](../../../data/semantic_coverage/environmental-tax-liability.json)。
