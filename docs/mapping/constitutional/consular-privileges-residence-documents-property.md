## 《领事特权与豁免条例》第十三条：领事官员寓所、文书信件与财产不受侵犯

《中华人民共和国领事特权与豁免条例》（cn_02_019，1990-10-30 通过并施行）第十三条规定领事官员的寓所、文书和信件不受侵犯，财产不受侵犯但本条例第十四条另有规定的除外。

模块 `CnLaw.Semantics.Constitutional.ConsularPrivileges.ResidenceDocumentsProperty`，命名空间 `CnLaw.Semantics.Constitutional.ConsularPrivileges.ResidenceDocumentsProperty`。与既有 `ConsularPrivileges` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第13条第1款（寓所不受侵犯） | 领事官员寓所不受侵犯 → 第1款要求成立。 | `art13_residence_inviolability_iff`, `art13_residence_inviolability_negated_iff`, `art13_residence_inviolability_edges` |
| 第13条第2款（文书信件不受侵犯） | 领事官员文书和信件不受侵犯 → 第2款要求成立。 | `art13_documents_inviolability_iff`, `art13_documents_inviolability_negated_iff`, `art13_documents_inviolability_edges` |
| 第13条第3款（财产不受侵犯） | 财产不受侵犯 ∧ 第14条未另有规定 → 第3款要求成立。 | `art13_property_inviolability_iff`, `art13_property_inviolability_negated_iff`, `art13_property_inviolability_edges` |

**未纳入本模块。** 寓所、文书信件、财产范围及第14条另有规定的具体认定，均由外部事实或有权解释核定。

**适用说明。** 分款建模，第3款为不受侵犯与第14条例外排除的合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.ResidenceDocumentsProperty`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/ResidenceDocumentsProperty.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_019/articles/第013条.md`；全国覆盖登记见 [`data/semantic_coverage/consular-privileges-residence-documents-property.json`](../../../data/semantic_coverage/consular-privileges-residence-documents-property.json)。
