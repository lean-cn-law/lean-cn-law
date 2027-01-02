## 《计量法》第三十三条：实施细则的制定与批准

《中华人民共和国计量法》（cn_05_005，2018-10-26 第五次修正施行）第三十三条：国务院计量行政部门根据本法制定实施细则，报国务院批准施行。

模块 `CnLaw.Semantics.Economic.Metrology.ImplementationRules`，命名空间 `CnLaw.Semantics.Economic.Metrology.ImplementationRules`。与既有 `Metrology` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第33条（实施细则） | 国务院计量行政部门 ∧ 根据本法制定实施细则 ∧ 报国务院批准施行 → 第33条要求成立。 | `art33_implementation_rules_iff`, `art33_implementation_rules_negated_iff`, `art33_implementation_rules_edges` |

**未纳入本模块。** 制定主体、依据本法制定与报批程序的具体认定，均由外部规范或事实核定。

**适用说明。** 第33条为三要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.Metrology.ImplementationRules`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Economic.Metrology.ImplementationRules.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_005/articles/第033条.md`；全国覆盖登记见 [`data/semantic_coverage/metrology-implementation-rules.json`](../../../data/semantic_coverage/metrology-implementation-rules.json)。
