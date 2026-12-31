## 《体育法》第一百二十条：损害国家主权等权益的应对措施

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第一百二十条：任何国家、地区或者组织在国际体育运动中损害中华人民共和国主权、安全、发展利益和尊严的，中华人民共和国可以根据实际情况采取相应措施。

模块 `CnLaw.Semantics.Administrative.Sports.NationalSovereigntyCountermeasures`，命名空间 `CnLaw.Semantics.Administrative.Sports.NationalSovereigntyCountermeasures`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第120条（应对措施） | 外国国家、地区或组织在国际体育运动中损害中国主权、安全、发展利益和尊严 ∧ 中国根据实际情况采取相应措施 → 第120条要求成立。 | `art120_national_sovereignty_countermeasures_iff`, `art120_national_sovereignty_countermeasures_negated_iff`, `art120_national_sovereignty_countermeasures_edges` |

**未纳入本模块。** 损害行为与措施选择的具体认定，均由外部规范或事实核定；“可以”作为裁量措施入参。

**适用说明。** 第120条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.NationalSovereigntyCountermeasures`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.NationalSovereigntyCountermeasures.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第120条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-national-sovereignty-countermeasures.json`](../../../data/semantic_coverage/sports-national-sovereignty-countermeasures.json)。
