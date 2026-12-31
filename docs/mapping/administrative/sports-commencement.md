## 《体育法》第一百二十二条：施行日期

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第一百二十二条：本法自2023年1月1日起施行。

模块 `CnLaw.Semantics.Administrative.Sports.Commencement`，命名空间 `CnLaw.Semantics.Administrative.Sports.Commencement`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第122条（施行日期） | 本法自2023年1月1日起施行 → 第122条要求成立。 | `art122_commencement_iff`, `art122_commencement_negated_iff`, `art122_commencement_edges` |

**未纳入本模块。** 施行日期效力的具体认定，均由外部规范或事实核定。

**适用说明。** 第122条为单一要件。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.Commencement`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.Commencement.lean --check-downstream`（生成 2 个候选：2 有效、0 无效；拦截 2/2，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第122条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-commencement.json`](../../../data/semantic_coverage/sports-commencement.json)。
