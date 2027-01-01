## 《公证法》第四十七条：施行日期

《中华人民共和国公证法》（cn_04_047，2017-09-01 修正，2018-01-01 施行）第四十七条：本法自2006年3月1日起施行。

模块 `CnLaw.Semantics.Administrative.LawyersAndNotarization.NotarizationCommencement`，命名空间 `CnLaw.Semantics.Administrative.LawyersAndNotarization.NotarizationCommencement`。与既有 `LawyersAndNotarization` / `Notarization` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第47条（施行日期） | 本法自2006年3月1日起施行 → 第47条要求成立。 | `art47_notarization_commencement_iff`, `art47_notarization_commencement_negated_iff`, `art47_notarization_commencement_edges` |

**未纳入本模块。** 施行日期效力的具体认定，均由外部规范或事实核定。

**适用说明。** 第47条为单一要件。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.LawyersAndNotarization.NotarizationCommencement`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.LawyersAndNotarization.NotarizationCommencement.lean --check-downstream`（生成 2 个候选：2 有效、0 无效；拦截 2/2，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_047/articles/第047条.md`；全国覆盖登记见 [`data/semantic_coverage/notarization-commencement.json`](../../../data/semantic_coverage/notarization-commencement.json)。
