## 《体育法》第一条：立法目的

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第一条：为了促进体育事业，弘扬中华体育精神，培育中华体育文化，发展体育运动，增强人民体质，根据宪法，制定本法。

模块 `CnLaw.Semantics.Administrative.Sports.Purpose`，命名空间 `CnLaw.Semantics.Administrative.Sports.Purpose`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第1条（立法目的） | 促进体育事业 ∧ 弘扬中华体育精神 ∧ 培育中华体育文化 ∧ 发展体育运动 ∧ 增强人民体质 ∧ 根据宪法 → 第1条要求成立。 | `art1_purpose_iff`, `art1_purpose_negated_iff`, `art1_purpose_edges` |

**未纳入本模块。** 六项立法目的与依据的具体认定，均由外部规范或事实核定。

**适用说明。** 第1条为六要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.Purpose`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.Purpose.lean --check-downstream`（候选数与拦截数见下）；公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第001条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-purpose.json`](../../../data/semantic_coverage/sports-purpose.json)。
