## 《涉外民事关系法律适用法》第一条：立法目的

《中华人民共和国涉外民事关系法律适用法》（cn_03_022，2010-10-28 通过，2011-04-01 施行）第一条：为了明确涉外民事关系的法律适用，合理解决涉外民事争议，维护当事人的合法权益，制定本法。

模块 `CnLaw.Semantics.Procedural.ForeignRelated.Purpose`，命名空间 `CnLaw.Semantics.Procedural.ForeignRelated.Purpose`。既有 `GeneralProvisions` 模块覆盖第2至10条与第51条，不含第1条；本模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第1条（立法目的） | 明确涉外民事关系的法律适用 ∧ 合理解决涉外民事争议 ∧ 维护当事人的合法权益 → 第1条要求成立。 | `art1_purpose_iff`, `art1_purpose_negated_iff`, `art1_purpose_edges` |

**未纳入本模块。** 三项目的的实现及具体认定，均由外部事实或有权解释核定。

**适用说明。** 第1条为三项目的合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.ForeignRelated.Purpose`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/ForeignRelated/Purpose.lean --check-downstream`（生成 9 个候选：9 有效、0 无效；拦截 9/9，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_022/articles/第001条.md`；全国覆盖登记见 [`data/semantic_coverage/foreign-related-civil-law-purpose.json`](../../../data/semantic_coverage/foreign-related-civil-law-purpose.json)。
