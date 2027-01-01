## 《非物质文化遗产法》第一条：立法目的

《中华人民共和国非物质文化遗产法》（cn_04_056，2011-02-25 通过，2011-06-01 施行）第一条：为了继承和弘扬中华民族优秀传统文化，促进社会主义精神文明建设，加强非物质文化遗产保护、保存工作，制定本法。

模块 `CnLaw.Semantics.Administrative.IntangibleHeritage.Purpose`，命名空间 `CnLaw.Semantics.Administrative.IntangibleHeritage.Purpose`。与既有 `IntangibleHeritage` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第1条（立法目的） | 继承和弘扬中华民族优秀传统文化 ∧ 促进社会主义精神文明建设 ∧ 加强非物质文化遗产保护、保存工作 → 第1条要求成立。 | `art1_purpose_iff`, `art1_purpose_negated_iff`, `art1_purpose_edges` |

**未纳入本模块。** 三项目的实现及具体认定，均由外部事实或有权解释核定。

**适用说明。** 第1条为三项目的合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.Purpose`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/Purpose.lean --check-downstream`（生成 9 个候选：9 有效、0 无效；拦截 9/9，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_056/articles/第001条.md`；全国覆盖登记见 [`data/semantic_coverage/intangible-heritage-purpose.json`](../../../data/semantic_coverage/intangible-heritage-purpose.json)。
