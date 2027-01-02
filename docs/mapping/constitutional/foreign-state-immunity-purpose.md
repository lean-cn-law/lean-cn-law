## 《外国国家豁免法》第一条：立法目的

《中华人民共和国外国国家豁免法》（cn_02_052，2023-09-01 通过，2024-01-01 施行）第一条：为了健全外国国家豁免制度，明确中华人民共和国的法院对涉及外国国家及其财产民事案件的管辖，保护当事人合法权益，维护国家主权平等，促进对外友好交往，根据宪法，制定本法。

模块 `CnLaw.Semantics.Constitutional.Immunity.Purpose`，命名空间 `CnLaw.Semantics.Constitutional.Immunity.Purpose`。与既有 `Immunity` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第1条（立法目的） | 健全豁免制度 ∧ 明确涉外民事案件管辖 ∧ 保护当事人权益 ∧ 维护国家主权平等 ∧ 促进对外友好交往 ∧ 根据宪法 → 第1条目的成立。 | `art1_purpose_iff`, `art1_purpose_negated_iff`, `art1_purpose_edges` |

**未纳入本模块。** 六项目的的具体认定，均由外部规范或事实核定。

**适用说明。** 第1条为六项目的合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.Immunity.Purpose`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.Immunity.Purpose.lean --check-downstream`（生成 21 个候选：21 有效、0 无效；拦截 21/21，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_052/articles/第001条.md`；全国覆盖登记见 [`data/semantic_coverage/foreign-state-immunity-purpose.json`](../../../data/semantic_coverage/foreign-state-immunity-purpose.json)。
