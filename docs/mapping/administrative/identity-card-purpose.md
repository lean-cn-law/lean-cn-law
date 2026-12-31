## 《居民身份证法》第一条：立法目的

《中华人民共和国居民身份证法》（cn_04_042，2011-10-29 修正，2012-01-01 施行）第一条：为了证明居住在中华人民共和国境内的公民的身份，保障公民的合法权益，便利公民进行社会活动，维护社会秩序，制定本法。

模块 `CnLaw.Semantics.Administrative.IdentityCard.Purpose`，命名空间 `CnLaw.Semantics.Administrative.IdentityCard.Purpose`。与既有 `IdentityCard` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第1条（立法目的） | 证明公民身份 ∧ 保障合法权益 ∧ 便利社会活动 ∧ 维护社会秩序 → 第1条目的成立。 | `art1_purpose_iff`, `art1_purpose_negated_iff`, `art1_purpose_edges` |

**未纳入本模块。** 四项目的的具体认定，均由外部规范或事实核定。

**适用说明。** 第1条为四项目的合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.IdentityCard.Purpose`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.IdentityCard.Purpose.lean --check-downstream`（生成 13 个候选：13 有效、0 无效；拦截 13/13，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_042/articles/第001条.md`；全国覆盖登记见 [`data/semantic_coverage/identity-card-purpose.json`](../../../data/semantic_coverage/identity-card-purpose.json)。
