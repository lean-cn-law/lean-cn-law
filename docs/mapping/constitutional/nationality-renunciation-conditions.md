## 《国籍法》第十条：中国公民退出中国国籍的条件

《中华人民共和国国籍法》（cn_02_005，1980-09-10 公布施行）第十条：中国公民具有下列条件之一的，可以经申请批准退出中国国籍：一、外国人的近亲属；二、定居在外国的；三、有其它正当理由。

模块 `CnLaw.Semantics.Constitutional.PublicOffice.NationalityRenunciationConditions`，命名空间 `CnLaw.Semantics.Constitutional.PublicOffice.NationalityRenunciationConditions`。与既有 `Nationality` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第10条（退籍条件） | 中国公民 ∧ 三条件之一 ∧ 经申请批准退出中国国籍 → 第10条要求成立。 | `art10_renunciation_conditions_iff`, `art10_renunciation_conditions_negated_iff`, `art10_renunciation_conditions_edges` |

**未纳入本模块。** 中国公民身份、亲属/定居等三条件与批准的具体认定，均由外部规范或事实核定。

**适用说明。** 第10条为三要件合取，三条件按“之一”整体核定。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.PublicOffice.NationalityRenunciationConditions`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.PublicOffice.NationalityRenunciationConditions.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_005/articles/第010条.md`；全国覆盖登记见 [`data/semantic_coverage/nationality-renunciation-conditions.json`](../../../data/semantic_coverage/nationality-renunciation-conditions.json)。
