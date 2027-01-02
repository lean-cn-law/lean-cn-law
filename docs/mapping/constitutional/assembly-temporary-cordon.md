## 《集会游行示威法》第二十二条：临时警戒线与未经许可不得逾越

《中华人民共和国集会游行示威法》（cn_02_015，2009-08-27 修正并施行）第二十二条规定在特定单位所在地举行或者经过时，主管机关可设置临时警戒线，未经人民警察许可不得逾越。

模块 `CnLaw.Semantics.Constitutional.Assembly.TemporaryCordon`，命名空间 `CnLaw.Semantics.Constitutional.Assembly.TemporaryCordon`。与既有 `Assembly` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第22条（临时警戒线） | 在特定单位所在地举行或者经过 ∧ 主管机关设置临时警戒线 ∧ 不存在未经人民警察许可逾越 → 第22条要求成立。 | `art22_temporary_cordon_iff`, `art22_temporary_cordon_negated_iff`, `art22_temporary_cordon_edges` |

**未纳入本模块。** 特定单位所在地、设置临时警戒线及未经许可逾越的具体认定，均由外部事实或有权解释核定；“可以设置”为裁量性规范，由输入事实标明是否设置。

**适用说明。** 第22条为两要件与禁止性规则的合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.Assembly.TemporaryCordon`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/TemporaryCordon.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_015/articles/第022条.md`；全国覆盖登记见 [`data/semantic_coverage/assembly-temporary-cordon.json`](../../../data/semantic_coverage/assembly-temporary-cordon.json)。
