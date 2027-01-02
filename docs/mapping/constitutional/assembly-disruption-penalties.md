## 《集会游行示威法》第三十条：扰乱、冲击或者破坏依法举行的活动的处罚

《中华人民共和国集会游行示威法》（cn_02_015，2009-08-27 修正并施行）第三十条规定扰乱、冲击或者以其他方法破坏依法举行的集会、游行、示威的，公安机关可以处警告或者十五日以下拘留；情节严重构成犯罪的，依法追究刑事责任。

模块 `CnLaw.Semantics.Constitutional.Assembly.DisruptionPenalties`，命名空间 `CnLaw.Semantics.Constitutional.Assembly.DisruptionPenalties`。与既有 `Assembly` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第30条行政责任 | 依法举行的集会、游行、示威 ∧ 扰乱、冲击或者以其他方法破坏 ∧ `detentionDays ≤ 15` ∧ 公安机关处以警告或者拘留 → 行政责任要求成立。 | `art30_disruption_administrative_penalty_iff`, `art30_disruption_administrative_penalty_negated_iff`, `art30_disruption_administrative_penalty_edges` |
| 第30条刑事责任 | 依法举行 ∧ 扰乱、冲击或者以其他方法破坏 ∧ 情节严重构成犯罪 ∧ 依照刑法有关规定追究刑事责任 → 刑事责任要求成立。 | `art30_disruption_criminal_liability_iff`, `art30_disruption_criminal_liability_negated_iff`, `art30_disruption_criminal_liability_edges` |

**未纳入本模块。** 依法举行、扰乱冲击破坏、情节严重构成犯罪与追究刑事责任的认定，均由外部事实或有权解释核定；“十五日以下”以精确整数天数（`Nat`）表达并检查 15/16 日边界；“可以处以”为裁量性规范，由输入事实标明是否处罚。

**适用说明。** 分句建模，共用第30条完整引文。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.Assembly.DisruptionPenalties`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/DisruptionPenalties.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_015/articles/第030条.md`；全国覆盖登记见 [`data/semantic_coverage/assembly-disruption-penalties.json`](../../../data/semantic_coverage/assembly-disruption-penalties.json)。
