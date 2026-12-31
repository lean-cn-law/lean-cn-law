## 《计量法》第十六条：使用计量器具不得破坏准确度、损害利益

《中华人民共和国计量法》（cn_05_005，2018-10-26 第五次修正施行）第十六条：使用计量器具不得破坏其准确度，损害国家和消费者的利益。

模块 `CnLaw.Semantics.Economic.Metrology.InstrumentUseAccuracy`，命名空间 `CnLaw.Semantics.Economic.Metrology.InstrumentUseAccuracy`。与既有 `Metrology` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第16条（使用禁止） | 使用计量器具 ∧ 不破坏准确度 ∧ 不损害国家和消费者利益 → 第16条要求成立。 | `art16_instrument_use_accuracy_iff`, `art16_instrument_use_accuracy_negated_iff`, `art16_instrument_use_accuracy_edges` |

**未纳入本模块。** 使用行为、准确度保持与利益损害的具体认定，均由外部规范或事实核定。

**适用说明。** 第16条为三要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.Metrology.InstrumentUseAccuracy`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Economic.Metrology.InstrumentUseAccuracy.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_005/articles/第016条.md`；全国覆盖登记见 [`data/semantic_coverage/metrology-instrument-use-accuracy.json`](../../../data/semantic_coverage/metrology-instrument-use-accuracy.json)。
