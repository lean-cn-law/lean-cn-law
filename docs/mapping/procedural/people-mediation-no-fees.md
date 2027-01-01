## 《人民调解法》第四条：调解民间纠纷不收取任何费用

《中华人民共和国人民调解法》（cn_09_009，2010-08-28 通过，2011-01-01 施行）第四条：人民调解委员会调解民间纠纷，不收取任何费用。

模块 `CnLaw.Semantics.Procedural.PeopleMediation.NoFees`，命名空间 `CnLaw.Semantics.Procedural.PeopleMediation.NoFees`。与既有 `PeopleMediation` 模块不重复。采用集中版本族 `mediationFamily`（`.enacted2010`）。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第4条（不收费） | 人民调解委员会调解民间纠纷不收取任何费用 → 第4条要求成立。 | `art4_no_fees_iff`, `art4_no_fees_negated_iff`, `art4_no_fees_edges` |

**未纳入本模块。** 人民调解委员会、民间纠纷及收费的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第4条为单一要件。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.PeopleMediation.NoFees`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/NoFees.lean --check-downstream`（生成 2 个候选：2 有效、0 无效；拦截 2/2，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_09_009/articles/第004条.md`；全国覆盖登记见 [`data/semantic_coverage/people-mediation-no-fees.json`](../../../data/semantic_coverage/people-mediation-no-fees.json)。
