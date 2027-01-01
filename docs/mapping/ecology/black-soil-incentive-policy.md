## 《黑土地保护法》第二十三条：用养结合与保护效果导向的激励政策

《中华人民共和国黑土地保护法》（cn_07_021，2022-06-24 通过，2022-08-01 施行）第二十三条：国家实行用养结合、保护效果导向的激励政策，对采取黑土地保护和治理修复措施的农业生产经营者按照国家有关规定给予奖励补助。

模块 `CnLaw.Semantics.Ecology.BlackSoil.IncentivePolicy`，命名空间 `CnLaw.Semantics.BlackSoil.IncentivePolicy`。与既有 `BlackSoil` 各模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第23条 | 用养结合 ∧ 保护效果导向 ∧ 实行激励政策 ∧ 按国家规定给予奖励补助 四项全部成立 → 第23条要求成立。 | `art23_iff`, `art23_negated_iff`, `art23_edges` |

**未纳入本模块。** 激励政策、保护效果、奖励补助及措施的认定，由外部事实或有权解释核定；“农业生产经营者”及“国家有关规定”的具体范围由有权解释核定。

**适用说明。** 模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；未定只在可能影响结果时传播、不塌陷为否定。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Ecology.BlackSoil.IncentivePolicy`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/IncentivePolicy.lean --check-downstream`（生成 14 个候选：14 有效、0 无效；拦截 14/14，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_07_021/articles/第023条.md`；全国覆盖登记见 [`data/semantic_coverage/black-soil-incentive-policy.json`](../../../data/semantic_coverage/black-soil-incentive-policy.json)。
