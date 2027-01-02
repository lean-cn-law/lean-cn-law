## 《体育法》第七十九条：体育资金管理与禁止侵占挪用

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第七十九条：国家有关部门应当加强对体育资金的管理，任何单位和个人不得侵占、挪用、截留、克扣、私分体育资金。

模块 `CnLaw.Semantics.Administrative.Sports.SportsFundsSupervision`，命名空间 `CnLaw.Semantics.Administrative.Sports.SportsFundsSupervision`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第79条（资金管理） | 国家有关部门加强对体育资金的管理 ∧ 不存在侵占、挪用、截留、克扣、私分体育资金 → 第79条要求成立。 | `art79_sports_funds_supervision_iff`, `art79_sports_funds_supervision_negated_iff`, `art79_sports_funds_supervision_edges` |

**未纳入本模块。** 资金管理与禁止行为的认定，均由外部规范或事实核定；禁止行为以“未发生”的事实入参。

**适用说明。** 第79条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.SportsFundsSupervision`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsFundsSupervision.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第079条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-funds-supervision.json`](../../../data/semantic_coverage/sports-funds-supervision.json)。
