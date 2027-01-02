## 《体育法》第一百零三条：体育市场监督管理

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第一百零三条：县级以上人民政府市场监管、体育行政等部门按照各自职责对体育市场进行监督管理。

模块 `CnLaw.Semantics.Administrative.Sports.SportsMarketSupervision`，命名空间 `CnLaw.Semantics.Administrative.Sports.SportsMarketSupervision`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第103条（市场监管） | 县级以上人民政府市场监管、体育行政等部门 ∧ 按照各自职责对体育市场进行监督管理 → 第103条要求成立。 | `art103_sports_market_supervision_iff`, `art103_sports_market_supervision_negated_iff`, `art103_sports_market_supervision_edges` |

**未纳入本模块。** 部门范围与各自职责的具体认定，均由外部规范或事实核定。

**适用说明。** 第103条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.SportsMarketSupervision`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsMarketSupervision.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第103条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-market-supervision.json`](../../../data/semantic_coverage/sports-market-supervision.json)。
