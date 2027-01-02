## 《领海及毗连区法》第十六条：有关规定制定

《中华人民共和国领海及毗连区法》（cn_02_022，1992-02-25 通过并施行）第十六条：中华人民共和国政府依据本法制定有关规定。

模块 `CnLaw.Semantics.Constitutional.TerritorialSea.ImplementingRegulations`，命名空间 `CnLaw.Semantics.Constitutional.TerritorialSea.ImplementingRegulations`。与既有 `TerritorialSea` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第16条（有关规定） | 中华人民共和国政府依据本法制定有关规定 → 第16条要求成立。 | `art16_implementing_regulations_iff`, `art16_implementing_regulations_negated_iff`, `art16_implementing_regulations_edges` |

**未纳入本模块。** 制定机关与依据的具体认定，均由外部规范或事实核定。

**适用说明。** 第16条为单一要件。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.TerritorialSea.ImplementingRegulations`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.TerritorialSea.ImplementingRegulations.lean --check-downstream`（生成 2 个候选：2 有效、0 无效；拦截 2/2，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_022/articles/第016条.md`；全国覆盖登记见 [`data/semantic_coverage/territorial-sea-implementing-regulations.json`](../../../data/semantic_coverage/territorial-sea-implementing-regulations.json)。
