## 《刑法》第三十五条：驱逐出境

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三十五条：对于犯罪的外国人，可以独立适用或者附加适用驱逐出境。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.DeportationCrime` · 命名空间 `CnLaw.Semantics.CriminalDeportation`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第35条（驱逐出境） | 外国人 ∧ 犯罪 → 可以独立适用或者附加适用驱逐出境。 | `art35_deportation_iff`, `art35_deportation_negated_iff`, `art35_deportation_edges` |

**未纳入本模块。** “外国人”“犯罪”的认定、独立适用与附加适用的具体裁量、与第6条至第12条适用范围的衔接，均由外部规范或事实核定。

**适用说明。** 第35条驱逐出境要件为二要件合取（“可以”的裁量）。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DeportationCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DeportationCrime.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第035条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-deportation.json`](../../../data/semantic_coverage/criminal-deportation.json)。
