## 《刑法》第五条：罪责刑相适应原则

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第五条：刑罚的轻重，应当与犯罪分子所犯罪行和承担的刑事责任相适应。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.ProportionalityCrime` · 命名空间 `CnLaw.Semantics.CriminalProportionality`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第5条（罪责刑相适应） | 刑罚的轻重与犯罪分子所犯罪行相适应 ∧ 与犯罪分子所承担的刑事责任相适应 → 第5条罪责刑相适应的要求获得满足。 | `art5_proportionality_iff`, `art5_proportionality_negated_iff`, `art5_proportionality_edges` |

**未纳入本模块。** “所犯罪行”“所承担的刑事责任”的认定与宣告刑裁量，第61条量刑根据与具体罪名法定刑，均由外部规范或事实核定。

**适用说明。** 第5条罪责刑相适应要件为二要件合取（所犯罪行与所承担的刑事责任两个维度）。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ProportionalityCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.ProportionalityCrime.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第005条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-proportionality.json`](../../../data/semantic_coverage/criminal-proportionality.json)。
