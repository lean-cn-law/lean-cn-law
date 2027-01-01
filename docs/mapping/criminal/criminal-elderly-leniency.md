## 《刑法》第十七条之一：已满七十五周岁的人的从宽处罚

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第十七条之一：已满七十五周岁的人故意犯罪的，可以从轻或者减轻处罚；过失犯罪的，应当从轻或者减轻处罚。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.ElderlyLeniencyCrime` · 命名空间 `CnLaw.Semantics.CriminalElderlyLeniency`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第17条之一（故意犯罪） | 故意犯罪 ∧ 已满七十五周岁（75 ≤ 年龄） → 可以从轻或者减轻处罚。 | `art17_1_intentional_crime_iff`, `art17_1_intentional_crime_negated_iff`, `art17_1_intentional_crime_edges` |
| 第17条之一（过失犯罪） | 过失犯罪 ∧ 已满七十五周岁（75 ≤ 年龄） → 应当从轻或者减轻处罚。 | `art17_1_negligent_crime_iff`, `art17_1_negligent_crime_negated_iff`, `art17_1_negligent_crime_edges` |

**未纳入本模块。** “故意犯罪”“过失犯罪”“从轻或者减轻处罚”的具体裁量，均由外部规范或事实核定。

**适用说明。** 第17条之一按年龄（75 ≤ 年龄）与故意/过失犯罪的合取核验从宽后果（故意犯罪“可以”，过失犯罪“应当”）。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ElderlyLeniencyCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.ElderlyLeniencyCrime.lean --check-downstream`（生成 23 个候选：23 有效、0 无效；拦截 23/23，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第017条之一.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-elderly-leniency.json`](../../../data/semantic_coverage/criminal-elderly-leniency.json)。
