## 《刑法》第一条：立法目的与依据（宣示性条款）

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一条：为了惩罚犯罪，保护人民，根据宪法，结合我国同犯罪作斗争的具体经验及实际情况，制定本法。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.LegislativePurposeCrime` · 命名空间 `CnLaw.Semantics.CriminalLegislativePurpose`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第1条（立法目的与依据，宣示性） | 惩罚犯罪 ∧ 保护人民 ∧ 根据宪法 ∧ 结合我国同犯罪作斗争的具体经验及实际情况 → 第1条规定制定本法的目的与依据要件成立。 | `art1_legislative_purpose_iff`, `art1_legislative_purpose_negated_iff`, `art1_legislative_purpose_edges` |

**未纳入本模块。** 本模块为宣示性条款的条目化核验，不产生定罪处刑后果；“惩罚犯罪”“保护人民”“根据宪法”“具体经验及实际情况”的解释性认定，第2条刑法任务、第3条至第5条基本原则与具体条文，均由外部规范或事实核定。

**适用说明。** 第1条为宣示性立法目的与依据条款，本模型仅核其四项目的与依据的合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.LegislativePurposeCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.LegislativePurposeCrime.lean --check-downstream`（生成 13 个候选：13 有效、0 无效；拦截 13/13，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第001条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-legislative-purpose.json`](../../../data/semantic_coverage/criminal-legislative-purpose.json)。
