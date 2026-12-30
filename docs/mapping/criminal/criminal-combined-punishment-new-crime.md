## 《刑法》第七十一条：又犯罪的并罚（先减后并）

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第七十一条：判决宣告以后，刑罚执行完毕以前，被判刑的犯罪分子又犯罪的，应当对新犯的罪作出判决，把前罪没有执行的刑罚和后罪所判处的刑罚，依照本法第六十九条的规定，决定执行的刑罚。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.CombinedPunishmentNewCrimeCrime` · 命名空间 `CnLaw.Semantics.CriminalCombinedPunishmentNewCrime`。与既有总则模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第71条（构成要件） | 判决宣告以后 ∧ 刑罚执行完毕以前 ∧ 被判刑的犯罪分子又犯罪 → 又犯罪并罚的构成要件成立。 | `art71_elements_iff`, `art71_elements_negated_iff`, `art71_elements_edges` |
| 第71条（前罪没有执行的刑罚计算） | 已执行刑期 ≤ 前罪原判刑期 ∧ 前罪没有执行的刑罚 + 已执行刑期 = 前罪原判刑期。 | `art71_remaining_term_iff`, `art71_remaining_term_negated_iff`, `art71_remaining_term_edges` |

**未纳入本模块。** “判决宣告以后”“刑罚执行完毕以前”“又犯罪”的认定，第69条数罪并罚的总和刑期上限与上升、下降规则，均由外部规范或事实核定。既有缺陷台账关于第70条与第71条上限倒挂的线索未被本模型的简单未执行刑期计算所覆盖或抹除，留待第69条模型处理。

**适用说明。** 第71条构成要件为三要件合取；“前罪没有执行的刑罚”以“已执行 ≤ 前罪原判刑期 ∧ 前罪没有执行的刑罚 + 已执行 = 前罪原判刑期”表述（避免截断减法）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.CombinedPunishmentNewCrimeCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/CombinedPunishmentNewCrimeCrime.lean --check-downstream`（生成 14 个候选：14 有效、0 无效；拦截 14/14，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第071条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-combined-punishment-new-crime.json`](../../../data/semantic_coverage/criminal-combined-punishment-new-crime.json)。
