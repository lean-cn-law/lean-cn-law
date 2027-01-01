## 《刑法》第七十八条：减刑的条件与限度

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第七十八条：被判处管制、拘役、有期徒刑、无期徒刑的犯罪分子，在执行期间，如果认真遵守监规，接受教育改造，确有悔改表现的，或者有立功表现的，可以减刑；有下列重大立功表现之一的，应当减刑：（一）阻止他人重大犯罪活动的；（二）检举监狱内外重大犯罪活动，经查证属实的；（三）有发明创造或者重大技术革新的；（四）在日常生产、生活中舍己救人的；（五）在抗御自然灾害或者排除重大事故中，有突出表现的；（六）对国家和社会有其他重大贡献的。减刑以后实际执行的刑期不能少于下列期限：（一）判处管制、拘役、有期徒刑的，不能少于原判刑期的二分之一；（二）判处无期徒刑的，不能少于十三年；（三）人民法院依照本法第五十条第二款规定限制减刑的死刑缓期执行的犯罪分子，缓期执行期满后依法减为无期徒刑的，不能少于二十五年，缓期执行期满后依法减为二十五年有期徒刑的，不能少于二十年。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.CommutationConditionsCrime` · 命名空间 `CnLaw.Semantics.CriminalCommutationConditions`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第78条第一款（可以减刑） | 被判处管制、拘役、有期徒刑、无期徒刑 ∧ 在执行期间 ∧ 认真遵守监规，接受教育改造 ∧ （确有悔改表现或者有立功表现） → 可以减刑。 | `art78_may_commute_iff`, `art78_may_commute_negated_iff`, `art78_may_commute_edges` |
| 第78条第一款（应当减刑） | 被判处管制、拘役、有期徒刑、无期徒刑 ∧ 在执行期间 ∧ 有重大立功表现之一 → 应当减刑。 | `art78_shall_commute_iff`, `art78_shall_commute_negated_iff`, `art78_shall_commute_edges` |
| 第78条第一款（重大立功六项） | 第（一）至（六）项择一 → 有重大立功表现之一；六项均否定 → 不属于。 | `art78_major_merit_definition_iff`, `art78_major_merit_definition_negated_iff`, `art78_major_merit_definition_edges` |
| 第78条第二款第（一）项 | 判处管制、拘役、有期徒刑的，2 × 实际执行 ≥ 原判刑期（不能少于原判刑期的二分之一）。 | `art78_half_term_floor_iff`, `art78_half_term_floor_negated_iff`, `art78_half_term_floor_edges` |
| 第78条第二款第（二）项 | 判处无期徒刑的，实际执行 ≥ 13 × 12 个月（十三年）。 | `art78_life_imprisonment_floor_iff`, `art78_life_imprisonment_floor_negated_iff`, `art78_life_imprisonment_floor_edges` |
| 第78条第二款第（三）项（减为无期徒刑） | 限制减刑死缓减为无期徒刑的，实际执行 ≥ 25 × 12 个月（二十五年）。 | `art78_restricted_life_reduction_floor_iff`, `art78_restricted_life_reduction_floor_negated_iff`, `art78_restricted_life_reduction_floor_edges` |
| 第78条第二款第（三）项（减为二十五年有期徒刑） | 限制减刑死缓减为二十五年有期徒刑的，实际执行 ≥ 20 × 12 个月（二十年）。 | `art78_restricted_twenty_five_year_reduction_floor_iff`, `art78_restricted_twenty_five_year_reduction_floor_negated_iff`, `art78_restricted_twenty_five_year_reduction_floor_edges` |

**未纳入本模块。** “认真遵守监规，接受教育改造”“确有悔改表现”“立功表现”“重大立功表现”“限制减刑”的认定，第50条第二款死刑缓期执行的适用条件，减刑建议与裁定程序（第79条），均由外部规范或事实核定。

**适用说明。** 第78条第一款“可以减刑”为四要件合取，“应当减刑”为三要件合取，重大立功六项为择一（“或者”）刻画；第二款三项期限下限为精确整数/比例模型（二分之一以 2 × 实际执行 ≥ 原判刑期刻画，年数以 12 个月折算）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.CommutationConditionsCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/CommutationConditionsCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第078条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-commutation-conditions.json`](../../../data/semantic_coverage/criminal-commutation-conditions.json)。
