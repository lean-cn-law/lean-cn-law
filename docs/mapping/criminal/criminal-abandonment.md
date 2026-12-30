## 《刑法》第二百六十一条：遗弃罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百六十一条：对于年老、年幼、患病或者其他没有独立生活能力的人，负有扶养义务而拒绝扶养，情节恶劣的，处五年以下有期徒刑、拘役或者管制。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.AbandonmentCrime` · 命名空间 `CnLaw.Semantics.CriminalAbandonment`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第二百六十一条（客观条件） | （年老 ∨ 年幼 ∨ 患病 ∨ 其他情形）∧ 没有独立生活能力 ∧ 负有扶养义务 ∧ 拒绝扶养 ∧ 情节恶劣 → 所核客观条件成立。 | `art261_abandonment_elements_iff`, `art261_abandonment_elements_negated_iff`, `art261_independent_living_negates`, `art261_abandonment_elements_edges` |
| 第261条有期徒刑幅度 | 按第45条的六个月下限与第99条的本数规则，通常法定有期徒刑幅度为 6–60 个月，含两端。 | `art261_fixed_term_bounds_iff`, `art261_fixed_term_bounds_negated_iff`, `art261_fixed_term_bounds_edges` |

**未纳入**　模型只核给定的客观条件。对象的独立生活能力、扶养义务的依据、是否拒绝扶养和情节是否恶劣均须查明。行为人的扶养能力、遗弃的故意、刑事责任年龄与责任能力须另行判断。不核拘役、管制、第45条但书所涉第50条和第69条、第63条减轻处罚等调整，也不推算具体宣告刑。

**解释选择**　本模型将“其他”理解为回指同类情形，因此“没有独立生活能力”约束全部四类对象。若只限定最后一类，年老或患病本身就能满足对象条件。这是两种读法的实质差别，解释选择仍可复核。“其他情形”用来兜底，无须另证特定病因。

**证明范围**　两模型均证明成立与否定的充要条件，其余情形为未定。月数输入为自然数，月数判断只有成立、否定两种结果。`art261_independent_living_negates` 证明对象能独立生活时，所核客观条件必为否定。模型不对个案罪责作出判断。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第261条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-abandonment.json`](../../../data/semantic_coverage/criminal-abandonment.json)。
