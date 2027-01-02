## 《刑法》第七十二条：缓刑适用条件

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第七十二条：对于被判处拘役、三年以下有期徒刑的犯罪分子，同时符合下列条件的，可以宣告缓刑，对其中不满十八周岁的人、怀孕的妇女和已满七十五周岁的人，应当宣告缓刑：（一）犯罪情节较轻；（二）有悔罪表现；（三）没有再犯罪的危险；（四）宣告缓刑对所居住社区没有重大不良影响。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.ProbationConditionsCrime` · 命名空间 `CnLaw.Semantics.CriminalProbationConditions`。与既有总则模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第72条第一款（缓刑条件） | 被判处拘役、三年以下有期徒刑 ∧ 犯罪情节较轻 ∧ 有悔罪表现 ∧ 没有再犯罪的危险 ∧ 宣告缓刑对所居住社区没有重大不良影响 → 缓刑适用条件成立。 | `art72_conditions_iff`, `art72_conditions_negated_iff`, `art72_conditions_edges` |
| 第72条第一款（可以/应当两档） | 条件成立 ∧ 不属于三类人员 → 可以宣告缓刑；条件成立 ∧ 属于不满十八周岁的人、怀孕的妇女或者已满七十五周岁的人 → 应当宣告缓刑；两档互斥。 | `art72_disposition_tiers_iff`, `art72_disposition_tiers_negated_iff`, `art72_disposition_tiers_exclusive`, `art72_disposition_tiers_edges` |
| 第72条第一款“三年以下有期徒刑”区间 | 有期徒刑月数须在 6 至 36 个月之间（含本数，第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型的数值域内。 | `art72_sentence_range_iff`, `art72_sentence_range_negated_iff`, `art72_sentence_range_edges` |
| 第72条第一款年龄阈值 | 不满十八周岁 ↔ 年龄 < 18；已满七十五周岁 ↔ 年龄 ≥ 75；两者互斥（“怀孕的妇女”不在本模型的年龄阈值内）。 | `art72_age_thresholds_iff`, `art72_age_thresholds_negated_iff`, `art72_age_thresholds_exclusive`, `art72_age_thresholds_edges` |

**未纳入本模块。** “犯罪情节较轻”“有悔罪表现”“没有再犯罪的危险”“对所居住社区没有重大不良影响”“怀孕的妇女”的认定，第74条排除情形（累犯和犯罪集团的首要分子）、第73条考验期限、第二款禁止令、第三款附加刑、缓刑撤销与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第72条第一款缓刑条件为五要件合取；处分分“可以宣告缓刑”与“应当宣告缓刑”两档（两档互斥）；“三年以下有期徒刑”数值化为 6–36 个月；年龄阈值数值化为 <18 与 ≥75。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ProbationConditionsCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ProbationConditionsCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第072条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-probation-conditions.json`](../../../data/semantic_coverage/criminal-probation-conditions.json)。
