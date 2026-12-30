## 《刑法》第二百五十七条：暴力干涉婚姻自由罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百五十七条：以暴力干涉他人婚姻自由的，处二年以下有期徒刑或者拘役。犯前款罪，致使被害人死亡的，处二年以上七年以下有期徒刑。第一款罪，告诉的才处理。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.ViolentInterferenceMarriageCrime` · 命名空间 `CnLaw.Semantics.CriminalViolentInterferenceMarriage`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第二百五十七条第一款（构成要件） | 以暴力 ∧ 干涉他人婚姻自由 → 构成要件成立。 | `art257_violent_interference_elements_iff`, `art257_violent_interference_elements_negated_iff`, `art257_violent_interference_elements_edges` |
| 第257条两档法定刑 | 构成要件成立且未致使被害人死亡 → 基本档（二年以下有期徒刑或者拘役）；构成要件成立且致使被害人死亡 → 结果加重档（二年以上七年以下有期徒刑）；两档互斥。 | `art257_penalty_tiers_iff`, `art257_penalty_tiers_negated_iff`, `art257_penalty_tiers_exclusive`, `art257_penalty_tiers_edges` |
| 第257条第1款基本档有期徒刑幅度 | 二年以下为 6 至 24 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。 | `art257_basic_fixed_term_bounds_iff`, `art257_basic_fixed_term_bounds_negated_iff`, `art257_basic_fixed_term_bounds_edges` |
| 第257条第2款加重档有期徒刑幅度 | 二年以上七年以下为 24 至 84 个月（第99条“以上、以下”包括本数）。 | `art257_aggravated_fixed_term_bounds_iff`, `art257_aggravated_fixed_term_bounds_negated_iff`, `art257_aggravated_fixed_term_bounds_edges` |
| 第二百五十七条第三款（告诉才处理） | 不属第2款致使被害人死亡的结果加重情形（即属第一款罪）→ 告诉才处理成立；属第2款之罪 → 不适用告诉才处理。 | `art257_complaint_required_iff`, `art257_complaint_required_negated_iff`, `art257_complaint_required_edges` |

**未纳入本模块。** “以暴力”“干涉他人婚姻自由”“致使被害人死亡”的认定，告诉的主体与程序（含第98条），自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第257条第1款构成要件为“以暴力 ∧ 干涉他人婚姻自由”，两档法定刑为基本档与致使被害人死亡的结果加重档（互斥）；第3款以不属第2款结果加重情形为告诉才处理成立条件；有期徒刑月数依第45条与第99条核定（6–24 / 24–84）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ViolentInterferenceMarriageCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ViolentInterferenceMarriageCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第257条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-violent-interference-marriage.json`](../../../data/semantic_coverage/criminal-violent-interference-marriage.json)。
