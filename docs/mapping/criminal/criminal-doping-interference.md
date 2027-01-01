## 《刑法》第三百五十五条之一：妨害兴奋剂管理罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百五十五条之一：引诱、教唆、欺骗运动员使用兴奋剂参加国内、国际重大体育竞赛，或者明知运动员参加上述竞赛而向其提供兴奋剂，情节严重的，处三年以下有期徒刑或者拘役，并处罚金。组织、强迫运动员使用兴奋剂参加国内、国际重大体育竞赛的，依照前款的规定从重处罚。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.DopingInterferenceCrime` · 命名空间 `CnLaw.Semantics.CriminalDopingInterference`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第355条之一第一款（构成要件） | （引诱、教唆、欺骗运动员使用兴奋剂参加国内、国际重大体育竞赛 ∨ 明知运动员参加上述竞赛而向其提供兴奋剂） ∧ 情节严重 → 构成要件成立。 | `art355_1_elements_iff`, `art355_1_elements_negated_iff`, `art355_1_elements_edges` |
| 第355条之一第一款有期徒刑幅度 | 三年以下 = 6–36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。 | `art355_1_fixed_term_bounds_iff`, `art355_1_fixed_term_bounds_negated_iff`, `art355_1_fixed_term_bounds_edges` |
| 第355条之一第二款（从重） | 组织、强迫运动员使用兴奋剂参加国内、国际重大体育竞赛 → 依照前款的规定从重处罚。 | `art355_1_aggravated_conduct_iff`, `art355_1_aggravated_conduct_negated_iff`, `art355_1_aggravated_conduct_edges` |

**未纳入本模块。** “兴奋剂”“国内、国际重大体育竞赛”“引诱、教唆、欺骗”“明知”“情节严重”“组织、强迫”的认定与从重处罚的具体幅度，拘役，均由外部规范或事实核定。

**适用说明。** 第355条之一第一款构成要件为“（两情形择一）∧ 情节严重”的合取（含析取）；有期徒刑月数依第45条与第99条核定（6–36）；第二款为组织、强迫情形的从重适用。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DopingInterferenceCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.DopingInterferenceCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第355条之一.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-doping-interference.json`](../../../data/semantic_coverage/criminal-doping-interference.json)。
