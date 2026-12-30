## 《刑法》第四百二十九条：拒不救援友邻部队罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四百二十九条：在战场上明知友邻部队处境危急请求救援，能救援而不救援，致使友邻部队遭受重大损失的，对指挥人员，处五年以下有期徒刑。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.FailureToRescueNeighboringUnitCrime` · 命名空间 `CnLaw.Semantics.CriminalFailureToRescueNeighboringUnit`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第429条（构成要件） | 明知友邻部队处境危急 ∧ 友邻部队请求救援 ∧ 能救援 ∧ 不救援 ∧ 致使友邻部队遭受重大损失 → 构成要件成立（处罚对象为指挥人员）。 | `art429_elements_iff`, `art429_elements_negated_iff`, `art429_elements_edges` |
| 第429条有期徒刑幅度 | 五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）；本条法定刑仅设“五年以下有期徒刑”。 | `art429_fixed_term_bounds_iff`, `art429_fixed_term_bounds_negated_iff`, `art429_fixed_term_bounds_edges` |

**未纳入本模块。** “战场”“友邻部队”“处境危急”“请求救援”“能救援”“不救援”“重大损失”“指挥人员”的认定，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第429条构成要件为五要件合取；处罚对象为指挥人员；法定刑仅设“五年以下有期徒刑”；有期徒刑月数依第45条与第99条核定（6–60）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.FailureToRescueNeighboringUnitCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/FailureToRescueNeighboringUnitCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第429条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-failure-to-rescue-neighboring-unit.json`](../../../data/semantic_coverage/criminal-failure-to-rescue-neighboring-unit.json)。
