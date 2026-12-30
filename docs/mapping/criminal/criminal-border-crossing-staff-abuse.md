## 《刑法》第四百一十五条：办理偷越国（边）境人员出入境证件罪、放行偷越国（边）境人员罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四百一十五条：负责办理护照、签证以及其他出入境证件的国家机关工作人员，对明知是企图偷越国（边）境的人员，予以办理出入境证件的，或者边防、海关等国家机关工作人员，对明知是偷越国（边）境的人员，予以放行的，处三年以下有期徒刑或者拘役；情节严重的，处三年以上七年以下有期徒刑。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.BorderCrossingStaffAbuseCrime` · 命名空间 `CnLaw.Semantics.CriminalBorderCrossingStaffAbuse`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第415条（构成要件） | 为明知是企图偷越国（边）境的人员办理出入境证件 ∨ 对明知是偷越国（边）境的人员予以放行 → 构成要件成立。 | `art415_elements_iff`, `art415_elements_negated_iff`, `art415_elements_edges` |
| 第415条（两档法定刑） | 构成要件成立 ∧ 不属情节严重 → 基本档（三年以下有期徒刑或者拘役）；构成要件成立 ∧ 情节严重 → 情节严重档（三年以上七年以下有期徒刑）；两档互斥。 | `art415_penalty_tiers_iff`, `art415_penalty_tiers_negated_iff`, `art415_penalty_tiers_exclusive`, `art415_penalty_tiers_edges` |
| 第415条基本档有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。 | `art415_basic_fixed_term_bounds_iff`, `art415_basic_fixed_term_bounds_negated_iff`, `art415_basic_fixed_term_bounds_edges` |
| 第415条情节严重档有期徒刑幅度 | 三年以上七年以下为 36 至 84 个月（第99条“以上、以下”包括本数）。 | `art415_aggravated_fixed_term_bounds_iff`, `art415_aggravated_fixed_term_bounds_negated_iff`, `art415_aggravated_fixed_term_bounds_edges` |

**未纳入本模块。** “负责办理护照、签证以及其他出入境证件的国家机关工作人员”“边防、海关等国家机关工作人员”“明知”“偷越国（边）境”“办理出入境证件”“放行”“情节严重”的认定，自首立功、数罪并罚与宣告刑裁量，以及拘役的具体适用，均由外部规范或事实核定。

**适用说明。** 第415条构成要件为两种行为择一；法定刑分基本档与情节严重档（两档互斥）；有期徒刑月数依第45条与第99条核定（6–36、36–84）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.BorderCrossingStaffAbuseCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/BorderCrossingStaffAbuseCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第415条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-border-crossing-staff-abuse.json`](../../../data/semantic_coverage/criminal-border-crossing-staff-abuse.json)。
