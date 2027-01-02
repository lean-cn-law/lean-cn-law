## 《刑法》第四百一十三条：动植物检疫徇私舞弊罪、动植物检疫失职罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四百一十三条（两款）：第1款动植物检疫机关的检疫人员徇私舞弊，伪造检疫结果的，处五年以下有期徒刑或者拘役；造成严重后果的，处五年以上十年以下有期徒刑。第2款前款所列人员严重不负责任，对应当检疫的检疫物不检疫，或者延误检疫出证、错误出证，致使国家利益遭受重大损失的，处三年以下有期徒刑或者拘役。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.AnimalPlantQuarantineMalpracticeCrime` · 命名空间 `CnLaw.Semantics.CriminalAnimalPlantQuarantineMalpractice`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第413条第1款（构成要件） | 动植物检疫机关的检疫人员徇私舞弊 ∧ 伪造检疫结果 → 构成要件成立。 | `art413_para1_elements_iff`, `art413_para1_elements_negated_iff`, `art413_para1_elements_edges` |
| 第413条第1款（两档法定刑） | 构成要件成立 ∧ 未造成严重后果 → 基本档（五年以下有期徒刑或者拘役）；构成要件成立 ∧ 造成严重后果 → 加重档（五年以上十年以下有期徒刑）；两档互斥。 | `art413_penalty_tiers_iff`, `art413_penalty_tiers_negated_iff`, `art413_penalty_tiers_exclusive`, `art413_penalty_tiers_edges` |
| 第413条第1款基本档有期徒刑幅度 | 五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。 | `art413_basic_fixed_term_bounds_iff`, `art413_basic_fixed_term_bounds_negated_iff`, `art413_basic_fixed_term_bounds_edges` |
| 第413条第1款加重档有期徒刑幅度 | 五年以上十年以下为 60 至 120 个月（第99条“以上、以下”包括本数）。 | `art413_aggravated_fixed_term_bounds_iff`, `art413_aggravated_fixed_term_bounds_negated_iff`, `art413_aggravated_fixed_term_bounds_edges` |
| 第413条第2款（构成要件） | 前款所列人员严重不负责任 ∧ （对应当检疫的检疫物不检疫 ∨ 延误检疫出证 ∨ 错误出证） ∧ 致使国家利益遭受重大损失 → 构成要件成立。 | `art413_para2_elements_iff`, `art413_para2_elements_negated_iff`, `art413_para2_elements_edges` |
| 第413条第2款有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。 | `art413_para2_fixed_term_bounds_iff`, `art413_para2_fixed_term_bounds_negated_iff`, `art413_para2_fixed_term_bounds_edges` |

**未纳入本模块。** “动植物检疫机关的检疫人员”“徇私舞弊”“伪造检疫结果”“严重不负责任”“应当检疫的检疫物”“延误检疫出证”“错误出证”“严重后果”“重大损失”的认定，自首立功、数罪并罚与宣告刑裁量，以及拘役的具体适用，均由外部规范或事实核定。

**适用说明。** 第413条两款分别建模：第1款构成要件为二要件合取，法定刑分基本档与造成严重后果档（两档互斥）；第2款构成要件为“严重不负责任 ∧ （不检疫 ∨ 延误出证 ∨ 错误出证） ∧ 重大损失”；有期徒刑月数依第45条与第99条核定（6–60、60–120、6–36）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AnimalPlantQuarantineMalpracticeCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AnimalPlantQuarantineMalpracticeCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第413条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-animal-plant-quarantine-malpractice.json`](../../../data/semantic_coverage/criminal-animal-plant-quarantine-malpractice.json)。
