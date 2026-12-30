## 《刑法》第四百零六条：国家机关工作人员签订、履行合同失职被骗罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四百零六条：国家机关工作人员在签订、履行合同过程中，因严重不负责任被诈骗，致使国家利益遭受重大损失的，处三年以下有期徒刑或者拘役；致使国家利益遭受特别重大损失的，处三年以上七年以下有期徒刑。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.ContractNegligenceFraudCrime` · 命名空间 `CnLaw.Semantics.CriminalContractNegligenceFraud`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第406条（构成要件） | 国家机关工作人员在签订、履行合同过程中 ∧ 因严重不负责任被诈骗 ∧ 致使国家利益遭受重大损失 → 构成要件成立。 | `art406_elements_iff`, `art406_elements_negated_iff`, `art406_elements_edges` |
| 第406条（两档法定刑） | 构成要件成立 ∧ 未致使特别重大损失 → 基本档（三年以下有期徒刑或者拘役）；构成要件成立 ∧ 致使特别重大损失 → 加重档（三年以上七年以下有期徒刑）；两档互斥。 | `art406_penalty_tiers_iff`, `art406_penalty_tiers_negated_iff`, `art406_penalty_tiers_exclusive`, `art406_penalty_tiers_edges` |
| 第406条基本档有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。 | `art406_basic_fixed_term_bounds_iff`, `art406_basic_fixed_term_bounds_negated_iff`, `art406_basic_fixed_term_bounds_edges` |
| 第406条加重档有期徒刑幅度 | 三年以上七年以下为 36 至 84 个月（第99条“以上、以下”包括本数）。 | `art406_aggravated_fixed_term_bounds_iff`, `art406_aggravated_fixed_term_bounds_negated_iff`, `art406_aggravated_fixed_term_bounds_edges` |

**未纳入本模块。** “国家机关工作人员”“签订、履行合同过程中”“严重不负责任”“被诈骗”“重大损失”“特别重大损失”的认定，自首立功、数罪并罚与宣告刑裁量，以及拘役的具体适用，均由外部规范或事实核定。

**适用说明。** 第406条构成要件为三要件合取（国家机关工作人员在签订、履行合同过程中 ∧ 因严重不负责任被诈骗 ∧ 致使国家利益遭受重大损失）；法定刑分基本档与特别重大损失档（两档互斥）；有期徒刑月数依第45条与第99条核定（6–36、36–84）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ContractNegligenceFraudCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ContractNegligenceFraudCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第406条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-contract-negligence-fraud.json`](../../../data/semantic_coverage/criminal-contract-negligence-fraud.json)。
