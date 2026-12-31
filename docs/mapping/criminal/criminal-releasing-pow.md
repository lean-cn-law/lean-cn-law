## 《刑法》第四百四十七条：私放俘虏罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四百四十七条：私放俘虏的，处五年以下有期徒刑；私放重要俘虏、私放俘虏多人或者有其他严重情节的，处五年以上有期徒刑。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.ReleasingPowCrime` · 命名空间 `CnLaw.Semantics.CriminalReleasingPow`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第447条（两档法定刑） | 私放俘虏且无重要俘虏、多人或严重情节 → 基本档；私放俘虏且私放重要俘虏、私放俘虏多人或者有其他严重情节 → 加重档；两档互斥。 | `art447_penalty_tiers_iff`, `art447_penalty_tiers_negated_iff`, `art447_penalty_tiers_exclusive`, `art447_penalty_tiers_edges` |
| 第447条基本档有期徒刑幅度 | 五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）。 | `art447_basic_fixed_term_bounds_iff`, `art447_basic_fixed_term_bounds_negated_iff`, `art447_basic_fixed_term_bounds_edges` |
| 第447条加重档有期徒刑幅度 | 五年以上为 60 至 180 个月（第45条十五年上限、第99条“以上”包括本数）。 | `art447_aggravated_fixed_term_bounds_iff`, `art447_aggravated_fixed_term_bounds_negated_iff`, `art447_aggravated_fixed_term_bounds_edges` |

**未纳入本模块。** “私放俘虏”“重要俘虏”“私放俘虏多人”“其他严重情节”的认定，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第447条分基本档与加重档（两档互斥）；有期徒刑月数依第45条与第99条核定（6–60、60–180，加重档无明文上限按第45条十五年一般上限核定）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ReleasingPowCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ReleasingPowCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第447条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-releasing-pow.json`](../../../data/semantic_coverage/criminal-releasing-pow.json)。
