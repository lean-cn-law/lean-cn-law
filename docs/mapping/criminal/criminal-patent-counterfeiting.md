## 《刑法》第二百一十六条：假冒专利罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百一十六条：假冒他人专利，情节严重的，处三年以下有期徒刑或者拘役，并处或者单处罚金。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.PatentCounterfeitingCrime` · 命名空间 `CnLaw.Semantics.CriminalPatentCounterfeiting`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第216条（构成要件） | 假冒他人专利 ∧ 情节严重 → 构成要件成立。 | `art216_elements_iff`, `art216_elements_negated_iff`, `art216_elements_edges` |
| 第216条有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、罚金不在本模型。 | `art216_fixed_term_bounds_iff`, `art216_fixed_term_bounds_negated_iff`, `art216_fixed_term_bounds_edges` |

**未纳入本模块。** “假冒他人专利”“情节严重”的认定，拘役、罚金，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第216条构成要件为二要件合取；有期徒刑月数依第45条与第99条核定（6–36）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PatentCounterfeitingCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PatentCounterfeitingCrime.lean --check-downstream`（生成 19 个候选：19 有效、0 无效；拦截 19/19，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第216条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-patent-counterfeiting.json`](../../../data/semantic_coverage/criminal-patent-counterfeiting.json)。
