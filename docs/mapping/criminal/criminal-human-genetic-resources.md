## 《刑法》第三百三十四条之一：非法采集人类遗传资源、走私人类遗传资源材料罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百三十四条之一：违反国家有关规定，非法采集我国人类遗传资源或者非法运送、邮寄、携带我国人类遗传资源材料出境，危害公众健康或者社会公共利益，情节严重的，处三年以下有期徒刑、拘役或者管制，并处或者单处罚金；情节特别严重的，处三年以上七年以下有期徒刑，并处罚金。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.HumanGeneticResourcesCrime` · 命名空间 `CnLaw.Semantics.CriminalHumanGeneticResources`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第334条之一（构成要件） | 违反国家有关规定 ∧ 非法采集我国人类遗传资源或者非法运送、邮寄、携带我国人类遗传资源材料出境 ∧ 危害公众健康或者社会公共利益 ∧ 情节严重 → 构成要件成立。 | `art334_1_elements_iff`, `art334_1_elements_negated_iff`, `art334_1_elements_edges` |
| 第334条之一（两档法定刑） | 构成要件成立 ∧ 情节未达特别严重 → 三年以下有期徒刑、拘役或者管制，并处或者单处罚金；构成要件成立 ∧ 情节特别严重 → 三年以上七年以下有期徒刑，并处罚金；两档互斥。 | `art334_1_penalty_tiers_iff`, `art334_1_penalty_tiers_negated_iff`, `art334_1_penalty_tiers_exclusive`, `art334_1_penalty_tiers_edges` |
| 第334条之一有期徒刑幅度 | 基本档 6–36 个月；加重档 36–84 个月。 | `art334_1_basic_fixed_term_bounds_iff`, `art334_1_aggravated_fixed_term_bounds_iff`, 及各 `*_negated_iff`/`*_edges` |

**未纳入本模块。** “违反国家有关规定”“采集我国人类遗传资源或者运送、邮寄、携带我国人类遗传资源材料出境”“危害公众健康或者社会公共利益”“情节严重”“情节特别严重”的认定与宣告刑裁量，拘役、管制，均由外部规范或事实核定。

**适用说明。** 第334条之一构成要件为四要件合取，两档法定刑互斥；有期徒刑月数依第45条与第99条核定（6–36、36–84）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.HumanGeneticResourcesCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.HumanGeneticResourcesCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第334条之一.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-human-genetic-resources.json`](../../../data/semantic_coverage/criminal-human-genetic-resources.json)。
