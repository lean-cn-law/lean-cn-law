## 《刑法》第九十条：民族自治地方的变通或者补充规定

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第九十条：民族自治地方不能全部适用本法规定的，可以由自治区或者省的人民代表大会根据当地民族的政治、经济、文化的特点和本法规定的基本原则，制定变通或者补充的规定，报请全国人民代表大会常务委员会批准施行。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.EthnicAutonomyAdaptationCrime` · 命名空间 `CnLaw.Semantics.CriminalEthnicAutonomyAdaptation`。与既有总则模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第90条（变通或者补充规定） | 民族自治地方不能全部适用本法规定 ∧ 由自治区或者省的人民代表大会制定变通或者补充的规定 ∧ 报请全国人民代表大会常务委员会批准施行 → 变通或者补充规定施行。 | `art90_adaptation_iff`, `art90_adaptation_negated_iff`, `art90_adaptation_edges` |

**未纳入本模块。** “不能全部适用本法规定”“自治区或者省的人民代表大会”“当地民族的政治、经济、文化的特点”“变通或者补充的规定”“批准施行”的认定，本法的批准施行程序，均由外部规范或事实核定。

**适用说明。** 第90条变通或者补充规定的要件为三要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.EthnicAutonomyAdaptationCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/EthnicAutonomyAdaptationCrime.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第090条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-ethnic-autonomy-adaptation.json`](../../../data/semantic_coverage/criminal-ethnic-autonomy-adaptation.json)。
