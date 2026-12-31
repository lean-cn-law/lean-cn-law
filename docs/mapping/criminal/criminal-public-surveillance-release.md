## 《刑法》第四十条：管制期满宣布解除管制

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四十条：被判处管制的犯罪分子，管制期满，执行机关应即向本人和其所在单位或者居住地的群众宣布解除管制。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.PublicSurveillanceReleaseCrime` · 命名空间 `CnLaw.Semantics.CriminalPublicSurveillanceRelease`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第40条（管制期满宣布解除管制） | 被判处管制的犯罪分子 ∧ 管制期满 ∧ 执行机关向本人和其所在单位或者居住地的群众宣布解除管制 → 第40条解除管制的要求获得满足。 | `art40_release_announcement_iff`, `art40_release_announcement_negated_iff`, `art40_release_announcement_edges` |

**未纳入本模块。** “被判处管制的犯罪分子”“管制期满”“执行机关”“所在单位或者居住地的群众”的认定，第38条管制期限与第39条管制期间义务，均由外部规范或事实核定。

**适用说明。** 第40条解除管制宣布要件为三要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PublicSurveillanceReleaseCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PublicSurveillanceReleaseCrime.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第040条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-public-surveillance-release.json`](../../../data/semantic_coverage/criminal-public-surveillance-release.json)。
