## 《刑法》第一百零一条：总则对其他有刑罚规定的法律的适用

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百零一条：本法总则适用于其他有刑罚规定的法律，但是其他法律有特别规定的除外。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.GeneralPartApplicabilityCrime` · 命名空间 `CnLaw.Semantics.CriminalGeneralPartApplicability`。与既有总则模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第101条（总则适用与其他法律特别规定两档） | 其他有刑罚规定的法律 ∧ 无特别规定 → 适用本法总则；其他有刑罚规定的法律 ∧ 有特别规定 → 适用其他法律特别规定；两档互斥。 | `art101_applicability_tiers_iff`, `art101_applicability_tiers_negated_iff`, `art101_applicability_tiers_exclusive`, `art101_applicability_tiers_edges` |

**未纳入本模块。** “其他有刑罚规定的法律”“特别规定”的认定，其他法律中刑罚规定的效力与冲突解决，均由外部规范或事实核定。

**适用说明。** 第101条“适用本法总则”与“其他法律特别规定”两档以“其他法律有特别规定”划分（两档互斥）。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.GeneralPartApplicabilityCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/GeneralPartApplicabilityCrime.lean --check-downstream`（生成 13 个候选：13 有效、0 无效；拦截 13/13，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第101条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-general-part-applicability.json`](../../../data/semantic_coverage/criminal-general-part-applicability.json)。
