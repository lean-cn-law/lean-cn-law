## 《红十字会法》第三十条：施行日期

《中华人民共和国红十字会法》（cn_06_009，2017-02-24 修订，2017-05-08 施行）第三十条：本法自2017年5月8日起施行。

模块 `CnLaw.Semantics.Social.RedCrossSociety.Commencement`，命名空间 `CnLaw.Semantics.Social.RedCrossSociety.Commencement`。与既有 `RedCrossSociety` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第30条（施行日期） | 施行日期有效且为 2017 年 5 月 8 日（`Ymd` 精确核对 `valid ∧ year=2017 ∧ month=5 ∧ day=8`）∧ 本法自该日起施行 → 第30条要求成立。 | `art30_commencement_iff`, `art30_commencement_negated_iff`, `art30_commencement_edges` |

**未纳入本模块。** 施行日期之外的具体施行效果，均由外部事实或有权解释核定。边界算例涵盖 2017-05-08、2017-05-09、2017-05-07、2018-05-08。

**适用说明。** 第30条为日期与施行事实合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Social.RedCrossSociety.Commencement`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/Commencement.lean --check-downstream`（生成 15 个候选：15 有效、0 无效；拦截 15/15，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_06_009/articles/第030条.md`；全国覆盖登记见 [`data/semantic_coverage/red-cross-commencement.json`](../../../data/semantic_coverage/red-cross-commencement.json)。
