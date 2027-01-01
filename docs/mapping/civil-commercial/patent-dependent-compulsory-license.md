## 《专利法》第五十六条：实施依赖型专利的交叉强制许可

《中华人民共和国专利法》（cn_03_003，2020-10-17 修正，2021-06-01 施行）第五十六条分两款规定后一专利较前一专利具有显著经济意义的重大技术进步且实施依赖前一专利时，经后一专利权人申请可给予实施前一专利的强制许可；已给予实施前一专利强制许可时，经前一专利权人申请也可给予实施后一专利的强制许可。

模块 `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentDependentCompulsoryLicense`，命名空间 `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentDependentCompulsoryLicense`。与既有 `PatentCompulsoryLicense` 等模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第56条第1款 | 后一专利显著经济意义重大技术进步 ∧ 实施依赖前一专利 ∧ 后一专利权人申请时，可给予实施前一专利强制许可；前提不成立视为未触发。 | `art56_paragraph1_iff`, `art56_paragraph1_negated_iff`, `art56_paragraph1_edges` |
| 第56条第2款 | 已依前款给予实施前一专利强制许可 ∧ 前一专利权人申请时，可给予实施后一专利强制许可；前提不成立视为未触发。 | `art56_paragraph2_iff`, `art56_paragraph2_negated_iff`, `art56_paragraph2_edges` |

**未纳入本模块。** 显著经济意义重大技术进步、实施依赖、申请及许可行为的具体认定，由外部事实或有权解释核定；“可以”为授权性规范。

**适用说明。** 采用强克莱尼条件规范模型 `condition.not.or consequence`；模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentDependentCompulsoryLicense`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentDependentCompulsoryLicense.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_003/articles/第056条.md`；全国覆盖登记见 [`data/semantic_coverage/patent-dependent-compulsory-license.json`](../../../data/semantic_coverage/patent-dependent-compulsory-license.json)。
