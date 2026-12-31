## 《红十字会法》第四条：守法遵章与国际原则、章程制定与合法性

《中华人民共和国红十字会法》（cn_06_009，2017-02-24 修订，2017-05-08 施行）第四条分两款规定中国红十字会遵守宪法法律、遵循国际红十字和红新月运动基本原则、依照日内瓦公约和章程独立自主开展工作，以及全国会员代表大会制定修改章程且章程不得与宪法法律相抵触。

模块 `CnLaw.Semantics.Social.RedCrossSociety.ComplianceAndCharter`，命名空间 `CnLaw.Semantics.Social.RedCrossSociety.ComplianceAndCharter`。与既有 `RedCrossSociety` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第4条第1款（守法与国际原则） | 遵守宪法法律 ∧ 遵循国际红十字和红新月运动基本原则 ∧ 依照日内瓦公约及其附加议定书和章程 ∧ 独立自主开展工作 → 第1款要求成立。 | `art4_compliance_and_principles_iff`, `art4_compliance_and_principles_negated_iff`, `art4_compliance_and_principles_edges` |
| 第4条第2款（章程制定与合法性） | 全国会员代表大会依法制定或者修改章程 ∧ 章程不与宪法法律相抵触 → 第2款要求成立。 | `art4_charter_formulation_iff`, `art4_charter_formulation_negated_iff`, `art4_charter_formulation_edges` |

**未纳入本模块。** 守法、国际原则、公约与章程、独立自主、代表大会制定修改章程及章程抵触的具体认定，均由外部事实或有权解释核定。

**适用说明。** 分款建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Social.RedCrossSociety.ComplianceAndCharter`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/ComplianceAndCharter.lean --check-downstream`（生成 20 个候选：20 有效、0 无效；拦截 20/20，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_06_009/articles/第004条.md`；全国覆盖登记见 [`data/semantic_coverage/red-cross-compliance-charter.json`](../../../data/semantic_coverage/red-cross-compliance-charter.json)。
