## 《黑土地保护法》第六条：黑土地保护工作领导与协调机制

《中华人民共和国黑土地保护法》（cn_07_021，2022-06-24 通过，2022-08-01 施行）第六条分三款规定国务院和四省区人民政府加强领导统筹与负责、县级以上地方政府建立协调机制、乡镇政府协助组织实施与推广督促。

模块 `CnLaw.Semantics.Ecology.BlackSoil.GovernanceSystem`，命名空间 `CnLaw.Semantics.BlackSoil.GovernanceSystem`。与既有 `BlackSoil` 各模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第6条第1款 | 加强领导组织协调监督与统筹政策 ∧ 四省区对本行政区域黑土地数量质量生态环境负责 → 第1款要求成立。 | `art6_paragraph1_iff`, `art6_paragraph1_negated_iff`, `art6_paragraph1_edges` |
| 第6条第2款 | 建立协调机制 ∧ 加强协调指导 ∧ 明确工作责任 ∧ 推动工作落实 四项全部成立 → 第2款要求成立。 | `art6_paragraph2_iff`, `art6_paragraph2_negated_iff`, `art6_paragraph2_edges` |
| 第6条第3款 | 协助组织实施 ∧ 推广适宜措施 ∧ 督促履行义务 三项全部成立 → 第3款要求成立。 | `art6_paragraph3_iff`, `art6_paragraph3_negated_iff`, `art6_paragraph3_edges` |

**未纳入本模块。** 领导协调、责任落实及推广督促的具体认定，由外部事实或有权解释核定；“等有关部门”为不穷尽列举。

**适用说明。** 模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；未定只在可能影响结果时传播、不塌陷为否定。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Ecology.BlackSoil.GovernanceSystem`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/GovernanceSystem.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_07_021/articles/第006条.md`；全国覆盖登记见 [`data/semantic_coverage/black-soil-governance-system.json`](../../../data/semantic_coverage/black-soil-governance-system.json)。
