## 《人民调解法》第二十二条：调解方式、听取陈述、讲解疏导与提出解决方案

《中华人民共和国人民调解法》（cn_09_009，2010-08-28 通过，2011-01-01 施行）第二十二条规定调解员根据纠纷不同情况采取多种方式调解、充分听取陈述、讲解法律法规和国家政策、耐心疏导、在平等协商互谅互让基础上提出解决方案并帮助自愿达成调解协议。

模块 `CnLaw.Semantics.Procedural.PeopleMediation.MediationMethodsAndGuidance`，命名空间 `CnLaw.Semantics.Procedural.PeopleMediation.MediationMethodsAndGuidance`。与既有 `PeopleMediation` 模块不重复。采用集中版本族 `mediationFamily`（`.enacted2010`）。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第22条（六项要求） | 多种方式 ∧ 充分听取 ∧ 讲解政策法规 ∧ 耐心疏导 ∧ 提出方案 ∧ 帮助自愿达成协议 → 第22条要求成立。 | `art22_mediation_methods_and_guidance_iff`, `art22_mediation_methods_and_guidance_negated_iff`, `art22_mediation_methods_and_guidance_edges` |

**未纳入本模块。** 调解方式、听取陈述、讲解疏导及方案协议的认定，均由外部事实或有权解释核定；“可以采取多种方式”为方法裁量，按实际采取方式输入。

**适用说明。** 第22条为六项要求合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.PeopleMediation.MediationMethodsAndGuidance`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/MediationMethodsAndGuidance.lean --check-downstream`（生成 22 个候选：22 有效、0 无效；拦截 22/22，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_09_009/articles/第022条.md`；全国覆盖登记见 [`data/semantic_coverage/people-mediation-methods-guidance.json`](../../../data/semantic_coverage/people-mediation-methods-guidance.json)。
