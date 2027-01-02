## 《人民调解法》第五条：司法行政部门指导与基层人民法院业务指导

《中华人民共和国人民调解法》（cn_09_009，2010-08-28 通过，2011-01-01 施行）第五条规定国务院司法行政部门指导全国人民调解工作、县级以上地方人民政府司法行政部门指导本行政区域人民调解工作，以及基层人民法院对人民调解委员会调解民间纠纷进行业务指导。

模块 `CnLaw.Semantics.Procedural.PeopleMediation.Guidance`，命名空间 `CnLaw.Semantics.Procedural.PeopleMediation.Guidance`。与既有 `PeopleMediation` 模块不重复。采用集中版本族 `mediationFamily`（`.enacted2010`）。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第5条第1款第一句（国务院司法行政部门） | 国务院司法行政部门指导全国工作 → 要求成立。 | `art5_national_guidance_iff`, `art5_national_guidance_negated_iff`, `art5_national_guidance_edges` |
| 第5条第1款第二句（县级以上地方司法行政部门） | 县级以上地方司法行政部门指导本行政区域工作 → 要求成立。 | `art5_local_guidance_iff`, `art5_local_guidance_negated_iff`, `art5_local_guidance_edges` |
| 第5条第2款（基层人民法院业务指导） | 基层人民法院对调解民间纠纷进行业务指导 → 要求成立。 | `art5_basic_court_guidance_iff`, `art5_basic_court_guidance_negated_iff`, `art5_basic_court_guidance_edges` |

**未纳入本模块。** 指导主体职责与业务指导内容的认定，均由外部事实或有权解释核定。

**适用说明。** 分款及分句建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.PeopleMediation.Guidance`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/Guidance.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_09_009/articles/第005条.md`；全国覆盖登记见 [`data/semantic_coverage/people-mediation-guidance.json`](../../../data/semantic_coverage/people-mediation-guidance.json)。
