## 《社区矫正法》第四条：社区矫正对象的义务与权利保障

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：社区矫正对象应当依法接受社区矫正，服从监督管理。社区矫正工作应当依法进行，尊重和保障人权。社区矫正对象依法享有的人身权利、财产权利和其他权利不受侵犯，在就业、就学和享受社会保障等方面不受歧视。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.RightsAndObligations`，命名空间 `CnLaw.Semantics.CommunityCorrections.RightsAndObligations`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第4条第一款（社区矫正对象的义务） | 依法接受社区矫正 ∧ 服从监督管理 → 义务要求满足。 | `art4_object_obligations_iff`, `art4_object_obligations_negated_iff`, `art4_object_obligations_edges` |
| 第4条第二款第一句（依法进行、尊重和保障人权） | 社区矫正工作依法进行 ∧ 尊重和保障人权 → 工作要求满足。 | `art4_work_requirements_iff`, `art4_work_requirements_negated_iff`, `art4_work_requirements_edges` |
| 第4条第二款第二句（不受歧视） | 社区矫正对象 ∧ 在就业、就学或享受社会保障等方面 ∧ 未受歧视 → 不受歧视要求满足。 | `art4_non_discrimination_iff`, `art4_non_discrimination_negated_iff`, `art4_non_discrimination_edges` |

**未纳入本模块。** “社区矫正对象”“依法接受社区矫正”“服从监督管理”“依法进行”“尊重和保障人权”“受歧视”的认定与“人身权利、财产权利和其他权利不受侵犯”的原则宣示，均由外部规范或事实核定。

**适用说明。** 第4条第一款、第二款第一句、第二款第二句分别为二要件、二要件、三要件合取（其中“未受歧视”为否定要件）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.RightsAndObligations`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.RightsAndObligations.lean --check-downstream`（生成 22 个候选：22 有效、0 无效；拦截 22/22，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第004条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-rights-and-obligations.json`](../../../data/semantic_coverage/community-corrections-rights-and-obligations.json)。
