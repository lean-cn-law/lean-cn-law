## 《人民调解法》第三十条：口头调解协议生效时间

《中华人民共和国人民调解法》（cn_09_009，2010-08-28 通过，2011-01-01 施行）第三十条：口头调解协议自各方当事人达成协议之日起生效。

模块 `CnLaw.Semantics.Procedural.PeopleMediation.OralAgreementEffectiveness`，命名空间 `CnLaw.Semantics.Procedural.PeopleMediation.OralAgreementEffectiveness`。与既有 `PeopleMediation` 模块不重复。采用集中版本族 `mediationFamily`（`.enacted2010`）。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第30条（口头协议生效） | 口头调解协议自各方当事人达成协议之日起生效 → 第30条要求成立。 | `art30_oral_agreement_effectiveness_iff`, `art30_oral_agreement_effectiveness_negated_iff`, `art30_oral_agreement_effectiveness_edges` |

**未纳入本模块。** 口头调解协议、各方达成协议之日及生效时点的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第30条为单一要件。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.PeopleMediation.OralAgreementEffectiveness`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/OralAgreementEffectiveness.lean --check-downstream`（生成 2 个候选：2 有效、0 无效；拦截 2/2，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_09_009/articles/第030条.md`；全国覆盖登记见 [`data/semantic_coverage/people-mediation-oral-agreement-effectiveness.json`](../../../data/semantic_coverage/people-mediation-oral-agreement-effectiveness.json)。
