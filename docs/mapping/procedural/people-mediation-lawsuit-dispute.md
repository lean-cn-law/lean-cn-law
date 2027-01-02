## 《人民调解法》第三十二条：就调解协议履行或内容发生争议的起诉权

《中华人民共和国人民调解法》（cn_09_009，2010-08-28 通过，2011-01-01 施行）第三十二条规定达成调解协议后当事人之间就调解协议履行或内容发生争议的，一方当事人可以向人民法院提起诉讼。

模块 `CnLaw.Semantics.Procedural.PeopleMediation.LawsuitOnAgreementDispute`，命名空间 `CnLaw.Semantics.Procedural.PeopleMediation.LawsuitOnAgreementDispute`。与既有 `PeopleMediation` 模块不重复。采用集中版本族 `mediationFamily`（`.enacted2010`）。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第32条（争议起诉权） | 未发生履行或内容争议 ∨ 一方可向人民法院起诉 → 第32条要求成立。 | `art32_lawsuit_on_agreement_dispute_iff`, `art32_lawsuit_on_agreement_dispute_negated_iff`, `art32_lawsuit_on_agreement_dispute_edges` |

**未纳入本模块。** 履行或内容争议及起诉权的具体认定，均由外部事实或有权解释核定；“可以”为授权性规范。

**适用说明。** 第32条为条件式。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.PeopleMediation.LawsuitOnAgreementDispute`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/LawsuitOnAgreementDispute.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_09_009/articles/第032条.md`；全国覆盖登记见 [`data/semantic_coverage/people-mediation-lawsuit-dispute.json`](../../../data/semantic_coverage/people-mediation-lawsuit-dispute.json)。
