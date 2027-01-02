## 《人民调解法》第三十一条：调解协议法律约束力与履行监督

《中华人民共和国人民调解法》（cn_09_009，2010-08-28 通过，2011-01-01 施行）第三十一条规定经调解达成的调解协议具有法律约束力，当事人应当按照约定履行；人民调解委员会应当监督履行情况并督促履行约定义务。

模块 `CnLaw.Semantics.Procedural.PeopleMediation.AgreementBindingForceAndSupervision`，命名空间 `CnLaw.Semantics.Procedural.PeopleMediation.AgreementBindingForceAndSupervision`。与既有 `PeopleMediation` 模块不重复。采用集中版本族 `mediationFamily`（`.enacted2010`）。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第31条第1款（法律约束力） | 协议具有法律约束力 ∧ 当事人按约履行 → 第1款要求成立。 | `art31_binding_force_iff`, `art31_binding_force_negated_iff`, `art31_binding_force_edges` |
| 第31条第2款（履行监督） | 委员会监督履行情况 ∧ 督促当事人履行约定义务 → 第2款要求成立。 | `art31_supervision_iff`, `art31_supervision_negated_iff`, `art31_supervision_edges` |

**未纳入本模块。** 法律约束力、按约履行、监督及督促履行的具体认定，均由外部事实或有权解释核定。

**适用说明。** 分款建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.PeopleMediation.AgreementBindingForceAndSupervision`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/AgreementBindingForceAndSupervision.lean --check-downstream`（生成 12 个候选：12 有效、0 无效；拦截 12/12，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_09_009/articles/第031条.md`；全国覆盖登记见 [`data/semantic_coverage/people-mediation-binding-force-supervision.json`](../../../data/semantic_coverage/people-mediation-binding-force-supervision.json)。
