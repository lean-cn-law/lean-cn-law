## 《人民调解法》第十二条：村民委员会、居民委员会和企业事业单位提供办公条件与工作经费

《中华人民共和国人民调解法》（cn_09_009，2010-08-28 通过，2011-01-01 施行）第十二条规定村民委员会、居民委员会和企业事业单位应当为人民调解委员会开展工作提供办公条件和必要的工作经费。

模块 `CnLaw.Semantics.Procedural.PeopleMediation.OfficeConditionsAndFunding`，命名空间 `CnLaw.Semantics.Procedural.PeopleMediation.OfficeConditionsAndFunding`。与既有 `PeopleMediation` 模块不重复。采用集中版本族 `mediationFamily`（`.enacted2010`）。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第12条（办公条件与经费） | 提供办公条件 ∧ 提供必要工作经费 → 第12条要求成立。 | `art12_office_conditions_and_funding_iff`, `art12_office_conditions_and_funding_negated_iff`, `art12_office_conditions_and_funding_edges` |

**未纳入本模块。** 提供主体、办公条件及必要工作经费的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第12条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.PeopleMediation.OfficeConditionsAndFunding`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/OfficeConditionsAndFunding.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_09_009/articles/第012条.md`；全国覆盖登记见 [`data/semantic_coverage/people-mediation-office-conditions-funding.json`](../../../data/semantic_coverage/people-mediation-office-conditions-funding.json)。
