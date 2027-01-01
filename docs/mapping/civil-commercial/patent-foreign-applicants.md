## 《专利法》第十七条：无住所外国主体在华申请专利的依据

《中华人民共和国专利法》（cn_03_003，2020-10-17 修正，2021-06-01 施行）第十七条：在中国没有经常居所或者营业所的外国人、外国企业或者外国其他组织在中国申请专利的，依照其所属国同中国签订的协议或者共同参加的国际条约，或者依照互惠原则，根据本法办理。

模块 `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentForeignApplicants`，命名空间 `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentForeignApplicants`。与既有 `Patent*` 各模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第17条 | 无经常居所或营业所的外国主体在华申请专利成立时，须依照协议、共同参加的国际条约或互惠原则 ∧ 根据本法办理；两项后果任一不成立的不成立。 | `art17_iff`, `art17_negated_iff`, `art17_edges` |

**未纳入本模块。** 外国人、外国企业、外国其他组织、经常居所或营业所、协议、国际条约及互惠原则的认定，由外部事实或有权解释核定；未申请情形不触发本款。

**适用说明。** 采用强克莱尼条件规范模型 `condition.not.or consequence`；模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentForeignApplicants`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentForeignApplicants.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_003/articles/第017条.md`；全国覆盖登记见 [`data/semantic_coverage/patent-foreign-applicants.json`](../../../data/semantic_coverage/patent-foreign-applicants.json)。
