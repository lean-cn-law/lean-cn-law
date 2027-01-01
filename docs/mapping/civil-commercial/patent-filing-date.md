## 《专利法》第二十八条：申请日的确定

《中华人民共和国专利法》（cn_03_003，2020-10-17 修正，2021-06-01 施行）第二十八条：国务院专利行政部门收到专利申请文件之日为申请日。如果申请文件是邮寄的，以寄出的邮戳日为申请日。

模块 `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentFilingDate`，命名空间 `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentFilingDate`。与既有 `Patent*` 各模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第28条 | 收到申请文件之日为申请日 ∧ 邮寄以寄出邮戳日为申请日 两项均成立 → 第28条申请日规则要求成立。 | `art28_iff`, `art28_negated_iff`, `art28_edges` |

**未纳入本模块。** 收到日、是否邮寄、寄出邮戳日及邮戳不清时的处理，由外部事实或有权解释核定。

**适用说明。** 模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；未定只在可能影响结果时传播、不塌陷为否定。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentFilingDate`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentFilingDate.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_003/articles/第028条.md`；全国覆盖登记见 [`data/semantic_coverage/patent-filing-date.json`](../../../data/semantic_coverage/patent-filing-date.json)。
