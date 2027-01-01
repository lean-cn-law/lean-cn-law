## 《专利法》第八十一条：申请专利及办理其他手续的缴费义务

《中华人民共和国专利法》（cn_03_003，2020-10-17 修正，2021-06-01 施行）第八十一条：向国务院专利行政部门申请专利和办理其他手续，应当按照规定缴纳费用。

模块 `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentFees`，命名空间 `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentFees`。与既有 `Patent*` 各模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第81条 | 向国务院专利行政部门申请专利和办理其他手续成立时，须按照规定缴纳费用；未申请或未办理手续视为未触发。 | `art81_iff`, `art81_negated_iff`, `art81_edges` |

**未纳入本模块。** 申请、办理手续及规定费用数额的具体认定，由外部事实或有权解释核定。

**适用说明。** 采用强克莱尼条件规范模型 `condition.not.or consequence`；模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentFees`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentFees.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_003/articles/第081条.md`；全国覆盖登记见 [`data/semantic_coverage/patent-fees.json`](../../../data/semantic_coverage/patent-fees.json)。
