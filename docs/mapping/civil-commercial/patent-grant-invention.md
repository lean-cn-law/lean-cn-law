## 《专利法》第三十九条：发明专利申请的授权决定、登记公告与生效

《中华人民共和国专利法》（cn_03_003，2020-10-17 修正，2021-06-01 施行）第三十九条：发明专利申请经实质审查没有发现驳回理由的，由国务院专利行政部门作出授予发明专利权的决定，发给发明专利证书，同时予以登记和公告。发明专利权自公告之日起生效。

模块 `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentGrantInvention`，命名空间 `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentGrantInvention`。与既有 `Patent*` 各模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第39条 | 实质审查无驳回理由时，须作出授权决定 ∧ 发给证书 ∧ 登记公告 ∧ 发明专利权自公告之日起生效；条件不成立视为未触发。 | `art39_iff`, `art39_negated_iff`, `art39_edges` |

**未纳入本模块。** 实质审查结果、决定、证书、登记公告及生效时点的认定，由外部事实或有权解释核定。

**适用说明。** 采用强克莱尼条件规范模型 `condition.not.or consequence`；模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentGrantInvention`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentGrantInvention.lean --check-downstream`（生成 18 个候选：18 有效、0 无效；拦截 18/18，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_003/articles/第039条.md`；全国覆盖登记见 [`data/semantic_coverage/patent-grant-invention.json`](../../../data/semantic_coverage/patent-grant-invention.json)。
