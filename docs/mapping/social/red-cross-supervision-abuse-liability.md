## 《红十字会法》第二十八条：政府有关部门及其工作人员滥用职权等的责任

《中华人民共和国红十字会法》（cn_06_009，2017-02-24 修订，2017-05-08 施行）第二十八条规定各级人民政府有关部门及其工作人员在实施监督管理中滥用职权、玩忽职守、徇私舞弊的处分责任与刑事责任。

模块 `CnLaw.Semantics.Social.RedCrossSociety.SupervisionAbuseLiability`，命名空间 `CnLaw.Semantics.Social.RedCrossSociety.SupervisionAbuseLiability`。与既有 `RedCrossSociety` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第28条处分责任 | 政府有关部门及其工作人员 ∧ （滥用职权 ∨ 玩忽职守 ∨ 徇私舞弊）∧ 对直接负责的主管人员和其他直接责任人员依法给予处分 → 处分责任要求成立。 | `art28_disciplinary_sanction_iff`, `art28_disciplinary_sanction_negated_iff`, `art28_disciplinary_sanction_edges` |
| 第28条刑事责任 | 政府有关部门及其工作人员 ∧ （滥用职权 ∨ 玩忽职守 ∨ 徇私舞弊）∧ 构成犯罪 ∧ 依法追究刑事责任 → 刑事责任要求成立。 | `art28_criminal_liability_iff`, `art28_criminal_liability_negated_iff`, `art28_criminal_liability_edges` |

**未纳入本模块。** 主体、滥用职权、玩忽职守、徇私舞弊、处分、构成犯罪与追究刑事责任的具体认定，均由外部事实或有权解释核定。

**适用说明。** 分句建模，共用第28条完整引文；三类行为以析取刻画。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Social.RedCrossSociety.SupervisionAbuseLiability`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/SupervisionAbuseLiability.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_06_009/articles/第028条.md`；全国覆盖登记见 [`data/semantic_coverage/red-cross-supervision-abuse-liability.json`](../../../data/semantic_coverage/red-cross-supervision-abuse-liability.json)。
