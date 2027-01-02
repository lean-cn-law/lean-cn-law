## 《计量法》第二十八条：不合格计量器具致伤亡或重大财产损失的刑事责任

《中华人民共和国计量法》（cn_05_005，2018-10-26 第五次修正施行）第二十八条：违反本法规定，制造、修理、销售的计量器具不合格，造成人身伤亡或者重大财产损失的，依照刑法有关规定，对个人或者单位直接责任人员追究刑事责任。

模块 `CnLaw.Semantics.Economic.Metrology.CriminalLiabilityForDefectiveInstruments`，命名空间 `CnLaw.Semantics.Economic.Metrology.CriminalLiabilityForDefectiveInstruments`。与既有 `Metrology` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第28条（刑事责任） | 违反本法规定 ∧ 制造修理销售不合格计量器具 ∧ 造成人身伤亡或重大财产损失 ∧ 依照刑法追究直接责任人员刑事责任 → 第28条要求成立。 | `art28_criminal_liability_iff`, `art28_criminal_liability_negated_iff`, `art28_criminal_liability_edges` |

**未纳入本模块。** 违规、器具不合格、伤亡或重大损失及追究刑责的具体认定，均由外部规范或事实核定。

**适用说明。** 第28条为四要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.Metrology.CriminalLiabilityForDefectiveInstruments`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Economic.Metrology.CriminalLiabilityForDefectiveInstruments.lean --check-downstream`（生成 14 个候选：14 有效、0 无效；拦截 14/14，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_005/articles/第028条.md`；全国覆盖登记见 [`data/semantic_coverage/metrology-criminal-defective-instruments.json`](../../../data/semantic_coverage/metrology-criminal-defective-instruments.json)。
