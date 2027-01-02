## 《乡村振兴促进法》第七十三条：不履行职责与违法行为的法律责任

《中华人民共和国乡村振兴促进法》（cn_05_060，2021-04-29 通过，2021-06-01 施行）第七十三条分两款：第1款规定各级人民政府及其有关部门在乡村振兴促进工作中不履行或者不正确履行职责的，依规追究责任并对直接责任人员给予处分；第2款规定违反有关农产品质量安全、生态环境保护、土地管理等法律法规的，由主管部门依法处罚，构成犯罪的依法追究刑事责任。

模块 `CnLaw.Semantics.Economic.RuralRevitalization.Liability`，命名空间 `CnLaw.Semantics.Economic.RuralRevitalization.Liability`。与既有 `RuralRevitalization` 各模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第73条第1款 | 不履行或不正确履行职责成立时，须依规追究责任 ∧ 依法给予处分；任一项后果不成立则否定；条件不成立视为未触发。 | `art73_paragraph1_iff`, `art73_paragraph1_negated_iff`, `art73_paragraph1_edges` |
| 第73条第2款 | 违反相关法律法规成立时，须由主管部门依法处罚；违反且构成犯罪成立时，须依法追究刑事责任。 | `art73_paragraph2_iff`, `art73_paragraph2_negated_iff`, `art73_paragraph2_edges` |

**未纳入本模块。** 不履行或不正确履行职责、违反法律法规、构成犯罪、责任追究、处分、处罚及刑事责任的认定，均由外部事实或有权解释核定；“等法律法规”为不穷尽列举。

**适用说明。** 采用强克莱尼条件规范模型 `condition.not.or consequence`：条件不成立视为未触发；条件成立而后果不成立为否定；未定仅在影响结果时传播、不塌陷为否定。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.RuralRevitalization.Liability`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/Liability.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_060/articles/第073条.md`；全国覆盖登记见 [`data/semantic_coverage/rural-revitalization-liability.json`](../../../data/semantic_coverage/rural-revitalization-liability.json)。
