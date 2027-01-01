## 《环境保护税法》第十四条：征收管理体制

《中华人民共和国环境保护税法》（cn_05_049，2025-10-28 修正并施行文本）第十四条分三款规定：税务机关依照税收征收管理法和本法征收管理；生态环境主管部门依照本法和有关环境保护法律法规负责污染物监测管理；县级以上地方人民政府建立分工协作工作机制、加强征收管理并保障税款及时足额入库。

模块 `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxAdministration`，命名空间 `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxAdministration`。与既有 `EnvironmentalTaxDischarge` 等模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第14条第1款 | 税务机关征收管理 ∧ 依照税收征收管理法 ∧ 依照本法 三项全部成立 → 第1款要求成立。 | `art14_paragraph1_iff`, `art14_paragraph1_negated_iff`, `art14_paragraph1_edges` |
| 第14条第2款 | 生态环境主管部门负责监测管理 ∧ 依照本法和有关环境保护法律法规 → 第2款要求成立。 | `art14_paragraph2_iff`, `art14_paragraph2_negated_iff`, `art14_paragraph2_edges` |
| 第14条第3款 | 建立分工协作机制 ∧ 加强征收管理 ∧ 保障税款及时足额入库 → 第3款要求成立。 | `art14_paragraph3_iff`, `art14_paragraph3_negated_iff`, `art14_paragraph3_edges` |

**未纳入本模块。** 征收管理、监测管理、协作机制的具体认定及“有关规定”“有关环境保护法律法规”的范围，由外部事实或有权解释核定；税务机关、生态环境主管部门及县级以上地方人民政府为责任主体，不另作主体类型门控。

**适用说明。** 模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；未定只在可能影响结果时传播、不塌陷为否定。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxAdministration`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxAdministration.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_049/articles/第014条.md`；全国覆盖登记见 [`data/semantic_coverage/environmental-tax-administration.json`](../../../data/semantic_coverage/environmental-tax-administration.json)。
