## 《乡村振兴促进法》第六十六条：农业保险体系

《中华人民共和国乡村振兴促进法》（cn_05_060，2021-04-29 通过，2021-06-01 施行）第六十六条分两款：第1款规定国家建立健全多层次农业保险体系、完善政策性农业保险制度、鼓励商业性保险公司开展农业保险业务、支持农民和农业经营主体依法开展互助合作保险；第2款规定县级以上人民政府采取保费补贴等措施，支持保险机构适当增加保险品种、扩大覆盖面并促进农业保险发展。

模块 `CnLaw.Semantics.Economic.RuralRevitalization.AgriculturalInsurance`，命名空间 `CnLaw.Semantics.Economic.RuralRevitalization.AgriculturalInsurance`。与既有 `RuralRevitalization` 各模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第66条第1款 | 四项农业保险体系与政策任务全部成立 → 第1款要求成立。 | `art66_paragraph1_iff`, `art66_paragraph1_negated_iff`, `art66_paragraph1_edges` |
| 第66条第2款 | 采取保费补贴等措施 ∧ 支持增加品种 ∧ 扩大覆盖面 ∧ 促进发展 四项全部成立 → 第2款要求成立。 | `art66_paragraph2_iff`, `art66_paragraph2_negated_iff`, `art66_paragraph2_edges` |

**未纳入本模块。** 各项任务是否履行及“多层次”“政策性农业保险”“适当”“覆盖面”的认定，均由外部事实或有权解释核定；“保费补贴等措施”为不穷尽列举。

**适用说明。** 模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；未定只在可能影响结果时传播、不塌陷为否定。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.RuralRevitalization.AgriculturalInsurance`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/AgriculturalInsurance.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_060/articles/第066条.md`；全国覆盖登记见 [`data/semantic_coverage/rural-revitalization-agricultural-insurance.json`](../../../data/semantic_coverage/rural-revitalization-agricultural-insurance.json)。
