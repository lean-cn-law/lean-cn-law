## 《专利法》第五十条：专利开放许可声明与撤回

《中华人民共和国专利法》（cn_03_003，2020-10-17 修正，2021-06-01 施行）第五十条分两款规定专利开放许可声明与公告、实用新型和外观设计专利权评价报告，以及开放许可声明的撤回与在先许可效力。

模块 `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentOpenLicenseDeclarations`，命名空间 `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentOpenLicenseDeclarations`。与既有 `PatentOpenLicense`（期限/公告日期计算）等模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第50条第1款前段 | 专利权人书面声明自愿许可并明确许可费支付方式和标准时，专利行政部门应予公告并实行开放许可；未声明视为未触发。 | `art50_paragraph1_license_iff`, `art50_paragraph1_license_negated_iff`, `art50_paragraph1_license_edges` |
| 第50条第1款后段 | 就实用新型、外观设计提出开放许可声明的，应提供专利权评价报告；未提出视为未触发。 | `art50_paragraph1_evaluation_report_iff`, `art50_paragraph1_evaluation_report_negated_iff`, `art50_paragraph1_evaluation_report_edges` |
| 第50条第2款 | 撤回开放许可声明的，须书面提出、由专利行政部门公告且不影响在先开放许可；未撤回视为未触发。 | `art50_paragraph2_iff`, `art50_paragraph2_negated_iff`, `art50_paragraph2_edges` |

**未纳入本模块。** 书面声明、许可费支付方式标准、公告及评价报告的具体认定，由外部事实或有权解释核定。

**适用说明。** 采用强克莱尼条件规范模型 `condition.not.or consequence`；模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentOpenLicenseDeclarations`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentOpenLicenseDeclarations.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_003/articles/第050条.md`；全国覆盖登记见 [`data/semantic_coverage/patent-open-license-declarations.json`](../../../data/semantic_coverage/patent-open-license-declarations.json)。
