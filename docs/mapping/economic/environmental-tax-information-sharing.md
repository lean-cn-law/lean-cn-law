## 《环境保护税法》第十五条：涉税信息共享与工作配合

《中华人民共和国环境保护税法》（cn_05_049，2025-10-28 修正并施行文本）第十五条分三款规定：生态环境主管部门和税务机关建立涉税信息共享平台和工作配合机制；生态环境主管部门定期向税务机关交送排污许可、排放数据、环境违法和行政处罚等环境保护信息；税务机关定期向生态环境主管部门交送纳税申报、税款入库、减免税额、欠缴税款和风险疑点等涉税信息。

模块 `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxInformationSharing`，命名空间 `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxInformationSharing`。与既有 `EnvironmentalTaxDischarge` 等模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第15条第1款 | 建立共享平台 ∧ 建立工作配合机制 → 第1款要求成立。 | `art15_paragraph1_iff`, `art15_paragraph1_negated_iff`, `art15_paragraph1_edges` |
| 第15条第2款 | 排污许可 ∧ 污染物排放数据 ∧ 环境违法信息 ∧ 受行政处罚信息 均定期交送 → 第2款要求成立。 | `art15_paragraph2_iff`, `art15_paragraph2_negated_iff`, `art15_paragraph2_edges` |
| 第15条第3款 | 纳税申报 ∧ 税款入库 ∧ 减免税额 ∧ 欠缴税款 ∧ 风险疑点 均定期交送 → 第3款要求成立。 | `art15_paragraph3_iff`, `art15_paragraph3_negated_iff`, `art15_paragraph3_edges` |

**未纳入本模块。** 共享平台、工作配合机制、信息范围及“定期”频率的认定，由外部事实或有权解释核定；“等环境保护相关信息”“等环境保护税涉税信息”为不穷尽列举。

**适用说明。** 模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；未定只在可能影响结果时传播、不塌陷为否定。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxInformationSharing`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxInformationSharing.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_049/articles/第015条.md`；全国覆盖登记见 [`data/semantic_coverage/environmental-tax-information-sharing.json`](../../../data/semantic_coverage/environmental-tax-information-sharing.json)。
