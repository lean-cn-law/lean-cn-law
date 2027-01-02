## 《环境保护税法》第六条：税目税额与地方适用税额的确定

《中华人民共和国环境保护税法》（cn_05_049，2025-10-28 修正并施行文本）第六条分两款：第1款规定税目、税额依照所附《环境保护税税目税额表》执行；第2款规定应税大气污染物和水污染物具体适用税额的确定和调整程序，包括省级人民政府统筹考虑三项因素并在税额幅度内提出、报同级人大常委会决定、报全国人大常委会和国务院备案。

模块 `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxRates`，命名空间 `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxRates`。与既有 `EnvironmentalTaxDischarge` 等模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第6条第1款 | 税目 ∧ 税额 均依照所附《环境保护税税目税额表》执行 → 第1款要求成立。 | `art6_paragraph1_iff`, `art6_paragraph1_negated_iff`, `art6_paragraph1_edges` |
| 第6条第2款 | 省级政府提出 ∧ 三项考量因素 ∧ 税额幅度内 ∧ 同级人大常委会决定 ∧ 报全国人大常委会和国务院备案 七项全部成立 → 第2款要求成立。 | `art6_paragraph2_iff`, `art6_paragraph2_negated_iff`, `art6_paragraph2_edges` |

**未纳入本模块。** 税额幅度、三项考量因素及备案程序的具体认定，均由外部事实或有权解释核定；“省、自治区、直辖市人民政府”为提出主体，不另作主体类型门控。

**适用说明。** 模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；未定只在可能影响结果时传播、不塌陷为否定。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxRates`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxRates.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_049/articles/第006条.md`；全国覆盖登记见 [`data/semantic_coverage/environmental-tax-rates.json`](../../../data/semantic_coverage/environmental-tax-rates.json)。
