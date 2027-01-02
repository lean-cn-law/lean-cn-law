## 《保险法》第三十条：格式条款的解释规则

《中华人民共和国保险法》（cn_03_010，2015-04-24 修正并施行）第三十条规定采用保险人提供的格式条款时，有争议条款按通常理解解释，有两种以上解释时作出有利于被保险人和受益人的解释。

模块 `CnLaw.Semantics.CivilCommercial.Insurance.StandardTermsInterpretation`，命名空间 `CnLaw.Semantics.CivilCommercial.Insurance.StandardTermsInterpretation`。与既有 `Insurance` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第30条第一句（通常理解解释） | 采用保险人提供的格式条款 ∧ 对合同条款有争议 ∧ 按照通常理解予以解释 → 第一句要求成立。 | `art30_ordinary_understanding_iff`, `art30_ordinary_understanding_negated_iff`, `art30_ordinary_understanding_edges` |
| 第30条第二句（有利于被保险人和受益人的解释） | 采用保险人提供的格式条款 ∧ 对合同条款有两种以上解释 ∧ 人民法院或者仲裁机构作出有利于被保险人和受益人解释 → 第二句要求成立。 | `art30_favorable_interpretation_iff`, `art30_favorable_interpretation_negated_iff`, `art30_favorable_interpretation_edges` |

**未纳入本模块。** 格式条款、争议、通常理解解释、两种以上解释及有利解释的具体认定，均由外部事实或有权解释核定。

**适用说明。** 分句建模，两句共用第30条完整引文。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.Insurance.StandardTermsInterpretation`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Insurance/StandardTermsInterpretation.lean --check-downstream`（生成 18 个候选：18 有效、0 无效；拦截 18/18，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_010/articles/第030条.md`；全国覆盖登记见 [`data/semantic_coverage/insurance-standard-terms-interpretation.json`](../../../data/semantic_coverage/insurance-standard-terms-interpretation.json)。
