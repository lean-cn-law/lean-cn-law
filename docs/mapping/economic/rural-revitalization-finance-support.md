## 《乡村振兴促进法》第六十二条：专项资金与乡村振兴基金

《中华人民共和国乡村振兴促进法》（cn_05_060，2021-04-29 通过，2021-06-01 施行）第六十二条分三款：第1款规定县级以上人民政府设立的相关专项资金、基金应按规定加强对乡村振兴的支持；第2款规定国家支持以市场化方式设立乡村振兴基金，重点支持乡村产业发展和公共基础设施建设；第3款规定县级以上地方人民政府优化乡村营商环境、鼓励创新投融资方式、引导社会资本投向乡村。

模块 `CnLaw.Semantics.Economic.RuralRevitalization.FinanceSupport`，命名空间 `CnLaw.Semantics.Economic.RuralRevitalization.FinanceSupport`。与既有 `RuralRevitalization` 各模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第62条第1款 | 按规定管理使用专项资金、基金 ∧ 加强对乡村振兴的支持 → 第1款要求成立。 | `art62_paragraph1_iff`, `art62_paragraph1_negated_iff`, `art62_paragraph1_edges` |
| 第62条第2款 | 支持市场化设立基金 ∧ 重点支持乡村产业和公共基础设施 → 第2款要求成立。 | `art62_paragraph2_iff`, `art62_paragraph2_negated_iff`, `art62_paragraph2_edges` |
| 第62条第3款 | 优化乡村营商环境 ∧ 鼓励创新投融资方式 ∧ 引导社会资本投向乡村 → 第3款要求成立。 | `art62_paragraph3_iff`, `art62_paragraph3_negated_iff`, `art62_paragraph3_edges` |

**未纳入本模块。** 各项要求是否履行及“相关规定”“市场化方式”“重点支持”的认定，均由外部事实或有权解释核定；第1款拆分为按规定管理使用与加强支持两项合取，以保留“按照规定”要件。

**适用说明。** 模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；未定只在可能影响结果时传播、不塌陷为否定。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.RuralRevitalization.FinanceSupport`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/FinanceSupport.lean --check-downstream`（生成 22 个候选：22 有效、0 无效；拦截 22/22，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_060/articles/第062条.md`；全国覆盖登记见 [`data/semantic_coverage/rural-revitalization-finance-support.json`](../../../data/semantic_coverage/rural-revitalization-finance-support.json)。
