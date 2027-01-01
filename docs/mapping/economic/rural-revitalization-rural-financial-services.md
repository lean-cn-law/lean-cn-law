## 《乡村振兴促进法》第六十五条：农村金融服务体系

《中华人民共和国乡村振兴促进法》（cn_05_060，2021-04-29 通过，2021-06-01 施行）第六十五条分四款规定国家农村金融服务体系与普惠金融、政策性金融机构支农、商业银行支农任务以及农村中小金融机构本地化服务要求。

模块 `CnLaw.Semantics.Economic.RuralRevitalization.RuralFinancialServices`，命名空间 `CnLaw.Semantics.Economic.RuralRevitalization.RuralFinancialServices`。与既有 `RuralRevitalization` 各模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第65条第1款 | 四项农村金融服务体系与政策任务全部成立 → 第1款要求成立。 | `art65_paragraph1_iff`, `art65_paragraph1_negated_iff`, `art65_paragraph1_edges` |
| 第65条第2款 | 政策性金融机构在业务范围内提供信贷支持和其他金融服务 ∧ 加大支持力度 → 第2款要求成立。 | `art65_paragraph2_iff`, `art65_paragraph2_negated_iff`, `art65_paragraph2_edges` |
| 第65条第3款 | 结合职能定位与业务优势 ∧ 创新产品模式 ∧ 扩大覆盖面 ∧ 增加信贷规模 ∧ 提供金融服务 五项全部成立 → 第3款要求成立。 | `art65_paragraph3_iff`, `art65_paragraph3_negated_iff`, `art65_paragraph3_edges` |
| 第65条第4款 | 主要服务本地农业农村农民 ∧ 当年新增可贷资金主要用于当地农业农村发展 → 第4款要求成立。 | `art65_paragraph4_iff`, `art65_paragraph4_negated_iff`, `art65_paragraph4_edges` |

**未纳入本模块。** 各项任务是否履行，以及“多层次、广覆盖、可持续”“普惠金融”“主要”“本地农业农村农民”等内容的认定，均由外部事实或有权解释核定；第4款“农村商业银行、农村合作银行、农村信用社等农村中小金融机构”为不穷尽列举，不另作主体类型门控。

**适用说明。** 模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；未定只在可能影响结果时传播、不塌陷为否定。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.RuralRevitalization.RuralFinancialServices`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/RuralFinancialServices.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_060/articles/第065条.md`；全国覆盖登记见 [`data/semantic_coverage/rural-revitalization-rural-financial-services.json`](../../../data/semantic_coverage/rural-revitalization-rural-financial-services.json)。
