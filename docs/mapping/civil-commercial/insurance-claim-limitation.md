## 《保险法》第二十六条：保险金请求的诉讼时效期间

《中华人民共和国保险法》（cn_03_010，2015-04-24 修正并施行）第二十六条规定人寿保险以外其他保险与寿险保险金请求的二年、五年诉讼时效期间及起算规则。

模块 `CnLaw.Semantics.CivilCommercial.Insurance.ClaimLimitationPeriods`，命名空间 `CnLaw.Semantics.CivilCommercial.Insurance.ClaimLimitationPeriods`。与既有 `Insurance` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第26条第1款（二年诉讼时效） | 人寿保险以外的其他保险 ∧ 被保险人或者受益人请求 ∧ 自其知道或者应当知道保险事故发生之日起未超过二年（`yearsSinceKnowingAccident ≤ 2`）→ 第1款要求成立。 | `art26_non_life_limitation_iff`, `art26_non_life_limitation_negated_iff`, `art26_non_life_limitation_edges` |
| 第26条第2款（五年诉讼时效） | 人寿保险 ∧ 被保险人或者受益人请求给付保险金 ∧ 自其知道或者应当知道保险事故发生之日起未超过五年（`yearsSinceKnowingAccident ≤ 5`）→ 第2款要求成立。 | `art26_life_limitation_iff`, `art26_life_limitation_negated_iff`, `art26_life_limitation_edges` |

**未纳入本模块。** 险种、请求主体、知道或者应当知道保险事故发生之日的认定，均由外部事实或有权解释核定；期间以精确整数年数（`Nat`）表达并检查 2/3 年与 5/6 年边界。

**适用说明。** 分款建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.Insurance.ClaimLimitationPeriods`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Insurance/ClaimLimitationPeriods.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_010/articles/第026条.md`；全国覆盖登记见 [`data/semantic_coverage/insurance-claim-limitation.json`](../../../data/semantic_coverage/insurance-claim-limitation.json)。
