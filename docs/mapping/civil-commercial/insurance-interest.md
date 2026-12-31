## 《保险法》第三十一条：保险利益的人员范围与合同无效

《中华人民共和国保险法》（cn_03_010，2015-04-24 修正并施行）第三十一条分三款规定投保人具有保险利益的四类人员、被保险人同意的拟制保险利益及订立合同时无保险利益的合同无效。

模块 `CnLaw.Semantics.CivilCommercial.Insurance.InsuranceInterest`，命名空间 `CnLaw.Semantics.CivilCommercial.Insurance.InsuranceInterest`。与既有 `Insurance` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第31条第1款（法定保险利益人员） | 属于第(一)至(四)项所列人员之一 → 投保人对该人员具有保险利益。 | `art31_statutory_insurance_interest_iff`, `art31_statutory_insurance_interest_negated_iff`, `art31_statutory_insurance_interest_edges` |
| 第31条第2款（拟制保险利益） | 被保险人属于前款人员之外 ∧ 被保险人同意投保人为其订立合同 → 视为具有保险利益。 | `art31_deemed_insurance_interest_iff`, `art31_deemed_insurance_interest_negated_iff`, `art31_deemed_insurance_interest_edges` |
| 第31条第3款（合同无效） | 订立合同时 ∧ 投保人对被保险人不具有保险利益 → 合同无效。 | `art31_contract_void_for_lack_of_interest_iff`, `art31_contract_void_for_lack_of_interest_negated_iff`, `art31_contract_void_for_lack_of_interest_edges` |

**未纳入本模块。** 各项身份关系、同意及保险利益有无的具体认定，均由外部事实或有权解释核定。

**适用说明。** 分款建模。第1款采用四选一析取刻画四类人员；模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.Insurance.InsuranceInterest`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题，第1款引文核对含完整列举项）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Insurance/InsuranceInterest.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_010/articles/第031条.md`；全国覆盖登记见 [`data/semantic_coverage/insurance-interest.json`](../../../data/semantic_coverage/insurance-interest.json)。
