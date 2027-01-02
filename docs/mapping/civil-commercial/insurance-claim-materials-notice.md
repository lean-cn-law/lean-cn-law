## 《保险法》第二十二条：索赔证明资料的提供与补正通知

《中华人民共和国保险法》（cn_03_010，2015-04-24 修正并施行）第二十二条规定索赔时投保人、被保险人或者受益人提供证明资料的义务，以及保险人对不完整资料的一次性补正通知义务。

模块 `CnLaw.Semantics.CivilCommercial.Insurance.ClaimMaterialsAndNotice`，命名空间 `CnLaw.Semantics.CivilCommercial.Insurance.ClaimMaterialsAndNotice`。与既有 `Insurance` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第22条第1款（提供证明资料） | 保险事故发生 ∧ 按照保险合同请求赔偿或者给付保险金 ∧ 提供其所能提供的有关证明和资料 → 第1款要求成立。 | `art22_claim_materials_iff`, `art22_claim_materials_negated_iff`, `art22_claim_materials_edges` |
| 第22条第2款（补正通知） | 保险人按照合同约定认为证明和资料不完整 ∧ 及时一次性通知补充提供 → 第2款要求成立。 | `art22_supplement_notice_iff`, `art22_supplement_notice_negated_iff`, `art22_supplement_notice_edges` |

**未纳入本模块。** 保险事故、请求、所能提供的证明资料、不完整之认为及及时一次性通知的认定，均由外部事实或有权解释核定。

**适用说明。** 分款建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.Insurance.ClaimMaterialsAndNotice`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Insurance/ClaimMaterialsAndNotice.lean --check-downstream`（生成 16 个候选：16 有效、0 无效；拦截 16/16，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_010/articles/第022条.md`；全国覆盖登记见 [`data/semantic_coverage/insurance-claim-materials-notice.json`](../../../data/semantic_coverage/insurance-claim-materials-notice.json)。
