## 《刑法》第二百一十条：盗窃、骗取增值税专用发票

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百一十条：盗窃增值税专用发票或者可以用于骗取出口退税、抵扣税款的其他发票的，依照本法第二百六十四条的规定定罪处罚。使用欺骗手段骗取增值税专用发票或者可以用于骗取出口退税、抵扣税款的其他发票的，依照本法第二百六十六条的规定定罪处罚。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.StealingInvoicesCrime` · 命名空间 `CnLaw.Semantics.CriminalStealingInvoices`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第210条第一款（盗窃发票） | 盗窃 ∧ 增值税专用发票或者可以用于骗取出口退税、抵扣税款的其他发票 → 依照第264条的规定定罪处罚。 | `art210_paragraph_one_elements_iff`, `art210_paragraph_one_elements_negated_iff`, `art210_paragraph_one_elements_edges` |
| 第210条第二款（骗取发票） | 使用欺骗手段 ∧ 骗取增值税专用发票或者可以用于骗取出口退税、抵扣税款的其他发票 → 依照第266条的规定定罪处罚。 | `art210_paragraph_two_elements_iff`, `art210_paragraph_two_elements_negated_iff`, `art210_paragraph_two_elements_edges` |

**未纳入本模块。** “盗窃”“使用欺骗手段骗取”“增值税专用发票或者可以用于骗取出口退税、抵扣税款的其他发票”的认定，第264条、第266条的定量标准与量刑，均由外部规范或事实核定。

**适用说明。** 第210条两款构成要件各为二要件合取，分别转致第264条（盗窃罪）与第266条（诈骗罪）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.StealingInvoicesCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/StealingInvoicesCrime.lean --check-downstream`（生成 12 个候选：12 有效、0 无效；拦截 12/12，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第210条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-stealing-invoices.json`](../../../data/semantic_coverage/criminal-stealing-invoices.json)。
