## 《船舶吨税法》第十三条：先行申报担保与担保财产范围

《中华人民共和国船舶吨税法》（cn_05_051，2017-12-27 通过，2018-07-01 施行）第十三条：应税船舶到达港口前，经海关核准先行申报并办结出入境手续的，应税船舶负责人应当向海关提供与其依法履行吨税缴纳义务相适应的担保；应税船舶到达港口后，依照本法规定向海关申报纳税。下列财产、权利可以用于担保：（一）人民币、可自由兑换货币；（二）汇票、本票、支票、债券、存单；（三）银行、非银行金融机构的保函；（四）海关依法认可的其他财产、权利。

模块 `CnLaw.Semantics.Economic.TonnageTax.AdvanceDeclarationAndGuarantee`，命名空间 `CnLaw.Semantics.Economic.TonnageTax.AdvanceDeclarationAndGuarantee`。与既有 `TonnageTax` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第13条第1款 | 经核准先行申报并办结手续 ∧ 提供相适应担保 ∧ 到港后依法申报纳税 → 第13条第1款要求成立。 | `art13_advance_declaration_guarantee_iff`, `art13_advance_declaration_guarantee_negated_iff`, `art13_advance_declaration_guarantee_edges` |
| 第13条第2款 | 财产权利属于列举四类之一 → 可用于担保；四项均不成立 → 不可用于担保。 | `art13_guarantee_collateral_iff`, `art13_guarantee_collateral_negated_iff`, `art13_guarantee_collateral_edges` |

**未纳入本模块。** 先行申报核准、担保充分性、到港申报及各担保财产权利的具体认定，均由外部规范或事实核定。

**适用说明。** 第13条分两款核验：第1款三要件合取；第2款四类择一析取。两处模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.TonnageTax.AdvanceDeclarationAndGuarantee`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Economic.TonnageTax.AdvanceDeclarationAndGuarantee.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_051/articles/第013条.md`；全国覆盖登记见 [`data/semantic_coverage/tonnage-tax-advance-guarantee.json`](../../../data/semantic_coverage/tonnage-tax-advance-guarantee.json)。
