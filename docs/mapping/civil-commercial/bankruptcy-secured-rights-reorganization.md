## 《企业破产法》第七十五条：重整期间担保权暂停行使与借款担保

《中华人民共和国企业破产法》（cn_03_020，2006-08-27 通过，2007-06-01 施行）第七十五条：在重整期间，对债务人的特定财产享有的担保权暂停行使。但是，担保物有损坏或者价值明显减少的可能，足以危害担保权人权利的，担保权人可以向人民法院请求恢复行使担保权。在重整期间，债务人或者管理人为继续营业而借款的，可以为该借款设定担保。

模块 `CnLaw.Semantics.CivilCommercial.Bankruptcy.SecuredRightsInReorganization`，命名空间 `CnLaw.Semantics.Bankruptcy.SecuredRightsInReorganization`。与既有 `Bankruptcy` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第75条第1款前句 | 重整期间 ∧ 对债务人特定财产担保权暂停行使 → 前句要求成立。 | `art75_suspension_iff`, `art75_suspension_negated_iff`, `art75_suspension_edges` |
| 第75条第1款但书 | 重整期间 ∧ 担保物有损坏或价值明显减少可能足以危害权利 ∧ 向法院请求恢复行使担保权 → 但书要求成立。 | `art75_restoration_request_iff`, `art75_restoration_request_negated_iff`, `art75_restoration_request_edges` |
| 第75条第2款 | 重整期间 ∧ 债务人或管理人为继续营业借款 ∧ 可为该借款设定担保 → 第75条第2款要求成立。 | `art75_borrowing_security_iff`, `art75_borrowing_security_negated_iff`, `art75_borrowing_security_edges` |

**未纳入本模块。** 重整期间、担保权暂停、担保物风险、恢复行使请求及继续营业借款担保的具体认定，均由外部规范或事实核定。

**适用说明。** 第75条分三部分核验，均为合取要件；“可以为该借款设定担保”的裁量性质入参说明。三处模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.Bankruptcy.SecuredRightsInReorganization`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.CivilCommercial.Bankruptcy.SecuredRightsInReorganization.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/enterprise_bankruptcy_law.md` 第七十五条；全国覆盖登记见 [`data/semantic_coverage/bankruptcy-secured-rights-reorganization.json`](../../../data/semantic_coverage/bankruptcy-secured-rights-reorganization.json)。
