## 《反电信网络诈骗法》第十九条：交易信息的完整准确传输与一致性

[《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）：银行业金融机构、非银行支付机构应当按照国家有关规定，完整、准确传输直接提供商品或者服务的商户名称、收付款客户名称及账号等交易信息，保证交易信息的真实、完整和支付全流程中的一致性。

模块 `CnLaw.Semantics.Criminal.AntiTelecomFraud.TransactionInfo`，命名空间 `CnLaw.Semantics.AntiTelecomFraud.TransactionInfo`。与既有 `AntiTelecomFraud` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第19条（交易信息完整准确传输） | 银行业金融机构、非银行支付机构 ∧ 按照国家有关规定完整、准确传输交易信息 ∧ 保证交易信息真实、完整和支付全流程一致性 → 第19条要求成立。 | `art19_transaction_info_iff`, `art19_transaction_info_negated_iff`, `art19_transaction_info_edges` |

**未纳入本模块。** “国家有关规定”“商户名称、收付款客户名称及账号等交易信息”“支付全流程中的一致性”的认定，均由外部规范或事实核定。

**适用说明。** 第19条为三要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.TransactionInfo`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.TransactionInfo.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_004/articles/第019条.md`；全国覆盖登记见 [`data/semantic_coverage/anti-telecom-fraud-transaction-info.json`](../../../data/semantic_coverage/anti-telecom-fraud-transaction-info.json)。
