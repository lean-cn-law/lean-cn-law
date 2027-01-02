# Complete and accurate transmission of transaction information: Anti-Telecom Fraud Law Art. 19

[中文](../../../topics/criminal/anti-telecom-fraud-transaction-info.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/TransactionInfo.lean) · [Mapping](../../mapping/criminal/anti-telecom-fraud-transaction-info.md)

Article 19 of the Anti-Telecom and Online Fraud Law provides: 银行业金融机构、非银行支付机构应当按照国家有关规定，完整、准确传输直接提供商品或者服务的商户名称、收付款客户名称及账号等交易信息，保证交易信息的真实、完整和支付全流程中的一致性。

## Sources and scope

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）.
- Distinct from the existing `AntiTelecomFraud` modules; no duplication.
- Not covered: the assessment of “State regulations”, “transaction information” and “consistency throughout the payment flow”.

## Boundaries proved by the model

- **Article 19**: bank/non-bank payment institution ∧ complete and accurate transmission ∧ authenticity, integrity and full-flow consistency.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Consistency throughout the payment flow”**: assessment.
2. **“Transaction information”**: scope.
3. **“State regulations”**: basis.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 19 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.TransactionInfo` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.TransactionInfo.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
