# Monitoring of abnormal accounts and suspicious transactions, unified system and information use limits: Anti-Telecom Fraud Law Art. 18

[中文](../../../topics/criminal/anti-telecom-fraud-bank-monitoring.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/BankMonitoring.lean) · [Mapping](../../mapping/criminal/anti-telecom-fraud-bank-monitoring.md)

Article 18 of the Anti-Telecom and Online Fraud Law provides: 银行业金融机构、非银行支付机构应当对银行账户、支付账户及支付结算服务加强监测，建立完善符合电信网络诈骗活动特征的异常账户和可疑交易监测机制。中国人民银行统筹建立跨银行业金融机构、非银行支付机构的反洗钱统一监测系统，会同国务院公安部门完善与电信网络诈骗犯罪资金流转特点相适应的反洗钱可疑交易报告制度。对监测识别的异常账户和可疑交易，银行业金融机构、非银行支付机构应当根据风险情况，采取核实交易情况、重新核验身份、延迟支付结算、限制或者中止有关业务等必要的防范措施。银行业金融机构、非银行支付机构依照第一款规定开展异常账户和可疑交易监测时，可以收集异常客户互联网协议地址、网卡地址、支付受理终端信息等必要的交易信息、设备位置信息。上述信息未经客户授权，不得用于反电信网络诈骗以外的其他用途。

## Sources and scope

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）.
- Distinct from the existing `AntiTelecomFraud` modules; no duplication.
- Not covered: the assessment of monitoring mechanisms, preventive measures and information types.

## Boundaries proved by the model

- **Article 18 para. 1**: bank/non-bank payment institution ∧ strengthens monitoring ∧ establishes monitoring mechanism.
- **Article 18 para. 2**: PBOC coordinates ∧ unified cross-institution system ∧ improves suspicious transaction reporting.
- **Article 18 para. 3**: bank/non-bank payment institution ∧ identifies abnormal/suspicious transactions ∧ takes necessary risk-based measures.
- **Article 18 para. 4**: bank/non-bank payment institution ∧ collects necessary information under para. 1 ∧ no other use without authorization.

## Examples and boundaries

- All four paragraphs are three-way conjunctions.

## Questions for legal review

1. **“Abnormal account and suspicious transaction monitoring mechanism”**: standards.
2. **“Necessary preventive measures”**: forms and proportionality.
3. **“Necessary transaction and device location information”**: scope.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 18 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.BankMonitoring` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.BankMonitoring.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
