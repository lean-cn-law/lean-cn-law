# IoT card risk assessment, registration, resale transmission and monitoring: Anti-Telecom Fraud Law Art. 12

[中文](../../../topics/criminal/anti-telecom-fraud-iot-cards.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/IoTCards.lean) · [Mapping](../../mapping/criminal/anti-telecom-fraud-iot-cards.md)

Article 12 of the Anti-Telecom and Online Fraud Law provides: 电信业务经营者建立物联网卡用户风险评估制度，评估未通过的，不得向其销售物联网卡；严格登记物联网卡用户身份信息；采取有效技术措施限定物联网卡开通功能、使用场景和适用设备。单位用户从电信业务经营者购买物联网卡再将载有物联网卡的设备销售给其他用户的，应当核验和登记用户身份信息，并将销量、存量及用户实名信息传送给号码归属的电信业务经营者。电信业务经营者对物联网卡的使用建立监测预警机制。对存在异常使用情形的，应当采取暂停服务、重新核验身份和使用场景或者其他合同约定的处置措施。

## Sources and scope

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）.
- Distinct from the existing `AntiTelecomFraud` modules; no duplication.
- Not covered: the assessment of “risk assessment system”, “effective technical measures”, “abnormal usage” and “contractually agreed measures”.

## Boundaries proved by the model

- **Article 12 para. 1**: telecom operator ∧ five-way risk assessment and registration controls.
- **Article 12 para. 2**: unit-user resale four-way requirements.
- **Article 12 para. 3**: monitoring and abnormal disposal four-way requirements.

## Examples and boundaries

- Each group is a conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Risk assessment system”**: content.
2. **“Abnormal usage”**: assessment.
3. **“Contractually agreed measures”**: scope.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 12 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.IoTCards` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.IoTCards.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
