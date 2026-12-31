# Prohibition of illegal devices/software and identification, blocking, reporting: Anti-Telecom Fraud Law Art. 14

[中文](../../../topics/criminal/anti-telecom-fraud-illegal-devices.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/IllegalDevices.lean) · [Mapping](../../mapping/criminal/anti-telecom-fraud-illegal-devices.md)

Article 14 of the Anti-Telecom and Online Fraud Law provides: 任何单位和个人不得非法制造、买卖、提供或者使用下列设备、软件：（一）电话卡批量插入设备；（二）具有改变主叫号码、虚拟拨号、互联网电话违规接入公用电信网络等功能的设备、软件；（三）批量账号、网络地址自动切换系统，批量接收提供短信验证、语音验证的平台；（四）其他用于实施电信网络诈骗等违法犯罪的设备、软件。电信业务经营者、互联网服务提供者应当采取技术措施，及时识别、阻断前款规定的非法设备、软件接入网络，并向公安机关和相关行业主管部门报告。

## Sources and scope

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）.
- Distinct from the existing `AntiTelecomFraud` modules; no duplication.
- Not covered: the specific assessment of the four device/software categories.

## Boundaries proved by the model

- **Article 14 para. 1**: any unit/individual ∧ illegal manufacture/sale/provision/use ∧ listed categories.
- **Article 14 para. 1 (1)–(4)**: disjunction of four categories.
- **Article 14 para. 2**: telecom/internet provider ∧ technical identification/blocking ∧ reports to public security and industry authority.

## Examples and boundaries

- Para. 1 and para. 2 are conjunctions; category scope is a disjunction.

## Questions for legal review

1. **“Bulk insertion devices”**: scope.
2. **“Virtual dialing, illegal internet telephone access”**: assessment.
3. **“Bulk SMS/voice verification platforms”**: scope.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 14 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.IllegalDevices` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.IllegalDevices.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
