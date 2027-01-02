# Personal information protection, key protection and source verification: Anti-Telecom Fraud Law Art. 29

[中文](../../../topics/criminal/anti-telecom-fraud-personal-info.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/PersonalInfo.lean) · [Mapping](../../mapping/criminal/anti-telecom-fraud-personal-info.md)

Article 29 of the Anti-Telecom and Online Fraud Law provides: 个人信息处理者应当依照《中华人民共和国个人信息保护法》等法律规定，规范个人信息处理，加强个人信息保护，建立个人信息被用于电信网络诈骗的防范机制。履行个人信息保护职责的部门、单位对可能被电信网络诈骗利用的物流信息、交易信息、贷款信息、医疗信息、婚介信息等实施重点保护。公安机关办理电信网络诈骗案件，应当同时查证犯罪所利用的个人信息来源，依法追究相关人员和单位责任。

## Sources and scope

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）.
- Distinct from the existing `AntiTelecomFraud` modules; no duplication.
- Not covered: the assessment of “personal information processor”, “PIPL provisions” and “key-protected information types”.

## Boundaries proved by the model

- **Article 29 para. 1**: processor ∧ standardizes processing ∧ strengthens protection ∧ establishes prevention mechanism.
- **Article 29 para. 2 sentence 1**: responsible departments/units ∧ key protection of possibly exploited personal information.
- **Article 29 para. 2 sentence 2**: public security handles case ∧ verifies information source ∧ pursues liability.

## Examples and boundaries

- Each group is a conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Logistics, transaction, loan, medical, matchmaking information, etc.”**: scope.
2. **“Prevention mechanism”**: content.
3. **“Source of personal information used in crime”**: verification requirements.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 29 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.PersonalInfo` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.PersonalInfo.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
