# Criminal liability of staff for abuse of power, neglect of duty or malpractice: Anti-Telecom Fraud Law Art. 45

[中文](../../../topics/criminal/anti-telecom-fraud-staff-liability.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/StaffLiability.lean) · [Mapping](../../mapping/criminal/anti-telecom-fraud-staff-liability.md)

Article 45 of the Anti-Telecom and Online Fraud Law provides: 反电信网络诈骗工作有关部门、单位的工作人员滥用职权、玩忽职守、徇私舞弊，或者有其他违反本法规定行为，构成犯罪的，依法追究刑事责任。

## Sources and scope

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）.
- Distinct from the existing `AntiTelecomFraud` modules; no duplication.
- Not covered: the specific assessment of staff, violations and crime elements.

## Boundaries proved by the model

- **Article 45**: staff ∧ violation ∧ constitutes crime ∧ criminal liability pursued.

## Examples and boundaries

- Four-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Other violations of this Law”**: scope.
2. **“Constitutes a crime”**: interaction with the Criminal Law.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 45 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.StaffLiability` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.StaffLiability.lean --check-downstream` generated 14 candidates (14 valid, 0 invalid), killed 14/14 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
