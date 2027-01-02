# Definition of telecom network fraud: Anti-Telecom Fraud Law Art. 2

[中文](../../../topics/criminal/anti-telecom-fraud-definition.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/Definition.lean) · [Mapping](../../mapping/criminal/anti-telecom-fraud-definition.md)

Article 2 of the Anti-Telecom and Online Fraud Law provides: 本法所称电信网络诈骗，是指以非法占有为目的，利用电信网络技术手段，通过远程、非接触等方式，诈骗公私财物的行为。

## Sources and scope

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）.
- Distinct from the existing `AntiTelecomFraud/AccountOpening` and `AntiTelecomFraud` modules; no duplication.
- Not covered: the assessment of “illegal possession purpose”, “telecom network technical means”, “remote or non-contact means” and “defrauding property”.

## Boundaries proved by the model

- **Article 2**: illegal possession purpose ∧ telecom network technical means ∧ remote/non-contact means ∧ defrauds property.

## Examples and boundaries

- Four-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Purpose of illegal possession”**: assessment.
2. **“Telecom network technical means”**: scope.
3. **“Remote or non-contact means”**: definition.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 2 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.Definition` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.Definition.lean --check-downstream` generated 14 candidates (14 valid, 0 invalid), killed 14/14 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
