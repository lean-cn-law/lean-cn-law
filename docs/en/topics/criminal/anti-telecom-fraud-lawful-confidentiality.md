# Conduct according to law and confidentiality duties: Anti-Telecom Fraud Law Art. 5

[中文](../../../topics/criminal/anti-telecom-fraud-lawful-confidentiality.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/LawfulConfidentiality.lean) · [Mapping](../../mapping/criminal/anti-telecom-fraud-lawful-confidentiality.md)

Article 5 of the Anti-Telecom and Online Fraud Law provides: 反电信网络诈骗工作应当依法进行，维护公民和组织的合法权益。有关部门和单位、个人应当对在反电信网络诈骗工作过程中知悉的国家秘密、商业秘密和个人隐私、个人信息予以保密。

## Sources and scope

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）.
- Distinct from the existing `AntiTelecomFraud` modules; no duplication.
- Not covered: the assessment of “according to law”, “lawful rights”, “state secrets, commercial secrets, personal privacy and personal information”.

## Boundaries proved by the model

- **Article 5 para. 1**: conducted according to law ∧ safeguards rights.
- **Article 5 para. 2**: relevant departments/units/individuals ∧ knows secrets or personal info ∧ keeps confidential.

## Examples and boundaries

- Two-way and three-way conjunctions: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“According to law”**: basis.
2. **“Lawful rights”**: scope.
3. **“State secrets, commercial secrets, personal privacy and personal information”**: scope.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 5 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.LawfulConfidentiality` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.LawfulConfidentiality.lean --check-downstream` generated 16 candidates (16 valid, 0 invalid), killed 16/16 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
