# Legislative purpose: Anti-Telecom Fraud Law Art. 1

[中文](../../../topics/criminal/anti-telecom-fraud-purpose.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/Purpose.lean) · [Mapping](../../mapping/criminal/anti-telecom-fraud-purpose.md)

Article 1 of the Anti-Telecom and Online Fraud Law provides: 为了预防、遏制和惩治电信网络诈骗活动，加强反电信网络诈骗工作，保护公民和组织的合法权益，维护社会稳定和国家安全，根据宪法，制定本法。

## Sources and scope

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）.
- Distinct from the existing `AntiTelecomFraud` modules; no duplication.
- Not covered: the specific content and measurement standards of the legislative purposes.

## Boundaries proved by the model

- **Article 1**: prevents/contains/punishes fraud ∧ strengthens work ∧ protects rights ∧ maintains stability and national security.

## Examples and boundaries

- Four-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Social stability and national security”**: content.
2. **“Prevent, contain and punish”**: relationship.
3. **“In accordance with the Constitution”**: constitutional basis.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 1 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.Purpose` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.Purpose.lean --check-downstream` generated 13 candidates (13 valid, 0 invalid), killed 13/13 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
