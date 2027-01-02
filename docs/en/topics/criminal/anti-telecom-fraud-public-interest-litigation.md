# Public interest litigation by the People's Procuratorate: Anti-Telecom Fraud Law Art. 47

[中文](../../../topics/criminal/anti-telecom-fraud-public-interest-litigation.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/PublicInterestLitigation.lean) · [Mapping](../../mapping/criminal/anti-telecom-fraud-public-interest-litigation.md)

Article 47 of the Anti-Telecom and Online Fraud Law provides: 人民检察院在履行反电信网络诈骗职责中，对于侵害国家利益和社会公共利益的行为，可以依法向人民法院提起公益诉讼。

## Sources and scope

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）.
- Distinct from the existing `AntiTelecomFraud` modules; no duplication.
- Not covered: the specific assessment of the procuratorate, duties, public interest harm and standing.

## Boundaries proved by the model

- **Article 47**: People's Procuratorate ∧ in performance of duties ∧ conduct harming state or public interest ∧ may lawfully file public interest litigation.

## Examples and boundaries

- Four-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“People's Procuratorate”**: filing authority and level.
2. **“Harming national interests and public interests”**: standard for public interest harm.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 47 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.PublicInterestLitigation` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.PublicInterestLitigation.lean --check-downstream` generated 14 candidates (14 valid, 0 invalid), killed 14/14 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
