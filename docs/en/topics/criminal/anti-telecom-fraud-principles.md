# Basic principles: Anti-Telecom Fraud Law Art. 4

[中文](../../../topics/criminal/anti-telecom-fraud-principles.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/Principles.lean) · [Mapping](../../mapping/criminal/anti-telecom-fraud-principles.md)

Article 4 of the Anti-Telecom and Online Fraud Law provides: 反电信网络诈骗工作坚持以人民为中心，统筹发展和安全；坚持系统观念、法治思维，注重源头治理、综合治理；坚持齐抓共管、群防群治，全面落实打防管控各项措施，加强社会宣传教育防范；坚持精准防治，保障正常生产经营活动和群众生活便利。

## Sources and scope

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）.
- Distinct from the existing `AntiTelecomFraud` modules; no duplication.
- Not covered: the specific content and measurement standards of the principles.

## Boundaries proved by the model

- **Article 4**: four-way conjunction of principles.

## Examples and boundaries

- Four-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Coordinating development and security”**: content.
2. **“Source governance and comprehensive governance”**: measures.
3. **“Precise prevention”**: assessment.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 4 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.Principles` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.Principles.lean --check-downstream` generated 14 candidates (14 valid, 0 invalid), killed 14/14 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
