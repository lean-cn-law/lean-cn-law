# Principles for conducting and participating in sports activities: Sports Law Art. 9

[中文](../../../topics/administrative/sports-activity-principles.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/ActivityPrinciples.lean) · [Mapping](../../mapping/administrative/sports-activity-principles.md)

Article 9 of the Sports Law provides: 开展和参加体育活动，应当遵循依法合规、诚实守信、尊重科学、因地制宜、勤俭节约、保障安全的原则。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of participants and the six principles.

## Boundaries proved by the model

- **Article 9**: conduct/participate in sports activities ∧ lawfulness and compliance ∧ honesty and good faith ∧ respect for science ∧ adaptation to local conditions ∧ diligence and thrift ∧ safety.

## Examples and boundaries

- Seven-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Adaptation to local conditions” and “diligence and thrift”**: standards of judgment.
2. **“Ensuring safety”**: interaction with safety obligation provisions.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 9 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.ActivityPrinciples` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.ActivityPrinciples.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
