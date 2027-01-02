# Compliance, international principles and charter legality: Red Cross Law Art. 4

[中文](../../../topics/social/red-cross-compliance-charter.md) · [Lean model](../../../../CnLaw/Semantics/Social/RedCrossSociety/ComplianceAndCharter.lean) · [Mapping shard](../../mapping/social/red-cross-compliance-charter.md)

Article 4 of the Red Cross Law provides that the Red Cross Society of China observes the Constitution and laws, follows the fundamental principles of the International Red Cross and Red Crescent Movement, acts under the Geneva Conventions and the Charter independently, and that the National Congress formulates or amends the Charter according to law without conflicting with the Constitution and laws.

## Source and scope

- PRC Red Cross Law (`cn_06_009`, revised 2017-02-24, effective 2017-05-08).
- The paragraphs are modeled separately without duplication.
- Not included: specific findings on compliance, principles, conventions and Charter, independence and conflict.

## Boundary checked by the model

- **Art. 4(1)**: observes Constitution and laws ∧ follows fundamental principles ∧ acts per Geneva Conventions and Charter ∧ works independently.
- **Art. 4(2)**: National Congress formulates or amends the Charter according to law ∧ Charter does not conflict with Constitution and laws.

## Examples and boundaries

- Paragraph 1 holds when all four requirements hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.
- Paragraph 2 is negated where the Charter conflicts.

## Questions for legal review

1. **"Work independently"**: relationship with government supervision.
2. **"Charter shall not conflict with the Constitution and laws"**: review mechanism.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 4 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Social.RedCrossSociety.ComplianceAndCharter`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/ComplianceAndCharter.lean --check-downstream`: 20 candidates (20 valid, 0 invalid), 20/20 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
