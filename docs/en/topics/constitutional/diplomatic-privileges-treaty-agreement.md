# Priority of international treaties and diplomatic privileges agreements: Diplomatic Privileges Regulations Art. 27

[中文](../../../topics/constitutional/diplomatic-privileges-treaty-agreement.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/DiplomaticPrivileges/TreatyAndAgreementPriority.lean) · [Mapping shard](../../mapping/constitutional/diplomatic-privileges-treaty-agreement.md)

Article 27 of the Regulations provides in two paragraphs that where an international treaty or a diplomatic privileges and immunities agreement provides otherwise, the treaty or agreement provisions apply.

## Source and scope

- PRC Regulations on Diplomatic Privileges and Immunities (`cn_02_011`, adopted and effective 1986-09-05).
- The paragraphs are modeled separately without duplication.
- Not included: specific findings on treaty/agreement provisions, following them and reserved clauses.

## Boundary checked by the model

- **Art. 27(1)**: treaty provides otherwise ∧ follows treaty ∧ not a clause reserved by China.
- **Art. 27(2)**: diplomatic privileges and immunities agreement provides otherwise ∧ follows agreement provisions.

## Examples and boundaries

- Paragraph 1 holds when all three requirements hold; paragraph 2 when both hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Clauses reserved by China"**: identification and effect of reservations.
2. **"Diplomatic privileges and immunities agreements"**: relationship between bilateral agreements and treaties.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 27 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.TreatyAndAgreementPriority`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/TreatyAndAgreementPriority.lean --check-downstream`: 16 candidates (16 valid, 0 invalid), 16/16 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
