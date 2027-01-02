# False claims, intentionally caused accidents and fraudulent evidence: Insurance Law Art. 27

[中文](../../../topics/civil-commercial/insurance-false-claims-fraudulent-evidence.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/Insurance/FalseClaimsAndFraud.lean) · [Mapping shard](../../mapping/civil-commercial/insurance-false-claims-fraudulent-evidence.md)

Article 27 of the Insurance Law provides the consequences of falsely reporting an accident, intentionally causing an insurance accident and using forged or altered evidence, and the duty to return or compensate where any such act causes the insurer to pay benefits or incur expenses.

## Source and scope

- PRC Insurance Law (`cn_03_010`, amended and effective 2015-04-24).
- The four paragraphs and their clauses are modeled separately; the two models of paragraph 2 share its complete quotation.
- Not included: specific findings on facts and legal concepts; the substance of Art. 43 is not part of this model.

## Boundary checked by the model

- **Art. 27(1)**: no insurance accident ∧ falsely claims an accident ∧ claims indemnity or benefit → rescission and no premium refund.
- **Art. 27(2)**: intentionally causes accident → rescission and no liability; proviso: no premium refund outside Art. 43.
- **Art. 27(3)**: after the accident ∧ uses forged or altered evidence ∧ fabricates cause or exaggerates loss → no liability for the falsely reported part.
- **Art. 27(4)**: commits any act in the preceding three paragraphs ∧ causes the insurer to pay or incur expenses → return or compensate.

## Examples and boundaries

- Holds when all conjunctive requirements hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.
- Paragraph 2 proviso: negated where Art. 43 applies.

## Questions for legal review

1. **"Falsely claims" and "intentionally causes"**: proof of subjective elements.
- **"Falsely reported part"**: division of loss.
- **Art. 43**: exception to premium refund in intentionally caused accidents.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 27 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.Insurance.FalseClaimsAndFraud`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Insurance/FalseClaimsAndFraud.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
