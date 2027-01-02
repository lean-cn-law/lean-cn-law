# Advance payment and payment of the difference: Insurance Law Art. 25

[中文](../../../topics/civil-commercial/insurance-advance-payment-difference.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/Insurance/AdvancePaymentAndDifference.lean) · [Mapping shard](../../mapping/civil-commercial/insurance-advance-payment-difference.md)

Article 25 of the Insurance Law provides for advance payment where the amount cannot be determined within sixty days of receiving the claim and relevant materials, and for payment of the corresponding difference after the final determination.

## Source and scope

- PRC Insurance Law (`cn_03_010`, amended and effective 2015-04-24).
- The clauses are modeled separately and share the complete quotation of Art. 25.
- Not included: specific findings on facts and legal concepts; sixty days use exact integer days.

## Boundary checked by the model

- **Art. 25 first clause**: within sixty days (`daysSinceRequestAndMaterials ≤ 60`) ∧ amount cannot be determined ∧ pays in advance the determinable amount.
- **Art. 25 second clause**: final amount determined ∧ pays the corresponding difference.

## Examples and boundaries

- Sixty days: day 60 holds, day 61 negated; negated where the amount is determinable or no advance payment; undetermined when the rest hold and some condition is undetermined.
- Second clause holds when both requirements hold; negated when either is negated.

## Questions for legal review

1. **"Within sixty days"**: starting day and computation of the period.
2. **"Determinable amount"**: probative value of the available materials.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 25 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.Insurance.AdvancePaymentAndDifference`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Insurance/AdvancePaymentAndDifference.lean --check-downstream`: 17 candidates (17 valid, 0 invalid), 17/17 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
