# Limitation periods for insurance benefit claims: Insurance Law Art. 26

[中文](../../../topics/civil-commercial/insurance-claim-limitation.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/Insurance/ClaimLimitationPeriods.lean) · [Mapping shard](../../mapping/civil-commercial/insurance-claim-limitation.md)

Article 26 of the Insurance Law prescribes a two-year limitation period for insurance other than life insurance and a five-year period for life insurance, both running from the date the claimant knew or should have known of the insurance accident.

## Source and scope

- PRC Insurance Law (`cn_03_010`, amended and effective 2015-04-24).
- The paragraphs are modeled separately without duplication.
- Not included: specific findings on the type of insurance, claimant and date of knowledge; the period uses exact integer years.

## Boundary checked by the model

- **Art. 26(1)**: insurance other than life insurance ∧ claim by insured or beneficiary ∧ `yearsSinceKnowingAccident ≤ 2`.
- **Art. 26(2)**: life insurance ∧ claim for benefit by insured or beneficiary ∧ `yearsSinceKnowingAccident ≤ 5`.

## Examples and boundaries

- Paragraph 1: year 2 holds, year 3 negated; paragraph 2: year 5 holds, year 6 negated.
- Negated where the type of insurance or claimant is negated; undetermined when partly undetermined.

## Questions for legal review

1. **"Date of knowing or should have known of the accident"**: finding and proof of the starting fact.
2. **Computation of years**: suspension, interruption and last-day rules.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 26 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.Insurance.ClaimLimitationPeriods`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Insurance/ClaimLimitationPeriods.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
