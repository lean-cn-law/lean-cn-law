# Assessment, notice, payment periods and prohibition of illegal interference: Insurance Law Art. 23

[中文](../../../topics/civil-commercial/insurance-claim-assessment-payment.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/Insurance/ClaimAssessmentAndPayment.lean) · [Mapping shard](../../mapping/civil-commercial/insurance-claim-assessment-payment.md)

Article 23 of the Insurance Law provides for the insurer's prompt assessment of claims, the 30-day period for complex cases, notice of the assessment result, payment within 10 days after agreement, performance per agreed period, liability for untimely performance, and the prohibition of illegal interference and restriction of the right to obtain benefits.

## Source and scope

- PRC Insurance Law (`cn_03_010`, amended and effective 2015-04-24).
- The three paragraphs and their clauses are modeled separately; the several models of paragraph 1 share its complete quotation.
- Not included: specific findings on facts and legal concepts; 30 and 10 days use exact integer days.

## Boundary checked by the model

- **Art. 23(1)**: prompt assessment; assessment within 30 days where complex (unless the contract agrees otherwise); notice of result; payment within 10 days after agreement where liability attaches; performance per agreed period.
- **Art. 23(2)**: liability for loss where paragraph 1 duties are not performed in time.
- **Art. 23(3)**: no illegal interference with the insurer's performance and no restriction of the right to obtain benefits.

## Examples and boundaries

- Thirty days: day 30 holds, day 31 negated; ten days: day 10 holds, day 11 negated; complex-case deadline model negated where the contract agrees otherwise.
- Prohibitory rule: holds when there is no illegal interference and no restriction; negated when either exists.

## Questions for legal review

1. **"Promptly make an assessment"**: timeliness test.
2. **"Within 10 days after agreement"**: when the agreement is concluded and the starting day.
3. **"Illegal interference"**: scope of subjects and conduct.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 23 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.Insurance.ClaimAssessmentAndPayment`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Insurance/ClaimAssessmentAndPayment.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
