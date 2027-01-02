# Refusal notice and reasons: Insurance Law Art. 24

[中文](../../../topics/civil-commercial/insurance-refusal-notice.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/Insurance/RefusalNotice.lean) · [Mapping shard](../../mapping/civil-commercial/insurance-refusal-notice.md)

Article 24 of the Insurance Law provides that where, after assessment under Art. 23, a claim does not fall within insurance liability, the insurer shall, within three days of the assessment, issue a notice to the insured or beneficiary refusing indemnity or benefit and state the reasons.

## Source and scope

- PRC Insurance Law (`cn_03_010`, amended and effective 2015-04-24).
- Does not duplicate existing modules.
- Not included: specific findings on assessment, liability, notice and reasons; the three-day period uses exact integer days.

## Boundary checked by the model

- **Art. 24**: assessment under Art. 23 ∧ does not belong to insurance liability ∧ within three days (`daysSinceAssessment ≤ 3`) ∧ issues refusal notice ∧ states reasons.

## Examples and boundaries

- Day 3 holds, day 4 negated; negated when any of assessment, liability, notice or reasons is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Within three days of the assessment"**: starting day and method of service.
2. **"State the reasons"**: level of detail and supplementation.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 24 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.Insurance.RefusalNotice`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Insurance/RefusalNotice.lean --check-downstream`: 21 candidates (21 valid, 0 invalid), 21/21 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
