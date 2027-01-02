# Health department supervision and Red Cross participation: Blood Donation Law Art. 4

[中文](../../../topics/administrative/blood-donation-supervision-red-cross.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/BloodDonation/SupervisionAndRedCross.lean) · [Mapping shard](../../mapping/administrative/blood-donation-supervision-red-cross.md)

Article 4 of the Blood Donation Law provides that health administrative departments of people's governments at county level and above supervise blood donation work, and that Red Cross societies at all levels participate in and promote blood donation work according to law.

## Source and scope

- PRC Blood Donation Law (`cn_04_032`, adopted 1997-12-29, effective 1998-10-01).
- The paragraphs are modeled separately without duplication.
- Not included: specific findings on administrative level, standing of the Red Cross, supervision and participation.

## Boundary checked by the model

- **Art. 4(1)**: county-level or above health department ∧ supervises blood donation work.
- **Art. 4(2)**: Red Cross societies at all levels ∧ participates in and promotes blood donation work per law.

## Examples and boundaries

- Holds when both requirements hold; negated when either is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Health administrative department"**: levels and division of duties.
2. **"Participate in and promote per law"**: legal limits on Red Cross promotion.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 4 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Administrative.BloodDonation.SupervisionAndRedCross`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/BloodDonation/SupervisionAndRedCross.lean --check-downstream`: 12 candidates (12 valid, 0 invalid), 12/12 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
