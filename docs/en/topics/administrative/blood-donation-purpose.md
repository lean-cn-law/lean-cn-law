# Legislative purpose: Blood Donation Law Art. 1

[中文](../../../topics/administrative/blood-donation-purpose.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/BloodDonation/Purpose.lean) · [Mapping shard](../../mapping/administrative/blood-donation-purpose.md)

Article 1 of the Blood Donation Law provides that the Law is enacted to ensure the need for and safety of clinical blood use, protect the health of donors and recipients, promote the humanitarian spirit, and advance socialist material and spiritual civilisation.

## Source and scope

- PRC Blood Donation Law (`cn_04_032`, adopted 1997-12-29, effective 1998-10-01).
- Does not duplicate existing `BloodDonation` modules.
- Not included: realisation and specific findings on the four purposes.

## Boundary checked by the model

- **Art. 1**: ensures need and safety of clinical blood use ∧ protects health of donors and recipients ∧ promotes humanitarian spirit ∧ advances socialist material and spiritual civilisation.

## Examples and boundaries

- Holds when all four purposes hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Humanitarian spirit"**: role in interpretation.
2. **"Socialist material and spiritual civilisation"**: normative effect of purpose clauses.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 1 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Administrative.BloodDonation.Purpose`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/BloodDonation/Purpose.lean --check-downstream`: 13 candidates (13 valid, 0 invalid), 13/13 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
