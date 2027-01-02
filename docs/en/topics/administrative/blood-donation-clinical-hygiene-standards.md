# Hygiene standards for packaging, storage and transport of clinical blood: Blood Donation Law Art. 12

[中文](../../../topics/administrative/blood-donation-clinical-hygiene-standards.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/BloodDonation/ClinicalBloodHygieneStandards.lean) · [Mapping shard](../../mapping/administrative/blood-donation-clinical-hygiene-standards.md)

Article 12 of the Blood Donation Law requires the packaging, storage and transport of clinical blood to comply with State hygiene standards and requirements.

## Source and scope

- PRC Blood Donation Law (`cn_04_032`, adopted 1997-12-29, effective 1998-10-01).
- Does not duplicate existing `BloodDonation` modules.
- Not included: specific findings on hygiene standards and requirements.

## Boundary checked by the model

- **Art. 12**: packaging ∧ storage ∧ transport all comply with State hygiene standards and requirements.

## Examples and boundaries

- Holds when all three stages hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"State hygiene standards and requirements"**: specific instruments and applicable versions.
2. **"Transport"**: regulatory interface for cross-regional transport.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 12 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Administrative.BloodDonation.ClinicalBloodHygieneStandards`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/BloodDonation/ClinicalBloodHygieneStandards.lean --check-downstream`: 10 candidates (10 valid, 0 invalid), 10/10 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
