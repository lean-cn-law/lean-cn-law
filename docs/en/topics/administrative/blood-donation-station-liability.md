# Liability of blood stations supplying non-compliant blood: Blood Donation Law Art. 21

[中文](../../../topics/administrative/blood-donation-station-liability.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/BloodDonation/BloodStationLiability.lean) · [Mapping shard](../../mapping/administrative/blood-donation-station-liability.md)

Article 21 of the Blood Donation Law provides for an order to correct, rectification and disciplinary sanctions in serious cases, and criminal liability where a crime is constituted, when a blood station violates the Law by supplying blood not meeting State standards to medical institutions.

## Source and scope

- PRC Blood Donation Law (`cn_04_032`, adopted 1997-12-29, effective 1998-10-01).
- The clauses are modeled separately and share the complete quotation of Art. 21.
- Not included: specific findings on the violation, blood standards, seriousness, transmission risk, disciplinary sanctions and criminal liability.

## Boundary checked by the model

- **General liability**: violation by blood station ∧ supplies non-compliant blood ∧ county-level or above health department orders correction.
- **Serious circumstances**: the above supply ∧ serious circumstances causing transmission or serious risk ∧ rectification ∧ disciplinary sanctions.
- **Criminal liability**: the above supply ∧ serious circumstances ∧ constitutes a crime ∧ criminal liability pursued.

## Examples and boundaries

- Holds when all conjunctive requirements hold; negated when any is negated; undetermined when partly undetermined.

## Questions for legal review

1. **"Blood not meeting State standards"**: scope of standards and testing.
2. **"Directly responsible persons in charge and other directly responsible persons"**: identification.
3. **"Constitutes a crime"**: link with relevant criminal offences.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 21 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Administrative.BloodDonation.BloodStationLiability`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/BloodDonation/BloodStationLiability.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
