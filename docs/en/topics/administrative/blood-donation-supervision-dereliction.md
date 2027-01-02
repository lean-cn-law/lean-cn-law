# Liability of health department staff for dereliction of duty: Blood Donation Law Art. 23

[中文](../../../topics/administrative/blood-donation-supervision-dereliction.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/BloodDonation/SupervisionDerelictionLiability.lean) · [Mapping shard](../../mapping/administrative/blood-donation-supervision-dereliction.md)

Article 23 of the Blood Donation Law provides that health administrative departments and their staff who derelict duties in supervising blood donation and use and cause serious consequences are pursued for criminal liability where a crime is constituted, and given administrative sanctions where no crime is constituted.

## Source and scope

- PRC Blood Donation Law (`cn_04_032`, adopted 1997-12-29, effective 1998-10-01).
- The clauses are modeled separately and share the complete quotation of Art. 23.
- Not included: specific findings on subject identity, dereliction, serious consequences, crime and sanctions.

## Boundary checked by the model

- **Criminal liability**: health department or staff ∧ dereliction ∧ causes serious consequences ∧ constitutes crime ∧ criminal liability pursued.
- **Administrative sanction**: health department or staff ∧ dereliction ∧ causes serious consequences ∧ no crime constituted ∧ administrative sanction given.

## Examples and boundaries

- Holds when all conjunctive requirements hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Dereliction in supervision"**: scope of duties and degree of fault.
2. **"Serious consequences"**: test.
3. **"No crime constituted"**: boundary with criminal offences.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 23 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Administrative.BloodDonation.SupervisionDerelictionLiability`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/BloodDonation/SupervisionDerelictionLiability.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
