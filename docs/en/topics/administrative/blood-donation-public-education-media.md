# Public education and media public-interest publicity: Blood Donation Law Art. 5

[中文](../../../topics/administrative/blood-donation-public-education-media.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/BloodDonation/PublicEducationAndMedia.lean) · [Mapping shard](../../mapping/administrative/blood-donation-public-education-media.md)

Article 5 of the Blood Donation Law provides that governments at all levels take measures to publicise the significance of blood donation, popularise scientific knowledge and educate on preventing bloodborne diseases, and that news media conduct public-interest blood donation publicity.

## Source and scope

- PRC Blood Donation Law (`cn_04_032`, adopted 1997-12-29, effective 1998-10-01).
- The paragraphs are modeled separately without duplication.
- Not included: specific findings on government measures, education content and media publicity.

## Boundary checked by the model

- **Art. 5(1)**: governments take measures ∧ widely publicise significance ∧ popularise scientific knowledge ∧ educate on preventing bloodborne diseases.
- **Art. 5(2)**: news media ∧ conducts public-interest blood donation publicity.

## Examples and boundaries

- Holds when all conjunctive requirements hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Public-interest publicity"**: test and duration requirements.
2. **"Education on preventing and controlling bloodborne diseases"**: scope.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 5 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Administrative.BloodDonation.PublicEducationAndMedia`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/BloodDonation/PublicEducationAndMedia.lean --check-downstream`: 20 candidates (20 valid, 0 invalid), 20/20 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
