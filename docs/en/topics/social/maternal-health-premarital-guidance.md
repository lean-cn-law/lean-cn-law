# Premarital medical examination certificates, implementation measures/fee relief and medical guidance (Arts. 12, 13, 15): Maternal and Infant Health Care Law thematic batch

[中文](../../../topics/social/maternal-health-premarital-guidance.md) · [Lean model](../../../../CnLaw/Semantics/Social/MaternalInfantHealth/PremaritalAndMedicalGuidance.lean) · [Mapping shard](../../mapping/social/maternal-health-premarital-guidance.md)

This thematic batch covers Art. 12 marriage registration certificates, Art. 13 provincial government implementation measures and fee relief, and Art. 15 medical institution guidance, with 4 models in total.

## Source and scope

- PRC Maternal and Infant Health Care Law (`cn_06_011`, second amendment 2017-11-04, effective 2017-11-05).
- Does not duplicate existing `MaternalInfantHealth.*` modules, the in-flight Arts. 21/24 PR, or the Arts. 1–6 PR; covers 3 articles with 4 models.
- Not included: Arts. 34–36, 38, 39 left for later batches.

## Boundary checked by the model

- **Art. 12**: at marriage registration, parties shall hold a premarital medical examination certificate or a medical appraisal certificate; either suffices.
- **Art. 13(1)**: provincial-level government formulates implementation measures for the premarital medical examination system according to local conditions.
- **Art. 13(2)**: provincial-level government sets reasonable fee standards and grants reduction/exemption for remote/poverty areas or persons with genuine payment difficulty.
- **Art. 15**: medical institutions give medical guidance where serious disease or exposure to teratogens exists and pregnancy may endanger maternal life or seriously affect maternal health/fetal development.

## Examples and boundaries

- Conditional models are not triggered (established) where the actor or trigger is negated, negated where actor and premises hold but duty is not performed, and undetermined where facts are undetermined.
- Under Art. 12 either certificate suffices; both negated means negated; one undetermined and the other negated means undetermined.

## Questions for legal review

1. **Certificate types in Art. 12**: scope and validity of examination/appraisal certificates.
2. **"Reasonable fee standard" in Art. 13(2)**: criteria and fee items.
3. **Remote/poverty areas and "genuine payment difficulty"**: identification and relief extent.
4. **"Serious disease" and "teratogens" in Art. 15**: scope and content of medical guidance.

## Scope and validation

- The model proves the logical consequence of the conditions in Arts. 12, 13, 15 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Social.MaternalInfantHealth.PremaritalAndMedicalGuidance`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- All 4 models provide dual iff characterisations (`.established` and `.negated` via `*_negated_iff`).
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/MaternalInfantHealth/PremaritalAndMedicalGuidance.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
