# Specific measures for using electronic signatures/data messages in governmental and other social activities: Electronic Signature Law Art. 35

[中文](../../../topics/civil-commercial/electronic-signature-government-measures.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/ElectronicSignature/GovernmentElectronicSignatureMeasures.lean) · [Mapping shard](../../mapping/civil-commercial/electronic-signature-government-measures.md)

Article 35 of the Law provides that the State Council or prescribed departments may formulate specific measures.

## Source and scope

- PRC Electronic Signature Law (`cn_03_019`, adopted 2004-08-28, amended 2019-04-23).
- Does not duplicate existing `ElectronicSignature` modules.
- Not included: specific findings on bodies and content; "may" is permissive.

## Boundary checked by the model

- **Art. 35**: State Council or prescribed departments formulate measures per Law.

## Examples and boundaries

- Single requirement: established / negated / undetermined.

## Questions for legal review

1. **"Departments prescribed by the State Council"**: scope.
2. **"Governmental and other social activities"**: scope.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 35 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.GovernmentElectronicSignatureMeasures`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/GovernmentElectronicSignatureMeasures.lean --check-downstream`: 2 candidates (2 valid, 0 invalid), 2/2 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
