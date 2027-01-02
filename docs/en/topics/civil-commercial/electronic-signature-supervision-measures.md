# Specific management measures and supervision by the information industry department: Electronic Signature Law Art. 25

[中文](../../../topics/civil-commercial/electronic-signature-supervision-measures.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/ElectronicSignature/SupervisionAndMeasures.lean) · [Mapping shard](../../mapping/civil-commercial/electronic-signature-supervision-measures.md)

Article 25 of the Law provides for formulation of specific management measures and supervision according to law.

## Source and scope

- PRC Electronic Signature Law (`cn_03_019`, adopted 2004-08-28, amended 2019-04-23).
- Does not duplicate existing `ElectronicSignature` modules.
- Not included: specific findings on management measures and supervision.

## Boundary checked by the model

- **Art. 25**: formulate specific management measures ∧ implement supervision per law.

## Examples and boundaries

- Holds when both requirements hold; negated when either is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Specific management measures"**: form and content.
2. **"Supervision according to law"**: supervision methods.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 25 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.SupervisionAndMeasures`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/SupervisionAndMeasures.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
