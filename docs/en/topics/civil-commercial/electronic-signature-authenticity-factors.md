# Factors to consider in reviewing authenticity of data messages as evidence: Electronic Signature Law Art. 8

[中文](../../../topics/civil-commercial/electronic-signature-authenticity-factors.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/ElectronicSignature/AuthenticityFactors.lean) · [Mapping shard](../../mapping/civil-commercial/electronic-signature-authenticity-factors.md)

Article 8 of the Law lists four factors for reviewing authenticity of data messages as evidence.

## Source and scope

- PRC Electronic Signature Law (`cn_03_019`, adopted 2004-08-28, amended 2019-04-23).
- Does not duplicate existing `ElectronicSignature` modules.
- Not included: specific findings on method reliability and other factors.

## Boundary checked by the model

- **Art. 8**: generating/storing/transmitting methods reliable ∧ integrity methods reliable ∧ sender methods reliable ∧ other relevant factors.

## Examples and boundaries

- Holds when all four hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Reliability"**: test.
2. **"Other relevant factors"**: scope of open-ended catch-all.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 8 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.AuthenticityFactors`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/AuthenticityFactors.lean --check-downstream`: 14 candidates (14 valid, 0 invalid), 14/14 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
