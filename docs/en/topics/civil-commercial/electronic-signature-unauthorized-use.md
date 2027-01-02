# Criminal and civil liability for forging, impersonating or misappropriating others' electronic signatures: Electronic Signature Law Art. 32

[中文](../../../topics/civil-commercial/electronic-signature-unauthorized-use.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/ElectronicSignature/UnauthorizedSignatureUse.lean) · [Mapping shard](../../mapping/civil-commercial/electronic-signature-unauthorized-use.md)

Article 32 of the Law provides for criminal and civil liability for the unauthorized use of others' electronic signatures.

## Source and scope

- PRC Electronic Signature Law (`cn_03_019`, adopted 2004-08-28, amended 2019-04-23).
- Does not duplicate existing `ElectronicSignature` modules.
- Not included: specific findings on the three conducts, crime elements, loss and civil liability.

## Boundary checked by the model

- **Three conducts**: forging, impersonating or misappropriating others' electronic signatures — any one.
- **Criminal liability**: no crime ∨ criminal liability pursued when crime constituted.
- **Civil liability**: no loss ∨ civil liability borne per law.

## Examples and boundaries

- Holds if any conduct holds; negated if all negated.
- Conditional criminal and civil liability models follow three-valued semantics.

## Questions for legal review

1. **"Forge, impersonate, misappropriate"**: boundaries.
2. **"Criminal liability if a crime is constituted"**: interface with crimes.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 32 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.UnauthorizedSignatureUse`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/UnauthorizedSignatureUse.lean --check-downstream`: 22 candidates (22 valid, 0 invalid), 22/22 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
