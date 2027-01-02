# Definitions of electronic signature and data message: Electronic Signature Law Art. 2

[中文](../../../topics/civil-commercial/electronic-signature-definitions.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/ElectronicSignature/Definitions.lean) · [Mapping shard](../../mapping/civil-commercial/electronic-signature-definitions.md)

Article 2 of the Law defines electronic signature and data message.

## Source and scope

- PRC Electronic Signature Law (`cn_03_019`, adopted 2004-08-28, amended 2019-04-23).
- Does not duplicate existing `ElectronicSignature` modules.
- Not included: specific findings on electronic form, identity, recognition and means.

## Boundary checked by the model

- **Paragraph 1**: electronic data contained/attached in data message ∧ identifies signatory identity ∧ indicates recognition of content.
- **Paragraph 2**: information generated/sent/received/stored by electronic, optical, magnetic or similar means.

## Examples and boundaries

- Paragraph 1 is a conjunction of three; paragraph 2 single requirement; three-valued propagation.

## Questions for legal review

1. **"Identifies signatory identity"**: degree of identification.
2. **"Similar means"**: scope of means.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 2 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.Definitions`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/Definitions.lean --check-downstream`: 12 candidates (12 valid, 0 invalid), 12/12 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
