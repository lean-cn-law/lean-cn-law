# Accuracy of electronic signature certificates and seven required contents: Electronic Signature Law Art. 21

[中文](../../../topics/civil-commercial/electronic-signature-certificate-contents.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/ElectronicSignature/CertificateContents.lean) · [Mapping shard](../../mapping/civil-commercial/electronic-signature-certificate-contents.md)

Article 21 of the Law provides for certificate accuracy and seven required contents.

## Source and scope

- PRC Electronic Signature Law (`cn_03_019`, adopted 2004-08-28, amended 2019-04-23).
- Does not duplicate existing `ElectronicSignature` modules.
- Not included: specific findings on accuracy and the seven contents.

## Boundary checked by the model

- **Accuracy**: certificate accurate and error-free.
- **Contents**: provider name, holder name, serial number, validity period, holder verification data, provider electronic signature, other content required by the competent department.

## Examples and boundaries

- Accuracy single requirement; contents conjunction of seven; three-valued propagation.

## Questions for legal review

1. **"Accurate and error-free"**: test of accuracy.
2. **"Other content required"**: scope of departmental rules.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 21 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.CertificateContents`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/CertificateContents.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
