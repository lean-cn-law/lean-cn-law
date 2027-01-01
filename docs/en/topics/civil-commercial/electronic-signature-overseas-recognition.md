# Equal legal effect of certificates issued by overseas electronic certification service providers: Electronic Signature Law Art. 26

[中文](../../../topics/civil-commercial/electronic-signature-overseas-recognition.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/ElectronicSignature/OverseasCertificateRecognition.lean) · [Mapping shard](../../mapping/civil-commercial/electronic-signature-overseas-recognition.md)

Article 26 of the Law provides that, upon approval, certificates issued abroad by overseas providers have the same legal effect as domestic certificates.

## Source and scope

- PRC Electronic Signature Law (`cn_03_019`, adopted 2004-08-28, amended 2019-04-23).
- Does not duplicate existing `ElectronicSignature` modules.
- Not included: specific findings on approval, agreements/reciprocity and equal effect.

## Boundary checked by the model

- **Art. 26**: not approved ∨ overseas certificate has same legal effect as domestic certificate.

## Examples and boundaries

- Holds where not approved or approved with equal effect; negated where approved without equal effect; undetermined where approval undetermined without equal effect.

## Questions for legal review

1. **"Relevant agreements or reciprocity"**: basis of approval.
2. **"Same legal effect"**: scope of effect.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 26 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.OverseasCertificateRecognition`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/OverseasCertificateRecognition.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
