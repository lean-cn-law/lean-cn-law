# Third-party certification services for electronic signatures: Electronic Signature Law Art. 16

[中文](../../../topics/civil-commercial/electronic-signature-third-party-certification.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/ElectronicSignature/ThirdPartyCertification.lean) · [Mapping shard](../../mapping/civil-commercial/electronic-signature-third-party-certification.md)

Article 16 of the Law provides that where third-party certification is required, lawfully established electronic certification service providers provide the service.

## Source and scope

- PRC Electronic Signature Law (`cn_03_019`, adopted 2004-08-28, amended 2019-04-23).
- Does not duplicate existing `ElectronicSignature` modules.
- Not included: specific findings on whether certification is required and lawful establishment.

## Boundary checked by the model

- **Art. 16**: not require third-party certification ∨ certification provided by lawfully established provider.

## Examples and boundaries

- Holds where no certification required or required and provided by lawful provider; negated where required but not so provided; undetermined where requirement undetermined and not so provided.

## Questions for legal review

1. **"Lawfully established"**: licensing conditions in later articles.
2. **"Electronic certification service provider"**: scope.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 16 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.ThirdPartyCertification`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/ThirdPartyCertification.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
