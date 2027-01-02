# Definitions of electronic signatory, relying party, certificate, creation data and verification data: Electronic Signature Law Art. 34

[中文](../../../topics/civil-commercial/electronic-signature-terms.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/ElectronicSignature/Terms.lean) · [Mapping shard](../../mapping/civil-commercial/electronic-signature-terms.md)

Article 34 of the Law defines five terms: electronic signatory, relying party, electronic signature certificate, creation data and verification data.

## Source and scope

- PRC Electronic Signature Law (`cn_03_019`, adopted 2004-08-28, amended 2019-04-23).
- Does not duplicate existing `ElectronicSignature` modules or the Art. 2 definitions module.
- Not included: specific findings on the five terms.

## Boundary checked by the model

- **Art. 34**: all five definitions match this Article.

## Examples and boundaries

- Holds when all five hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Reliably linked"**: degree of reliability.
2. **"Including codes, passwords, algorithms or public keys"**: scope of verification data.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 34 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.Terms`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/Terms.lean --check-downstream`: 18 candidates (18 valid, 0 invalid), 18/18 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
