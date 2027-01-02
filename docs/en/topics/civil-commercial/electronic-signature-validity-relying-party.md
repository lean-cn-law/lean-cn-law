# Complete and accurate certificate content during validity and relying party verification: Electronic Signature Law Art. 22

[中文](../../../topics/civil-commercial/electronic-signature-validity-relying-party.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/ElectronicSignature/ValidityAndRelyingPartyAccess.lean) · [Mapping shard](../../mapping/civil-commercial/electronic-signature-validity-relying-party.md)

Article 22 of the Law provides for completeness/accuracy during validity and relying-party verification.

## Source and scope

- PRC Electronic Signature Law (`cn_03_019`, adopted 2004-08-28, amended 2019-04-23).
- Does not duplicate existing `ElectronicSignature` modules.
- Not included: specific findings on completeness/accuracy and relying-party verification.

## Boundary checked by the model

- **Art. 22**: ensure complete/accurate during validity ∧ ensure relying party can verify or understand.

## Examples and boundaries

- Holds when both requirements hold; negated when either is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Relying party can verify or understand"**: technical means and disclosure.
2. **"Other relevant matters"**: scope.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 22 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.ValidityAndRelyingPartyAccess`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/ValidityAndRelyingPartyAccess.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
