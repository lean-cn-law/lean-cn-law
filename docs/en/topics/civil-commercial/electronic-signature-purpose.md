# Purpose: Electronic Signature Law Art. 1

[中文](../../../topics/civil-commercial/electronic-signature-purpose.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/ElectronicSignature/Purpose.lean) · [Mapping shard](../../mapping/civil-commercial/electronic-signature-purpose.md)

Article 1 of the Electronic Signature Law states three purposes: standardising conduct, establishing legal effect and safeguarding rights.

## Source and scope

- PRC Electronic Signature Law (`cn_03_019`, adopted 2004-08-28, amended 2019-04-23, original commencement in Art. 36).
- Does not duplicate existing `ElectronicSignature` modules.
- Not included: specific findings on the three purposes.

## Boundary checked by the model

- **Art. 1**: standardise conduct ∧ establish legal effect ∧ safeguard rights.

## Examples and boundaries

- Holds when all three hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Electronic signature conduct"**: object of regulation.
2. **"Legal effect"**: meaning of effect.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 1 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.Purpose`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/Purpose.lean --check-downstream`: 9 candidates (9 valid, 0 invalid), 9/9 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
