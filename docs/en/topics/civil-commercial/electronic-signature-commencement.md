# Commencement: Electronic Signature Law Art. 36

[中文](../../../topics/civil-commercial/electronic-signature-commencement.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/ElectronicSignature/Commencement.lean) · [Mapping shard](../../mapping/civil-commercial/electronic-signature-commencement.md)

Article 36 of the Law provides that the Law takes effect on 1 April 2005.

## Source and scope

- PRC Electronic Signature Law (`cn_03_019`, adopted 2004-08-28, amended 2019-04-23; consolidated text retains the original commencement provision).
- Does not duplicate existing `ElectronicSignature` modules.
- Not included: specific findings on effective date and taking effect.

## Boundary checked by the model

- **Art. 36**: effective date is 2005-04-01 ∧ Law takes effect on 2005-04-01.

## Examples and boundaries

- Holds where date is 2005-04-01 and taking-effect fact holds; 2005-03-31, 2005-04-02, 2006-04-01, 2019-04-23 negated; invalid dates fail closed.

## Questions for legal review

1. **"Effective from 1 April 2005"**: whether the date is included.
2. Relation between consolidated metadata effective date (2019-04-23) and original commencement provision.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 36 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.Commencement`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/Commencement.lean --check-downstream`: 14 candidates (14 valid, 0 invalid), 14/14 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
