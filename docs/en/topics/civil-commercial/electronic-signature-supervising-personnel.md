# Administrative sanction and criminal liability for supervising personnel failing to perform duties according to law: Electronic Signature Law Art. 33

[中文](../../../topics/civil-commercial/electronic-signature-supervising-personnel.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/ElectronicSignature/SupervisingPersonnelLiability.lean) · [Mapping shard](../../mapping/civil-commercial/electronic-signature-supervising-personnel.md)

Article 33 of the Law provides for administrative sanctions and criminal liability for supervising personnel failing to perform duties according to law.

## Source and scope

- PRC Electronic Signature Law (`cn_03_019`, adopted 2004-08-28, amended 2019-04-23).
- Does not duplicate existing `ElectronicSignature` modules.
- Not included: specific findings on failure to perform duties, administrative sanctions and crime elements.

## Boundary checked by the model

- **Administrative sanction**: performed duties per law ∨ sanction given when failed.
- **Criminal liability**: no crime ∨ criminal liability pursued when crime constituted.

## Examples and boundaries

- Both models conditional: holds when condition negated or consequence holds; negated when condition holds without consequence; undetermined when condition undetermined and no consequence.

## Questions for legal review

1. **"Administrative licensing and supervision duties"**: source of duties.
2. **"Criminal liability if a crime is constituted"**: interface with crimes.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 33 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.SupervisingPersonnelLiability`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/SupervisingPersonnelLiability.lean --check-downstream`: 12 candidates (12 valid, 0 invalid), 12/12 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
