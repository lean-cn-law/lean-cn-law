# Open license declarations and withdrawals: Patent Law Art. 50

[中文](../../../topics/civil-commercial/patent-open-license-declarations.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentOpenLicenseDeclarations.lean) · [Mapping shard](../../mapping/civil-commercial/patent-open-license-declarations.md)

Article 50 has two paragraphs covering open license declarations and announcements, evaluation reports, and withdrawal procedure and effect.

## Source and scope

- PRC Patent Law (`cn_03_003`, amended 2020-10-17, effective 2021-06-01).
- Does not duplicate existing `PatentOpenLicense` (term/announcement date computation) and other modules.
- Not included: specific findings on written declarations, fee payment method/standard, announcements and evaluation reports.

## Boundary checked by the model

- **Art. 50 para. 1 (first part)**: where the patentee declares willingness in writing and specifies fee payment method/standard, the department announces and implements an open license.
- **Art. 50 para. 1 (second part)**: open license declarations for utility model/design patents require a patent evaluation report.
- **Art. 50 para. 2**: withdrawal requires written submission, department announcement, and does not affect prior open licenses.

## Examples and boundaries

- Conditional norms: an unestablished condition is treated as not triggered and holds; an established condition with all consequences holds; an established condition with any failed consequence is negated; undetermined facts propagate under strong Kleene semantics.

## Questions for legal review

1. **"Specify licensing fee payment method and standard" in para. 1**: whether the department may set them or parties may negotiate separately.
2. **"Does not affect prior open licenses" in para. 2**: scope and publicity effect of licenses concluded before withdrawal.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 50 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentOpenLicenseDeclarations`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentOpenLicenseDeclarations.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
