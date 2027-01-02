# Agreed use of electronic signatures, legal effect and excluded documents: Electronic Signature Law Art. 3

[中文](../../../topics/civil-commercial/electronic-signature-validity-exclusions.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/ElectronicSignature/FormalValidityAndExclusions.lean) · [Mapping shard](../../mapping/civil-commercial/electronic-signature-validity-exclusions.md)

Article 3 of the Law provides for agreed use, non-denial of legal effect solely for electronic form, and three excluded document categories.

## Source and scope

- PRC Electronic Signature Law (`cn_03_019`, adopted 2004-08-28, amended 2019-04-23).
- Does not duplicate existing `ElectronicSignature` modules.
- Not included: specific findings on agreed use, denial of effect and excluded categories.

## Boundary checked by the model

- **Paragraph 1**: parties may agree to use or not use electronic signature/data message.
- **Paragraph 2**: not agreed ∨ legal effect not denied solely for electronic form.
- **Paragraph 3**: personal relations, suspension of water/heating/gas utility services, or other regulated cases.

## Examples and boundaries

- Paragraph 2 conditional follows three-valued semantics; paragraph 3 holds if any of three holds, negated if all negated.

## Questions for legal review

1. **"Solely because of electronic form"**: scope of formal denial.
2. **"Other circumstances"**: scope of laws/administrative regulations.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 3 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.FormalValidityAndExclusions`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/FormalValidityAndExclusions.lean --check-downstream`: 18 candidates (18 valid, 0 invalid), 18/18 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
