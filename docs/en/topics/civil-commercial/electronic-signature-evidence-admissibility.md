# Data messages not rejected as evidence solely for electronic form: Electronic Signature Law Art. 7

[中文](../../../topics/civil-commercial/electronic-signature-evidence-admissibility.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/ElectronicSignature/EvidenceAdmissibility.lean) · [Mapping shard](../../mapping/civil-commercial/electronic-signature-evidence-admissibility.md)

Article 7 of the Law provides that data messages may not be rejected as evidence solely because they are in electronic form.

## Source and scope

- PRC Electronic Signature Law (`cn_03_019`, adopted 2004-08-28, amended 2019-04-23).
- Does not duplicate existing `ElectronicSignature` modules.
- Not included: specific findings on producing means and rejection as evidence.

## Boundary checked by the model

- **Art. 7**: not produced by electronic means ∨ not rejected as evidence solely for electronic means.

## Examples and boundaries

- Holds where non-electronic means or not rejected solely for electronic means; negated where electronic means and rejected solely therefor; undetermined where means undetermined and rejected.

## Questions for legal review

1. **"Solely because"**: whether authenticity/integrity review is excluded.
2. **"Similar means"**: scope.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 7 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.EvidenceAdmissibility`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/EvidenceAdmissibility.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
