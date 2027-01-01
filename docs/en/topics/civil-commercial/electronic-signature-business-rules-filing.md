# Formulation, publication and filing of electronic certification business rules and their content: Electronic Signature Law Art. 19

[中文](../../../topics/civil-commercial/electronic-signature-business-rules-filing.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/ElectronicSignature/BusinessRulesAndFiling.lean) · [Mapping shard](../../mapping/civil-commercial/electronic-signature-business-rules-filing.md)

Article 19 of the Law provides for formulation/publication/filing of business rules and three mandatory content items.

## Source and scope

- PRC Electronic Signature Law (`cn_03_019`, adopted 2004-08-28, amended 2019-04-23).
- Does not duplicate existing `ElectronicSignature` modules.
- Not included: specific findings on formulation/publication, filing and content; "other matters" is not exhaustive.

## Boundary checked by the model

- **Paragraph 1**: formulate/publish rules per State regulations ∧ file with State Council information industry department.
- **Paragraph 2**: include scope of liability ∧ operational norms ∧ information security safeguards.

## Examples and boundaries

- Paragraph 1 is a conjunction of two; paragraph 2 conjunction of three; three-valued propagation.

## Questions for legal review

1. **"Conforming to relevant State regulations"**: scope.
2. **"Other matters"**: catch-all.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 19 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.BusinessRulesAndFiling`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/BusinessRulesAndFiling.lean --check-downstream`: 16 candidates (16 valid, 0 invalid), 16/16 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
