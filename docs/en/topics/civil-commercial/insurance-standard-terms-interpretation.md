# Interpretation of standard terms: Insurance Law Art. 30

[中文](../../../topics/civil-commercial/insurance-standard-terms-interpretation.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/Insurance/StandardTermsInterpretation.lean) · [Mapping shard](../../mapping/civil-commercial/insurance-standard-terms-interpretation.md)

Article 30 of the Insurance Law provides that disputed clauses in insurance contracts using the insurer's standard terms are interpreted according to ordinary understanding, and where two or more interpretations exist, the court or arbitral tribunal shall adopt the interpretation favourable to the insured and beneficiary.

## Source and scope

- PRC Insurance Law (`cn_03_010`, amended and effective 2015-04-24).
- The sentences are modeled separately and share the complete quotation of Art. 30.
- Not included: specific findings on concepts and facts.

## Boundary checked by the model

- **Art. 30 first sentence**: uses standard terms ∧ dispute over clause ∧ interpreted per ordinary understanding.
- **Art. 30 second sentence**: uses standard terms ∧ two or more interpretations ∧ court or arbitral tribunal adopts a favourable interpretation.

## Examples and boundaries

- Holds when all conjunctive requirements hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Ordinary understanding"**: methods of interpretation and industry practice.
2. **"Two or more interpretations"**: test for divergence of interpretation.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 30 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.Insurance.StandardTermsInterpretation`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Insurance/StandardTermsInterpretation.lean --check-downstream`: 18 candidates (18 valid, 0 invalid), 18/18 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
