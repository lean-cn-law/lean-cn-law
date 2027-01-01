# Definitions of invention-creation, invention, utility model and design: Patent Law Art. 2

[中文](../../../topics/civil-commercial/patent-definitions.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentDefinitions.lean) · [Mapping shard](../../mapping/civil-commercial/patent-definitions.md)

Article 2 has four paragraphs defining the scope of invention-creation and the three categories of patent subject matter: invention, utility model and design.

## Source and scope

- PRC Patent Law (`cn_03_003`, amended 2020-10-17, effective 2021-06-01).
- Does not duplicate existing `Patent*` modules.
- Not included: specific judgments on "new technical solution", "practical" and "aesthetically pleasing and industrially applicable".

## Boundary checked by the model

- **Art. 2 (scope)**: invention is invention-creation ∧ utility model is invention-creation ∧ design is invention-creation.
- **Art. 2 (invention)**: directed to product, process or improvement ∧ proposes a new technical solution.
- **Art. 2 (utility model)**: directed to product shape, structure or combination ∧ proposes a practical new technical solution.
- **Art. 2 (design)**: concerns product overall/partial shape, pattern, combination or colour combination ∧ aesthetically pleasing ∧ industrially applicable new design.

## Examples and boundaries

- Scope holds where all three hold; negated where any is negated; undetermined where any is undetermined.
- Invention and utility model hold where both elements hold; negated where either is negated; undetermined where either is undetermined.
- Design holds where all three elements hold; negated where any is negated; undetermined where any is undetermined.

## Questions for legal review

1. **"New technical solution"**: alignment with the Implementing Regulations and Examination Guidelines on novelty.
2. **"Aesthetically pleasing"**: subjective criteria and examination practice.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 2 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentDefinitions`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentDefinitions.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
