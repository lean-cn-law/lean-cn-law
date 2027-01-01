# Black soil protection planning: Black Soil Protection Law Art. 10

[中文](../../../topics/ecology/black-soil-planning-system.md) · [Lean model](../../../../CnLaw/Semantics/Ecology/BlackSoil/PlanningSystem.lean) · [Mapping shard](../../mapping/ecology/black-soil-planning-system.md)

Article 10 has three paragraphs covering plan inclusion, territorial spatial planning linkage, and preparation, content and publication of black soil protection plans.

## Source and scope

- PRC Black Soil Protection Law (`cn_07_021`, adopted 2022-06-24, effective 2022-08-01).
- Does not duplicate existing `BlackSoil` modules.
- Not included: specific findings on plan inclusion, layout, preparation, linkage and publication.

## Boundary checked by the model

- **Art. 10 para. 1**: inclusion of black soil protection work in national economic and social development plans ∧ county-level and above governments implement inclusion.
- **Art. 10 para. 2**: fully considers black soil and surrounding ecological environment ∧ reasonable layout of land uses ∧ facilitates water/wind erosion prevention and governance.
- **Art. 10 para. 3**: plan prepared on survey/monitoring basis ∧ reflects holistic contiguous governance ∧ clarifies scope/objectives/tasks/technical modes/measures ∧ curbs degradation ∧ improves quality ∧ improves ecology ∧ links with territorial spatial plan ∧ implemented to specific plots ∧ publicly disclosed.

## Examples and boundaries

- Each paragraph holds where all listed items hold; negated where any is negated; undetermined where any is undetermined.

## Questions for legal review

1. **"National economic and social development plan" in para. 1**: relation to five-year plan outlines and annual plans.
2. **"Link with territorial spatial planning" in para. 3**: priority and coordination mechanism where plans conflict.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 10 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Ecology.BlackSoil.PlanningSystem`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/PlanningSystem.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
