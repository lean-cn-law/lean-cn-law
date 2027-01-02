# Planning, budget and regional support: Intangible Cultural Heritage Law Art. 6

[中文](../../../topics/administrative/intangible-heritage-planning-support.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/IntangibleHeritage/PlanningAndFiscalSupport.lean) · [Mapping shard](../../mapping/administrative/intangible-heritage-planning-support.md)

Article 6 of the Intangible Cultural Heritage Law provides that county-level and above governments include protection and preservation work in their plans and budgets, and that the State supports protection and preservation in ethnic, border and poverty regions.

## Source and scope

- PRC Intangible Cultural Heritage Law (`cn_04_056`, adopted 2011-02-25, effective 2011-06-01).
- The paragraphs are modeled separately without duplication.
- Not included: specific findings on government level, planning/budget inclusion, regional category and support.

## Boundary checked by the model

- **Art. 6(1)**: county-level or above government ∧ included in plan ∧ funds included in budget.
- **Art. 6(2)**: ethnic, border or poverty region ∧ State supports its protection and preservation work.

## Examples and boundaries

- Paragraph 1 holds when all three requirements hold; paragraph 2 when both hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Poverty regions"**: current criteria and scope.
2. **"Support"**: fiscal, project and talent measures.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 6 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.PlanningAndFiscalSupport`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/PlanningAndFiscalSupport.lean --check-downstream`: 16 candidates (16 valid, 0 invalid), 16/16 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
