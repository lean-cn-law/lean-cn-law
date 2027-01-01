# Guiding ideology and five principles: Rural Revitalization Promotion Law Art. 4

[中文](../../../topics/economic/rural-revitalization-overall-principles.md) · [Lean model](../../../../CnLaw/Semantics/Economic/RuralRevitalization/OverallPrinciples.lean) · [Mapping shard](../../mapping/economic/rural-revitalization-overall-principles.md)

Article 4 sets out the guiding ideology and five principles for fully implementing the rural revitalization strategy.

## Source and scope

- PRC Rural Revitalization Promotion Law (`cn_05_060`, adopted 2021-04-29, effective 2021-06-01).
- Does not duplicate existing `RuralRevitalization` modules.
- Not included: specific findings on the guiding ideology and the five principles; detailed requirements such as "priority consideration, priority satisfaction, priority guarantee and priority arrangement".

## Boundary checked by the model

- **Art. 4 (guiding ideology)**: CPC leadership ∧ new development philosophy ∧ socialist rural revitalization path with Chinese characteristics ∧ common prosperity.
- **Art. 4 (five principles)**: priority development of agriculture and rural areas ∧ principal status of farmers ∧ harmonious coexistence between humans and nature ∧ reform and innovation ∧ context-specific, planning-first and gradual progress.

## Examples and boundaries

- Holds where all four guiding-ideology elements hold; negated where any is negated; undetermined where any is undetermined.
- Holds where all five principles hold; negated where any is negated; undetermined where any is undetermined.

## Questions for legal review

1. Whether the five components of the "new development philosophy" (innovation, coordination, green, openness and sharing) are assessed separately.
2. Whether the three requirements of "context-specific, planning-first and gradual progress" are independent elements.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 4 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Economic.RuralRevitalization.OverallPrinciples`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/OverallPrinciples.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
