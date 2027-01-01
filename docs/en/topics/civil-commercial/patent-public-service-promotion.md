# Patent public services and implementation promotion: Patent Law Art. 48

[中文](../../../topics/civil-commercial/patent-public-service-promotion.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentPublicServicePromotion.lean) · [Mapping shard](../../mapping/civil-commercial/patent-public-service-promotion.md)

Article 48 requires the patent administration department and local patent management departments, together with relevant departments at the same level, to strengthen patent public services and promote patent implementation and application.

## Source and scope

- PRC Patent Law (`cn_03_003`, amended 2020-10-17, effective 2021-06-01).
- Does not duplicate existing `Patent*` modules.
- Not included: specific findings on measures, services and promotion.

## Boundary checked by the model

- **Art. 48**: taking measures jointly with same-level departments ∧ strengthening patent public services ∧ promoting patent implementation and application.

## Examples and boundaries

- Holds where all three requirements hold; negated where any is negated; undetermined where any is undetermined.

## Questions for legal review

1. **"Relevant departments at the same level"**: specific department scope and coordination duties.
2. **"Patent public services"**: whether information retrieval, evaluation and navigation platforms are included.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 48 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentPublicServicePromotion`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentPublicServicePromotion.lean --check-downstream`: 10 candidates (10 valid, 0 invalid), 10/10 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
