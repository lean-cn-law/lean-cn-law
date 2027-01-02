# Collection/protection/display of relics and historical materials, research/compilation/publicity and old revolutionary area resources: Heroes and Martyrs Protection Law Art. 16

[中文](../../../topics/constitutional/heroes-martyrs-relics-materials-old-areas.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/HeroesMartyrs/RelicsHistoricalMaterialsAndOldAreas.lean) · [Mapping shard](../../mapping/constitutional/heroes-martyrs-relics-materials-old-areas.md)

Article 16 of the Law provides for relics/historical materials work and old revolutionary area resource advantages.

## Source and scope

- PRC Heroes and Martyrs Protection Law (`cn_02_045`, adopted 2018-04-27, effective 2018-05-01).
- Does not duplicate existing `HeroesMartyrs` modules.
- Not included: specific findings on relics/materials work, old-area resources and research/publicity/education.

## Boundary checked by the model

- **Paragraph 1**: strengthen collection/protection/display ∧ organise research/compilation/publicity.
- **Paragraph 2**: encourage use of resource advantages ∧ conduct research/publicity/education.

## Examples and boundaries

- Each paragraph is a conjunction of two; three-valued propagation.

## Questions for legal review

1. **"Old revolutionary areas"**: scope.
2. **"Use local resource advantages"**: methods of use.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 16 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.RelicsHistoricalMaterialsAndOldAreas`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/RelicsHistoricalMaterialsAndOldAreas.lean --check-downstream`: 12 candidates (12 valid, 0 invalid), 12/12 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
