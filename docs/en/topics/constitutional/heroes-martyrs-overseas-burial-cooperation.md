# Overseas burial tomb sweeping and cooperation on remains, relics and historical materials: Heroes and Martyrs Protection Law Art. 14

[中文](../../../topics/constitutional/heroes-martyrs-overseas-burial-cooperation.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/HeroesMartyrs/OverseasBurialAndCooperation.lean) · [Mapping shard](../../mapping/constitutional/heroes-martyrs-overseas-burial-cooperation.md)

Article 14 of the Law provides for overseas mission tomb sweeping and international cooperation to search/collect remains/relics/materials and protect overseas facilities.

## Source and scope

- PRC Heroes and Martyrs Protection Law (`cn_02_045`, adopted 2018-04-27, effective 2018-05-01).
- Does not duplicate existing `HeroesMartyrs` modules.
- Not included: specific findings on overseas burial, mission sweeping, remains/relics and facility repair/protection.

## Boundary checked by the model

- **Paragraph 1**: not buried abroad ∨ missions organise sweeping per local actual conditions.
- **Paragraph 2**: search/collect remains/relics/materials through cooperation ∧ strengthen overseas facility repair/protection.

## Examples and boundaries

- Paragraph 1 conditional: negated where buried abroad without sweeping; otherwise three-valued propagation; paragraph 2 conjunction of two.

## Questions for legal review

1. **"Per local actual conditions"**: discretionary factors.
2. **"Relevant countries"**: scope and form of cooperation.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 14 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.OverseasBurialAndCooperation`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/OverseasBurialAndCooperation.lean --check-downstream`: 12 candidates (12 valid, 0 invalid), 12/12 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
