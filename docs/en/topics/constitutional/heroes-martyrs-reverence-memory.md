# Reverence/remembrance and historical merit: Heroes and Martyrs Protection Law Art. 2

[中文](../../../topics/constitutional/heroes-martyrs-reverence-memory.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/HeroesMartyrs/ReverenceAndHistoricalMemory.lean) · [Mapping shard](../../mapping/constitutional/heroes-martyrs-reverence-memory.md)

Article 2 of the Law provides that the State and people revere and remember heroes and martyrs, and that heroes who devoted themselves to national independence and progress have enduring merits and spirit.

## Source and scope

- PRC Heroes and Martyrs Protection Law (`cn_02_045`, adopted 2018-04-27, effective 2018-05-01).
- Does not duplicate existing `HeroesMartyrs` modules.
- Not included: specific findings on reverence/remembrance, scope of heroes/martyrs and enduring merits/spirit.

## Boundary checked by the model

- **Art. 2(1)**: State and people revere/remember sacrifices and contributions.
- **Art. 2(2)**: within defined heroes/martyrs ∧ merits shine in history and spirit endures.

## Examples and boundaries

- Paragraph 1 single requirement; paragraph 2 holds when both requirements hold, negated when any is negated, undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Heroes and martyrs"**: scope.
2. **"Spirit endures forever"**: normative meaning of evaluative language.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 2 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.ReverenceAndHistoricalMemory`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/ReverenceAndHistoricalMemory.lean --check-downstream`: 8 candidates (8 valid, 0 invalid), 8/8 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
