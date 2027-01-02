# Encouraging research on deeds/spirit and guidance by historical materialism: Heroes and Martyrs Protection Law Art. 15

[中文](../../../topics/constitutional/heroes-martyrs-research-materialism.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/HeroesMartyrs/ResearchAndHistoricalMaterialism.lean) · [Mapping shard](../../mapping/constitutional/heroes-martyrs-research-materialism.md)

Article 15 of the Law provides for encouraging research and understanding/recording history under dialectical and historical materialism.

## Source and scope

- PRC Heroes and Martyrs Protection Law (`cn_02_045`, adopted 2018-04-27, effective 2018-05-01).
- Does not duplicate existing `HeroesMartyrs` modules.
- Not included: specific findings on research support and materialist guidance.

## Boundary checked by the model

- **Art. 15**: encourage/support research ∧ understand/record history under materialism.

## Examples and boundaries

- Holds when both requirements hold; negated when either is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Promote research" and "guide/record history"**: normative nature and implementing bodies.
2. **"Guided by dialectical and historical materialism"**: relation between legal norm and methodology.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 15 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.ResearchAndHistoricalMaterialism`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/ResearchAndHistoricalMaterialism.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
