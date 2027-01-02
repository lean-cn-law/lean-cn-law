# Welcome and burial ceremony for heroes and martyrs: Heroes and Martyrs Protection Law Art. 11

[中文](../../../topics/constitutional/heroes-martyrs-burial-ceremony.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/HeroesMartyrs/BurialCeremony.lean) · [Mapping shard](../../mapping/constitutional/heroes-martyrs-burial-ceremony.md)

Article 11 of the Law requires county-level and above governments and military departments to hold solemn, sober, civilised and frugal welcome and burial ceremonies.

## Source and scope

- PRC Heroes and Martyrs Protection Law (`cn_02_045`, adopted 2018-04-27, effective 2018-05-01).
- Does not duplicate existing `HeroesMartyrs` modules.
- Not included: specific findings on ceremony holders, ceremony and its qualities.

## Boundary checked by the model

- **Art. 11**: hold welcome/burial ceremony ∧ ceremony solemn/sober/civilised/frugal.

## Examples and boundaries

- Holds when both requirements hold; negated when either is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Welcome and burial ceremony"**: form and presiding body.
2. **"Solemn, sober, civilised, frugal"**: evaluation standards.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 11 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.BurialCeremony`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/BurialCeremony.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
