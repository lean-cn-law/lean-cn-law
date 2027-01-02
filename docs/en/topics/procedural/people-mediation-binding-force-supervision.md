# Legal binding force of mediation agreements and performance supervision: People's Mediation Law Art. 31

[中文](../../../topics/procedural/people-mediation-binding-force-supervision.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/PeopleMediation/AgreementBindingForceAndSupervision.lean) · [Mapping shard](../../mapping/procedural/people-mediation-binding-force-supervision.md)

Article 31 of the People's Mediation Law provides that mediation agreements have legal binding force and parties shall perform as agreed, and committees shall supervise performance and urge performance.

## Source and scope

- PRC People's Mediation Law (`cn_09_009`, adopted 2010-08-28, effective 2011-01-01).
- Does not duplicate existing `PeopleMediation` modules; uses the centralized `mediationFamily`.
- Not included: specific findings on binding force, performance, supervision and urging.

## Boundary checked by the model

- **Art. 31(1)**: agreement has legal binding force ∧ parties perform as agreed.
- **Art. 31(2)**: committee supervises performance ∧ urges parties to perform agreed obligations.

## Examples and boundaries

- Each paragraph holds when both requirements hold; negated when either is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Legal binding force"**: relation to contract validity.
2. **"Urge"**: methods and effect.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 31 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Procedural.PeopleMediation.AgreementBindingForceAndSupervision`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/AgreementBindingForceAndSupervision.lean --check-downstream`: 12 candidates (12 valid, 0 invalid), 12/12 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
