# Conditions and limits for exercising rights: Assembly Law Art. 4

[中文](../../../topics/constitutional/assembly-rights-conditions-limits.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/Assembly/RightsConditionsAndLimits.lean) · [Mapping shard](../../mapping/constitutional/assembly-rights-conditions-limits.md)

Article 4 of the Law on Assemblies, Processions and Demonstrations requires citizens, when exercising assembly, procession and demonstration rights, to observe the Constitution and laws, not oppose the fundamental principles established by the Constitution, and not harm State, social or collective interests or the lawful freedoms and rights of other citizens.

## Source and scope

- PRC Law on Assemblies, Processions and Demonstrations (`cn_02_015`, amended and effective 2009-08-27).
- Does not duplicate existing `Assembly` modules.
- Not included: specific findings on observance, opposition to principles and harm to interests.

## Boundary checked by the model

- **Art. 4**: exercises rights ∧ observes Constitution and laws ∧ does not oppose constitutional fundamental principles ∧ does not harm State, social, collective or others' lawful rights.

## Examples and boundaries

- Holds when all four requirements hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Fundamental principles established by the Constitution"**: content and test.
2. **"State, social and collective interests"**: distinction from public order.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 4 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.Assembly.RightsConditionsAndLimits`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/RightsConditionsAndLimits.lean --check-downstream`: 14 candidates (14 valid, 0 invalid), 14/14 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
