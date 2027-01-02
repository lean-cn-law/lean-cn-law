# Mediator lost-work allowance, medical/living assistance and survivor pension: People's Mediation Law Art. 16

[中文](../../../topics/procedural/people-mediation-mediator-subsidies-assistance.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/PeopleMediation/MediatorSubsidiesAndAssistance.lean) · [Mapping shard](../../mapping/procedural/people-mediation-mediator-subsidies-assistance.md)

Article 16 of the People's Mediation Law provides for mediator lost-work allowances, work-injury medical/living assistance and survivor pensions.

## Source and scope

- PRC People's Mediation Law (`cn_09_009`, adopted 2010-08-28, effective 2011-01-01).
- Does not duplicate existing `PeopleMediation` modules; uses the centralized `mediationFamily`.
- Not included: specific findings on mediators, injury/disability difficulty, assistance and pension.

## Boundary checked by the model

- **First sentence**: mediators given appropriate lost-work allowance.
- **Second sentence**: injury/disability difficulty → local government provides necessary medical/living assistance (conditional).
- **Third sentence**: spouses/children of mediators dying in service enjoy pension per State regulations.

## Examples and boundaries

- Second sentence holds when condition negated or assistance given; negated when condition established without assistance; undetermined when condition undetermined and no assistance.

## Questions for legal review

1. **"Appropriate lost-work allowance"**: allowance standard.
2. **"Living difficulty"**: test of difficulty.
3. **"Per State regulations"**: regulatory system for pension and preferential treatment.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 16 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Procedural.PeopleMediation.MediatorSubsidiesAndAssistance`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/MediatorSubsidiesAndAssistance.lean --check-downstream`: 10 candidates (10 valid, 0 invalid), 10/10 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
