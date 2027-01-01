# Effectiveness time of oral mediation agreements: People's Mediation Law Art. 30

[中文](../../../topics/procedural/people-mediation-oral-agreement-effectiveness.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/PeopleMediation/OralAgreementEffectiveness.lean) · [Mapping shard](../../mapping/procedural/people-mediation-oral-agreement-effectiveness.md)

Article 30 of the People's Mediation Law provides that an oral mediation agreement takes effect from the date all parties reach the agreement.

## Source and scope

- PRC People's Mediation Law (`cn_09_009`, adopted 2010-08-28, effective 2011-01-01).
- Does not duplicate existing `PeopleMediation` modules; uses the centralized `mediationFamily`.
- Not included: specific findings on oral agreement, date of agreement and effectiveness time.

## Boundary checked by the model

- **Art. 30**: oral mediation agreement effective from date all parties reach agreement.

## Examples and boundaries

- Single requirement: established / negated / undetermined.

## Questions for legal review

1. **"Date agreement reached"**: where parties sign on different dates.
2. **"Effectiveness"**: effect against non-signing parties.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 30 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Procedural.PeopleMediation.OralAgreementEffectiveness`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/OralAgreementEffectiveness.lean --check-downstream`: 2 candidates (2 valid, 0 invalid), 2/2 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
