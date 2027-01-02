# Statistics and notification by county judicial administration departments: People's Mediation Law Art. 10

[中文](../../../topics/procedural/people-mediation-statistics-notification.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/PeopleMediation/StatisticsAndNotification.lean) · [Mapping shard](../../mapping/procedural/people-mediation-statistics-notification.md)

Article 10 of the People's Mediation Law requires county-level judicial administration departments to compile statistics on the establishment of people's mediation committees and timely notify the local basic-level court of committees and personnel composition and adjustments.

## Source and scope

- PRC People's Mediation Law (`cn_09_009`, adopted 2010-08-28, effective 2011-01-01).
- Does not duplicate existing `PeopleMediation` modules; uses the centralized `mediationFamily`.
- Not included: specific findings on scope of statistics and notification.

## Boundary checked by the model

- **Art. 10**: statistics on establishment ∧ timely notification of composition/adjustments.

## Examples and boundaries

- Holds when both requirements hold; negated when either is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Timely notification"**: standard of timeliness.
2. **"Personnel composition and adjustments"**: determination of adjustments.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 10 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Procedural.PeopleMediation.StatisticsAndNotification`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/StatisticsAndNotification.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
