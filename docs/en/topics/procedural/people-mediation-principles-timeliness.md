# Mediation principles and timely on-site mediation: People's Mediation Law Art. 21

[中文](../../../topics/procedural/people-mediation-principles-timeliness.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/PeopleMediation/MediationPrinciplesAndTimeliness.lean) · [Mapping shard](../../mapping/procedural/people-mediation-principles-timeliness.md)

Article 21 of the People's Mediation Law requires mediators to adhere to principles, explain law and reasoning, uphold fairness, and mediate timely and on-site to prevent escalation of conflicts.

## Source and scope

- PRC People's Mediation Law (`cn_09_009`, adopted 2010-08-28, effective 2011-01-01).
- Does not duplicate existing `PeopleMediation` modules; uses the centralized `mediationFamily`.
- Not included: specific findings on principles, law/reasoning, fairness, timeliness and prevention.

## Boundary checked by the model

- **Art. 21(1)**: adhere to principles ∧ explain law/reasoning ∧ uphold fairness.
- **Art. 21(2)**: timely ∧ on-site ∧ prevent escalation of conflicts.

## Examples and boundaries

- Holds when all three hold in each paragraph; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Adhere to principles"**: content of principles.
2. **"Explain law and reasoning"**: standard of explanation.
3. **"Timely and on-site"**: time and place standards.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 21 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Procedural.PeopleMediation.MediationPrinciplesAndTimeliness`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/MediationPrinciplesAndTimeliness.lean --check-downstream`: 20 candidates (20 valid, 0 invalid), 20/20 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
