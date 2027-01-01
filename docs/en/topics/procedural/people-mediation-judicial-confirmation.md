# Judicial confirmation, enforcement application and remedies after invalidity confirmation: People's Mediation Law Art. 33

[中文](../../../topics/procedural/people-mediation-judicial-confirmation.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/PeopleMediation/JudicialConfirmation.lean) · [Mapping shard](../../mapping/procedural/people-mediation-judicial-confirmation.md)

Article 33 of the People's Mediation Law provides for joint application for judicial confirmation within 30 days, timely court review and confirmation, enforcement application after refusal/incomplete performance, and remedies after confirmation of invalidity.

## Source and scope

- PRC People's Mediation Law (`cn_09_009`, adopted 2010-08-28, effective 2011-01-01).
- Does not duplicate existing `PeopleMediation` modules; uses the centralized `mediationFamily`.
- Not included: specific findings on necessity, application, review, refusal and remedies; "may" is permissive.

## Boundary checked by the model

- **Art. 33(1) first part**: both deem necessary ∧ within 30 days (`daysSinceAgreementEffective ≤ 30`) ∧ joint application.
- **Art. 33(1) second part**: court timely reviews and confirms validity per law.
- **Art. 33(2)**: not confirmed valid ∨ no refusal/incomplete performance ∨ may apply for enforcement.
- **Art. 33(3)**: not confirmed invalid ∨ may modify/make new agreement via mediation or sue.

## Examples and boundaries

- 30-day boundary: day 30 holds, day 31 does not; conditional and disjunctive boundaries follow three-valued semantics.

## Questions for legal review

1. **"Within 30 days"**: counting start date and periods (modeled as day count ≤ 30; boundary pending review).
2. **"Not fully performed"**: determination of partial performance.
3. **"Confirmation of invalidity"**: procedure and retroactive effect.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 33 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Procedural.PeopleMediation.JudicialConfirmation`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/JudicialConfirmation.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
