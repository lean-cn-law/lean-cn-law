# Commencement: People's Mediation Law Art. 35

[中文](../../../topics/procedural/people-mediation-commencement.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/PeopleMediation/Commencement.lean) · [Mapping shard](../../mapping/procedural/people-mediation-commencement.md)

Article 35 of the People's Mediation Law provides that the Law takes effect on 1 January 2011.

## Source and scope

- PRC People's Mediation Law (`cn_09_009`, adopted 2010-08-28, effective 2011-01-01).
- Does not duplicate existing `PeopleMediation` modules; uses the centralized `mediationFamily`.
- Not included: specific findings on effective date and taking effect.

## Boundary checked by the model

- **Art. 35**: effective date is 2011-01-01 ∧ Law takes effect on 2011-01-01.

## Examples and boundaries

- Holds where date is 2011-01-01 and taking-effect fact holds; negated where date differs or fact negated; invalid dates fail closed.

## Questions for legal review

1. **"Effective from 1 January 2011"**: whether the date is included.
2. Relation between promulgation date (2010-08-28) and effective date.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 35 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Procedural.PeopleMediation.Commencement`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/Commencement.lean --check-downstream`: 13 candidates (13 valid, 0 invalid), 13/13 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
