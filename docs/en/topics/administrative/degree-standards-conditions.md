# Degree conferral standards, conditions and evaluation (Arts. 11, 17, 18, 22): Degree Law thematic batch

[中文](../../../topics/administrative/degree-standards-conditions.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Degree/StandardsAndConditions.lean) · [Mapping shard](../../mapping/administrative/degree-standards-conditions.md)

This thematic batch covers publication of evaluation committee matters, discipline and degree-point layout, applicant requirements and conferral conditions, and specific standards.

## Source and scope

- PRC Degree Law (`cn_04_079`, adopted 2024-04-26, effective 2025-01-01).
- Does not duplicate existing `Degree.*` modules or the Chapter 1 batch; covers 4 articles with 6 models.
- Exclusions: Arts. 12–16, 19–21 already covered on main; Art. 17 para. 2 needs and Art. 18 para. 2 Arts. 19–21 conditions are checked separately.

## Boundary checked by the model

- **Art. 11**: composition, term, division of responsibilities and working procedures all determined and published by the granting unit.
- **Art. 17 para. 1**: optimise layout ∧ strengthen basic/emerging/interdisciplinary disciplines.
- **Art. 17 para. 2**: based on major national etc. needs ∧ may separately prescribe degree-point setting/layout and conferral conditions/procedures (authorisation).
- **Art. 18 para. 1**: CPC leadership ∧ socialist system ∧ Constitution/laws/academic ethics/norms.
- **Art. 18 para. 2**: study at higher education/research institution or other state-prescribed education ∧ academic/professional level → conferral under Arts. 19–21 (conditional norm).
- **Art. 22**: formulate specific standards ∧ based on Arts. 18–21 and own standards ∧ scientific orientation/listening ∧ publication.

## Examples and boundaries

- Conjunctive models hold where all listed items hold; negated where any is negated; undetermined where any is undetermined.
- Art. 18 para. 2 conditional norm: any failed condition is treated as not triggered and holds; condition met with conferral holds; condition met without conferral negated; undetermined facts propagate under strong Kleene semantics.

## Questions for legal review

1. **"Other matters etc." in Art. 11**: scope of additional matters determined and published by the granting unit.
2. **Special rulemaking power in Art. 17 para. 2**: alignment with general degree-point setting procedures.
3. **"Scientific evaluation orientation" in Art. 22**: criteria discretion and relationship with academic freedom.

## Scope and validation

- The model proves the logical consequence of the conditions in Arts. 11, 17, 18, 22 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Administrative.Degree.StandardsAndConditions`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- All six models provide dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/Degree/StandardsAndConditions.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
