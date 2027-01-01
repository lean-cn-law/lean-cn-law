# General provisions and degree work system (Arts. 1–9): Degree Law Chapter 1 batch

[中文](../../../topics/administrative/degree-general-provisions.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Degree/GeneralProvisions.lean) · [Mapping shard](../../mapping/administrative/degree-general-provisions.md)

Chapter 1 (Arts. 1–9) of the Degree Law in one chapter batch: legislative purposes, degree system, guiding ideology, application eligibility, degree-granting units/points, national and provincial degree work system, and degree evaluation committee duties.

## Source and scope

- PRC Degree Law (`cn_04_079`, adopted 2024-04-26, effective 2025-01-01).
- Does not duplicate existing `Degree.*` modules; covers 9 articles with 14 models.
- Not included: Art. 10 onward, left for subsequent chapter/thematic batches.

## Boundary checked by the model

- **Art. 1**: regulate degree conferral, protect applicant rights, ensure quality, cultivate new generation, build education/science/talent powers, serve modernisation, per Constitution.
- **Art. 2**: degree system; bachelor/master/doctor; academic/professional types; awarded by discipline/professional categories.
- **Art. 3**: CPC leadership, education policy/core values/fostering virtue, educational laws/fairness/justice/openness, academic freedom and norms, innovation, autonomous cultivation quality.
- **Art. 4**: supports CPC leadership and socialist system, Chinese citizen, study at higher education/research institution or other state-prescribed education, meets academic/professional level → may apply (conditional norm).
- **Art. 5**: approved institutions are granting units; disciplines/majors are granting points; may confer degrees under this Law.
- **Art. 6**: State Council establishes committee leading national work; composition/removal/5-year term (exact Nat); expert group for review/evaluation/supervision/advice.
- **Art. 7**: committee establishes office in State Council education department handling daily work; education department responsible for national degree management.
- **Art. 8**: provincial governments establish provincial committee under State Council committee guidance leading regional work; provincial education department responsible regionally.
- **Art. 9**: granting units establish evaluation committee with six duties; may establish subcommittees and delegate duties.

## Examples and boundaries

- Conjunctive models hold where all listed items hold; negated where any is negated; undetermined where any is undetermined.
- Art. 4 conditional norm: failed eligibility precondition is treated as not triggered and holds; established preconditions with application right holds; established preconditions with denied application right negated; undetermined facts propagate under strong Kleene semantics.
- Art. 6 para. 2 term: 4 years and 6 years negated; 5 years holds.

## Questions for legal review

1. **"Other state-prescribed ways of education" in Art. 4**: part-time, equivalent-education and similar scope.
2. **"Five-year term" in Art. 6 para. 2**: starting point and transition between terms.
3. **"Other degree-related matters" in Art. 9**: boundaries of the residual duty.

## Scope and validation

- The model proves the logical consequence of the conditions in Arts. 1–9 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Administrative.Degree.GeneralProvisions`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- All 14 models provide dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/Degree/GeneralProvisions.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
