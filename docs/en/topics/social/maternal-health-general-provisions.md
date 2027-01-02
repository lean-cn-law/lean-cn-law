# Maternal and Infant Health Care Law General Provisions (Arts. 1–6): Chapter batch

[中文](../../../topics/social/maternal-health-general-provisions.md) · [Lean model](../../../../CnLaw/Semantics/Social/MaternalInfantHealth/GeneralProvisions.lean) · [Mapping shard](../../mapping/social/maternal-health-general-provisions.md)

This chapter batch covers Chapter 1 General Provisions Arts. 1–6 of the Maternal and Infant Health Care Law with 9 models, including legislative purposes, state development of maternal/infant health undertakings and support for remote/poverty areas, government leadership and plan inclusion, State Council health department and other department duties, encouragement of education/research and rewards.

## Source and scope

- PRC Maternal and Infant Health Care Law (`cn_06_011`, second amendment 2017-11-04, effective 2017-11-05).
- Does not duplicate existing `MaternalInfantHealth.*` or the in-flight Arts. 21/24 PR; covers 6 articles with 9 models.
- Not included: among Arts. 7–39, remaining uncovered Arts. 12, 13, 15, 34–36, 38, 39 are left for later batches; Arts. 21/24 have an in-flight PR.

## Boundary checked by the model

- **Art. 1**: safeguard mothers' and infants' health, improve birth population quality, and act according to the Constitution.
- **Art. 2**: state develops maternal/infant health undertakings, provides necessary conditions and material assistance, enables access to health care services; supports remote/poverty areas.
- **Art. 3**: governments at all levels lead the work; inclusion in the national economic and social development plan.
- **Art. 4**: State Council health administrative department administers, gives graded/classified guidance, supervises; other relevant departments cooperate.
- **Art. 5**: encourage/support education and research, promote advanced/practical technologies, popularize scientific knowledge.
- **Art. 6**: reward outstanding performance in work or significant results in research.

## Examples and boundaries

- Conjunctive models hold where all items hold; negated where any is negated; undetermined where any is undetermined.
- Conditional models are not triggered (established) where actor/premise is negated, negated where actor holds and duty is not performed, and undetermined where facts are undetermined.

## Questions for legal review

1. **"Remote or poverty-stricken area" in Art. 2(2)**: criteria and support measures.
2. **"Graded and classified guidance principles" in Art. 4**: standards and supervision methods.
3. **"Within their duties" in Art. 4(2)**: competence boundaries of other State Council departments.
4. **"Outstanding performance/significant achievement" in Art. 6**: reward conditions, subjects and procedure.

## Scope and validation

- The model proves the logical consequence of the conditions in Arts. 1–6 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Social.MaternalInfantHealth.GeneralProvisions`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- All 9 models provide dual iff characterisations (`.established` and `.negated` via `*_negated_iff`).
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/MaternalInfantHealth/GeneralProvisions.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
