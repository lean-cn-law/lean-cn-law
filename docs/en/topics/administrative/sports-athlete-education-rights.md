# Athletes' cultural education rights and compulsory education safeguards: Sports Law Art. 44

[中文](../../../topics/administrative/sports-athlete-education-rights.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/AthleteEducationRights.lean) · [Mapping](../../mapping/administrative/sports-athlete-education-rights.md)

Article 44 of the Sports Law provides: 国家依法保障运动员接受文化教育的权利。体育行政部门、教育行政部门应当保障处于义务教育阶段的运动员完成义务教育。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of cultural education rights and compulsory education safeguards.

## Boundaries proved by the model

- **Article 44**: State guarantees athletes' right to receive cultural education ∧ sports and education departments ensure compulsory education for athletes of compulsory education age.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Right to receive cultural education”**: means and venues of implementation.
2. **“Compulsory education age”**: age determination and student status linkage.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 44 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.AthleteEducationRights` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.AthleteEducationRights.lean --check-downstream` generated 8 candidates (8 valid, 0 invalid), killed 8/8 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
