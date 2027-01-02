# Physical education teachers and sports coaches: Sports Law Art. 31

[中文](../../../topics/administrative/sports-pe-teachers-coaches.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/PhysicalEducationTeachersAndCoaches.lean) · [Mapping](../../mapping/administrative/sports-pe-teachers-coaches.md)

Article 31 of the Sports Law provides: 学校应当按照国家有关规定，配足合格的体育教师，保障体育教师享受与其他学科教师同等待遇。学校可以设立体育教练员岗位。学校优先聘用符合相关条件的优秀退役运动员从事学校体育教学、训练活动。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of PE teachers, equal treatment, coach positions and retired athlete hiring.

## Boundaries proved by the model

- **Article 31**: allocate enough qualified PE teachers ∧ guarantee equal treatment ∧ may establish sports coach positions ∧ give priority to qualified outstanding retired athletes.

## Examples and boundaries

- Four-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“May establish”**: normative effect of enabling provisions.
2. **“Outstanding retired athletes”**: qualification conditions.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 31 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.PhysicalEducationTeachersAndCoaches` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.PhysicalEducationTeachersAndCoaches.lean --check-downstream` generated 18 candidates (18 valid, 0 invalid), killed 18/18 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
