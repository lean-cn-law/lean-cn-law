# Sports schools: Sports Law Art. 38

[中文](../../../topics/administrative/sports-schools.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/SportsSchools.lean) · [Mapping](../../mapping/administrative/sports-schools.md)

Article 38 of the Sports Law provides: 各级各类体育运动学校应当对适龄学生依法实施义务教育，并根据国务院体育行政部门制定的教学训练大纲开展业余体育训练。教育行政部门应当将体育运动学校的文化教育纳入管理范围。各级人民政府应当在场地、设施、资金、人员等方面对体育运动学校予以支持。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of compulsory education, syllabus, cultural education management and government support.

## Boundaries proved by the model

- **Article 38**: sports schools implement compulsory education for school-age students ∧ carry out amateur sports training per syllabus ∧ education departments include cultural education in management ∧ governments support sports schools in venues, facilities, funding and personnel.

## Examples and boundaries

- Four-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Teaching and training syllabus”**: content and approval procedure.
2. **“And other aspects”**: scope of government support.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 38 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.SportsSchools` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsSchools.lean --check-downstream` generated 18 candidates (18 valid, 0 invalid), killed 18/18 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
