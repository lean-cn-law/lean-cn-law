# Professional sports education: Sports Law Art. 89

[中文](../../../topics/administrative/sports-professional-education.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/ProfessionalSportsEducation.lean) · [Mapping](../../mapping/administrative/sports-professional-education.md)

Article 89 of the Sports Law provides: 国家发展体育专业教育，鼓励有条件的高等学校培养教练员、裁判员、体育教师等各类体育专业人才，鼓励社会力量依法开展体育专业教育。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of professional education, university cultivation and social-force education.

## Boundaries proved by the model

- **Article 89**: State develops professional sports education ∧ encourage qualified higher education institutions to cultivate coaches, referees, PE teachers and other sports professionals ∧ encourage social forces to carry out professional sports education according to law.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Qualified higher education institutions”**: conditions and approval.
2. **“Social forces carrying out according to law”**: school-running license and supervision.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 89 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.ProfessionalSportsEducation` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.ProfessionalSportsEducation.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
