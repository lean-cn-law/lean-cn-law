# Youth and school sports: Sports Law Art. 10

[中文](../../../topics/administrative/sports-youth-school-sports.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/YouthAndSchoolSports.lean) · [Mapping](../../mapping/administrative/sports-youth-school-sports.md)

Article 10 of the Sports Law provides: 国家优先发展青少年和学校体育，坚持体育和教育融合，文化学习和体育锻炼协调，体魄与人格并重，促进青少年全面发展。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of the requirements and all-round development.

## Boundaries proved by the model

- **Article 10**: prioritize youth and school sports ∧ integrate sports and education ∧ coordinate cultural study and physical exercise ∧ equal weight to physique and character ∧ promote all-round youth development.

## Examples and boundaries

- Five-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Priority development”**: determination of priority resource allocation.
2. **“Equal weight to physique and character”**: evaluation standard.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 10 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.YouthAndSchoolSports` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.YouthAndSchoolSports.lean --check-downstream` generated 18 candidates (18 valid, 0 invalid), killed 18/18 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
