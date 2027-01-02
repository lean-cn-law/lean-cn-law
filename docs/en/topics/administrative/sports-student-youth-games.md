# Student (youth) games and school sports meetings: Sports Law Art. 28

[中文](../../../topics/administrative/sports-student-youth-games.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/StudentYouthGames.lean) · [Mapping](../../mapping/administrative/sports-student-youth-games.md)

Article 28 of the Sports Law provides: 国家定期举办全国学生（青年）运动会。地方各级人民政府应当结合实际，定期组织本地区学生（青年）运动会。学校应当每学年至少举办一次全校性的体育运动会。鼓励公共体育场地设施免费向学校开放使用，为学校举办体育运动会提供服务保障。鼓励学校开展多种形式的学生体育交流活动。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of “regularly”, “at least once per academic year”, and “in light of actual conditions”.

## Boundaries proved by the model

- **Article 28**: state regularly holds national student games ∧ local governments organize regional games ∧ schools hold at least one school-wide sports meeting per academic year ∧ public sports venues open free and support services ∧ schools carry out student sports exchange activities.

## Examples and boundaries

- Five-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“At least once per academic year”**: start/end of academic year and counting method.
2. **“Encourage”**: normative effect of encouragement provisions in paragraphs 3 and 4.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 28 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.StudentYouthGames` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.StudentYouthGames.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
