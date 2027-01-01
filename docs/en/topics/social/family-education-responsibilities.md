# Duty-bearers and support for family education: Family Education Promotion Law Art. 4

[中文](../../../topics/social/family-education-responsibilities.md) · [Lean model](../../../../CnLaw/Semantics/Social/FamilyEducation/FamilyEducationResponsibilities.lean) · [Mapping](../../mapping/social/family-education-responsibilities.md)

Article 4 of the Family Education Promotion Law provides: 未成年人的父母或者其他监护人负责实施家庭教育。国家和社会为家庭教育提供指导、支持和服务。国家工作人员应当带头树立良好家风，履行家庭教育责任。

## Sources and scope

- The Family Education Promotion Law of the PRC (`cn_06_028`, adopted 2021-10-23, effective 2022-01-01).
- Distinct from the existing `FamilyEducation` modules; no duplication.
- Not covered: specific assessment of guardian scope, state/society guidance and support, and state staff's family traditions and responsibilities.

## Boundaries proved by the model

- **Article 4(1)**: parents or other guardians of minors ∧ responsible for implementing family education.
- **Article 4(2)**: State provides guidance, support and services ∧ society provides guidance, support and services.
- **Article 4(3)**: state staff lead in building good family traditions ∧ perform family education responsibility.

## Examples and boundaries

- Three paragraphs modelled separately, each a two-way conjunction.

## Questions for legal review

1. **“Responsible for implementing family education”**: joint guardianship and entrusted care.
2. **“State staff shall take the lead”**: nature of duty and consequences.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 4 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Social.FamilyEducation.FamilyEducationResponsibilities` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Social.FamilyEducation.FamilyEducationResponsibilities.lean --check-downstream` generated 18 candidates (18 valid, 0 invalid), killed 18/18 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
