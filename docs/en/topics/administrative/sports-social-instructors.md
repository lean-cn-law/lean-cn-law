# Social sports instructor system: Sports Law Art. 19

[中文](../../../topics/administrative/sports-social-instructors.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/SocialSportsInstructors.lean) · [Mapping](../../mapping/administrative/sports-social-instructors.md)

Article 19 of the Sports Law provides: 国家实行社会体育指导员制度。社会体育指导员对全民健身活动进行指导。社会体育指导员管理办法由国务院体育行政部门规定。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of instructor qualifications, guiding activities and administration measures.

## Boundaries proved by the model

- **Article 19**: implement social sports instructor system ∧ instructors guide national fitness activities ∧ State Council sports department prescribes administration measures.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Social sports instructor”**: categories and certification.
2. **“Administration measures”**: interaction with the Measures for the Administration of Social Sports Instructors.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 19 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.SocialSportsInstructors` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SocialSportsInstructors.lean --check-downstream` generated 12 candidates (12 valid, 0 invalid), killed 12/12 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
