# School sports inspection: Sports Law Art. 35

[中文](../../../topics/administrative/sports-school-inspection.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/SchoolSportsInspection.lean) · [Mapping](../../mapping/administrative/sports-school-inspection.md)

Article 35 of the Sports Law provides: 各级教育督导机构应当对学校体育实施督导，并向社会公布督导报告。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of inspection and report publication.

## Boundaries proved by the model

- **Article 35**: education inspection agencies at all levels conduct inspection of school sports ∧ publish inspection report to the public.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Education inspection agencies”**: levels of establishment and duties.
2. **“Publish to the public”**: methods and scope.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 35 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.SchoolSportsInspection` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SchoolSportsInspection.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
