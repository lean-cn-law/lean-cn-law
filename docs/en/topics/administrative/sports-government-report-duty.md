# Reporting duty of local people's governments: Sports Law Art. 108

[中文](../../../topics/administrative/sports-government-report-duty.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/GovernmentReportDuty.lean) · [Mapping](../../mapping/administrative/sports-government-report-duty.md)

Article 108 of the Sports Law provides: 县级以上地方人民政府每届任期内至少向本级人民代表大会或者其常务委员会报告一次全民健身、青少年和学校体育工作。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of reporting addressee, frequency and subject matter.

## Boundaries proved by the model

- **Article 108**: report to the people's congress or its standing committee at the same level ∧ report at least once during each term on national fitness, youth and school sports work.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“At least once per term”**: frequency calculation and term boundaries.
2. **“Report”**: form and content requirements.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 108 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.GovernmentReportDuty` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.GovernmentReportDuty.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
