# Sports industry statistics: Sports Law Art. 76

[中文](../../../topics/administrative/sports-industry-statistics.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/SportsIndustryStatistics.lean) · [Mapping](../../mapping/administrative/sports-industry-statistics.md)

Article 76 of the Sports Law provides: 国家完善体育产业统计体系，开展体育产业统计监测，定期发布体育产业数据。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of the statistical system, statistical monitoring and regular publication.

## Boundaries proved by the model

- **Article 76**: improve sports industry statistical system ∧ carry out sports industry statistical monitoring ∧ regularly publish sports industry data.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Sports industry statistical system”**: statistical scope and indicators.
2. **“Regularly publish”**: frequency and platform of publication.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 76 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.SportsIndustryStatistics` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsIndustryStatistics.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
