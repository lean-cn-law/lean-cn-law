# Sports Publicity Week: Sports Law Art. 15

[中文](../../../topics/administrative/sports-publicity-week.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/SportsPublicityWeek.lean) · [Mapping](../../mapping/administrative/sports-publicity-week.md)

Article 15 of the Sports Law provides: 每年8月8日全民健身日所在周为体育宣传周。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of whether a week contains National Fitness Day on August 8.

## Boundaries proved by the model

- **Article 15**: a week is the week containing National Fitness Day on August 8 each year → that week is Sports Publicity Week; otherwise not satisfied.

## Examples and boundaries

- Designation clause: week condition established → Sports Publicity Week established; condition negated → negated; undetermined → undetermined.

## Questions for legal review

1. **“The week containing”**: calculation of week boundaries (natural week).
2. **“National Fitness Day”**: legal basis for August 8.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 15 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.SportsPublicityWeek` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsPublicityWeek.lean --check-downstream` generated 2 candidates (2 valid, 0 invalid), killed 2/2 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
