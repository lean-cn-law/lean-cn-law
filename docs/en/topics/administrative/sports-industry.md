# Sports industry: Sports Law Art. 11

[中文](../../../topics/administrative/sports-industry.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/SportsIndustry.lean) · [Mapping](../../mapping/administrative/sports-industry.md)

Article 11 of the Sports Law provides: 国家支持体育产业发展，完善体育产业体系，规范体育市场秩序，鼓励扩大体育市场供给，拓宽体育产业投融资渠道，促进体育消费。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of each measure.

## Boundaries proved by the model

- **Article 11**: support sports industry development ∧ improve the sports industry system ∧ regulate market order ∧ encourage expanded market supply ∧ broaden financing channels ∧ promote sports consumption.

## Examples and boundaries

- Six-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Sports industry system”**: scope of composition.
2. **“Sports market supply” and “sports consumption”**: statistical definitions.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 11 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.SportsIndustry` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsIndustry.lean --check-downstream` generated 22 candidates (22 valid, 0 invalid), killed 22/22 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
