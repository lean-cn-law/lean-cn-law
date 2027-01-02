# Student sports accident injury insurance and safety risk prevention: Sports Law Art. 33

[中文](../../../topics/administrative/sports-injury-insurance.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/SportsInjuryInsurance.lean) · [Mapping](../../mapping/administrative/sports-injury-insurance.md)

Article 33 of the Sports Law provides: 国家建立健全学生体育活动意外伤害保险机制。教育行政部门和学校应当做好学校体育活动安全管理和运动伤害风险防控。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of insurance mechanism, safety management and risk prevention.

## Boundaries proved by the model

- **Article 33**: State establishes and improves accident injury insurance mechanism ∧ education departments and schools ensure safety management and injury risk prevention.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Accident injury insurance mechanism”**: insurance types and coverage.
2. **“Risk prevention”**: safety management system and division of liability.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 33 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.SportsInjuryInsurance` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsInjuryInsurance.lean --check-downstream` generated 8 candidates (8 valid, 0 invalid), killed 8/8 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
