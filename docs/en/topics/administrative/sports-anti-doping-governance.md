# Anti-doping system and comprehensive governance: Sports Law Art. 54

[中文](../../../topics/administrative/sports-anti-doping-governance.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/AntiDopingSystemAndGovernance.lean) · [Mapping](../../mapping/administrative/sports-anti-doping-governance.md)

Article 54 of the Sports Law provides: 国家建立健全反兴奋剂制度。县级以上人民政府体育行政部门会同卫生健康、教育、公安、工信、商务、药品监管、交通运输、海关、农业、市场监管等部门，对兴奋剂问题实施综合治理。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of the anti-doping system and comprehensive governance.

## Boundaries proved by the model

- **Article 54**: State establishes and improves anti-doping system ∧ county-level-or-above sports departments, with relevant departments, implement comprehensive governance on doping issues.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Comprehensive governance”**: division of duties among departments.
2. **“Anti-doping system”**: composition of the system.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 54 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.AntiDopingSystemAndGovernance` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.AntiDopingSystemAndGovernance.lean --check-downstream` generated 8 candidates (8 valid, 0 invalid), killed 8/8 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
