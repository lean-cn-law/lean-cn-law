# Maintenance and management mechanism for national fitness public venues and facilities: Sports Law Art. 88

[中文](../../../topics/administrative/sports-fitness-venue-maintenance.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/FitnessVenueMaintenance.lean) · [Mapping](../../mapping/administrative/sports-fitness-venue-maintenance.md)

Article 88 of the Sports Law provides: 县级以上地方人民政府应当建立全民健身公共场地设施的维护管理机制，明确管理和维护责任。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of maintenance management mechanisms and allocation of responsibilities.

## Boundaries proved by the model

- **Article 88**: county-level-or-above local people's governments establish maintenance and management mechanism ∧ clarify management and maintenance responsibilities.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Maintenance management mechanism”**: maintenance subjects and funding sources.
2. **“Clarify management and maintenance responsibilities”**: methods of allocating responsibility.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 88 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.FitnessVenueMaintenance` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.FitnessVenueMaintenance.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
