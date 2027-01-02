# Doping list: Sports Law Art. 56

[中文](../../../topics/administrative/sports-doping-list.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/DopingList.lean) · [Mapping](../../mapping/administrative/sports-doping-list.md)

Article 56 of the Sports Law provides: 国务院体育行政部门会同国务院药品监管、卫生健康、商务、海关等部门制定、公布兴奋剂目录，并动态调整。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of the content of the doping list and dynamic adjustment methods.

## Boundaries proved by the model

- **Article 56**: State Council sports department with relevant departments formulates and publishes doping list ∧ dynamically adjusts it.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Doping list”**: preparation procedure and publication platform.
2. **“Dynamic adjustment”**: adjustment cycle and retroactivity.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 56 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.DopingList` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.DopingList.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
