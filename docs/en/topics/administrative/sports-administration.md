# Sports administration system: Sports Law Art. 4

[中文](../../../topics/administrative/sports-administration.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/Administration.lean) · [Mapping](../../mapping/administrative/sports-administration.md)

Article 4 of the Sports Law provides: 国务院体育行政部门主管全国体育工作。国务院其他有关部门在各自的职责范围内管理相关体育工作。县级以上地方人民政府体育行政部门主管本行政区域内的体育工作。县级以上地方人民政府其他有关部门在各自的职责范围内管理相关体育工作。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of departmental duties and leadership/management relationships.

## Boundaries proved by the model

- **Article 4**: State Council sports department leads national sports work ∧ other State Council departments manage related sports work ∧ local sports departments at or above county level lead regional sports work ∧ other local departments manage related sports work.

## Examples and boundaries

- Four-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Within their respective duties”**: boundaries of duties.
2. **“In charge” vs “manage”**: distinction of authority.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 4 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.Administration` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.Administration.lean --check-downstream` generated 16 candidates (16 valid, 0 invalid), killed 16/16 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
