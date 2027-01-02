# Sports supervision and inspection duties: Sports Law Art. 101

[中文](../../../topics/administrative/sports-supervision-inspection-duties.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/SupervisionInspectionDuties.lean) · [Mapping](../../mapping/administrative/sports-supervision-inspection-duties.md)

Article 101 of the Sports Law provides: 县级以上人民政府体育行政部门和有关部门应当积极履行监督检查职责，发现违反本法规定行为的，应当及时做出处理。对不属于本部门主管事项的，应当及时书面通知并移交相关部门查处。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of supervision/inspection, handling and transfer.

## Boundaries proved by the model

- **Article 101**: actively perform supervision and inspection duties ∧ timely handle discovered violations ∧ timely written notification and transfer of matters outside own jurisdiction.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Matters not within the department's own jurisdiction”**: standards of division of duties.
2. **“Timely”**: time limits for handling and transfer.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 101 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.SupervisionInspectionDuties` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SupervisionInspectionDuties.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
