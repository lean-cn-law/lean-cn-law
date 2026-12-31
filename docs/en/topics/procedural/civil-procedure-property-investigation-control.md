# Property inquiry and seizure, freezing, transfer and realization: Civil Procedure Law Art. 253

[中文](../../../topics/procedural/civil-procedure-property-investigation-control.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CivilProcedurePart1/PropertyInvestigationAndControl.lean) · [Mapping](../../mapping/procedural/civil-procedure-property-investigation-control.md)

Article 253 of the Civil Procedure Law provides: 被执行人未按执行通知履行法律文书确定的义务，人民法院有权向有关单位查询被执行人的存款、债券、股票、基金份额等财产情况。人民法院有权根据不同情形扣押、冻结、划拨、变价被执行人的财产。人民法院查询、扣押、冻结、划拨、变价的财产不得超出被执行人应当履行义务的范围。人民法院决定扣押、冻结、划拨、变价财产，应当作出裁定，并发出协助执行通知书，有关单位必须办理。

## Sources and scope

- The Civil Procedure Law of the PRC (`cn_09_003`, amended 2023, effective 2024-01-01).
- Distinct from the existing `CivilProcedurePart2` modules; no duplication.
- Not covered: specific assessment of execution notices, property inquiry/control measures, scope limits, rulings and assistance procedures.

## Boundaries proved by the model

- **Article 253(1)**: fails to perform per execution notice ∧ court inquiries property ∧ court seizes/freezes/transfers/realizes per circumstances ∧ measures do not exceed scope of obligations.
- **Article 253(2)**: court decides property measure ∧ issues ruling ∧ issues assistance-in-enforcement notice ∧ relevant units must handle.

## Examples and boundaries

- Both paragraphs are four-way conjunctions.

## Questions for legal review

1. **“Exceeding the scope of obligations”**: property value and necessities boundaries.
2. **“Relevant units must handle”**: assistance duties and liability.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 253 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CivilProcedurePart1.PropertyInvestigationAndControl` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CivilProcedurePart1.PropertyInvestigationAndControl.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
