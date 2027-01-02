# Sports market supervision and management: Sports Law Art. 103

[中文](../../../topics/administrative/sports-market-supervision.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/SportsMarketSupervision.lean) · [Mapping](../../mapping/administrative/sports-market-supervision.md)

Article 103 of the Sports Law provides: 县级以上人民政府市场监管、体育行政等部门按照各自职责对体育市场进行监督管理。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of departmental scope and respective duties.

## Boundaries proved by the model

- **Article 103**: county-level-or-above market regulation, sports administration and other departments ∧ supervise and manage the sports market in accordance with their respective duties.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Respective duties”**: division of duties between market regulation and sports administration departments.
2. **“Sports market”**: scope definition.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 103 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.SportsMarketSupervision` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsMarketSupervision.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
