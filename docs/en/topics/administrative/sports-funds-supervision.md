# Sports funds management and prohibition of embezzlement and diversion: Sports Law Art. 79

[中文](../../../topics/administrative/sports-funds-supervision.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/SportsFundsSupervision.lean) · [Mapping](../../mapping/administrative/sports-funds-supervision.md)

Article 79 of the Sports Law provides: 国家有关部门应当加强对体育资金的管理，任何单位和个人不得侵占、挪用、截留、克扣、私分体育资金。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of funds management and prohibited conduct.

## Boundaries proved by the model

- **Article 79**: relevant state departments strengthen management of sports funds ∧ no embezzlement, diversion, interception, withholding or private distribution of sports funds.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Embezzlement, diversion, interception, withholding or private distribution”**: interaction with official misconduct crimes.
2. **“Relevant departments”**: list of supervisory bodies.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 79 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.SportsFundsSupervision` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsFundsSupervision.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
