# Sports cause budget and investment mechanism: Sports Law Art. 77

[中文](../../../topics/administrative/sports-funding-budget.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/SportsFundingBudget.lean) · [Mapping](../../mapping/administrative/sports-funding-budget.md)

Article 77 of the Sports Law provides: 县级以上人民政府应当将体育事业经费列入本级预算，建立与国民经济和社会发展相适应的投入机制。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of budget inclusion and the investment mechanism.

## Boundaries proved by the model

- **Article 77**: county-level-or-above governments include sports cause funds in their own budget ∧ establish an investment mechanism adapted to national economic and social development.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Own budget”**: budget item and disclosure mechanism.
2. **“Adapted to national economic and social development”**: investment ratio and growth requirements.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 77 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.SportsFundingBudget` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsFundingBudget.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
