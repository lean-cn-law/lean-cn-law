# Special sports arbitration procedure: Sports Law Art. 100

[中文](../../../topics/administrative/sports-special-arbitration-procedure.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/SpecialArbitrationProcedure.lean) · [Mapping](../../mapping/administrative/sports-special-arbitration-procedure.md)

Article 100 of the Sports Law provides: 需要即时处理的体育赛事活动纠纷，适用体育仲裁特别程序。特别程序由体育仲裁规则规定。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of disputes requiring immediate handling and the special procedure.

## Boundaries proved by the model

- **Article 100**: sports event disputes requiring immediate handling apply special sports arbitration procedure ∧ special procedure is prescribed by sports arbitration rules.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Requiring immediate handling”**: identification of urgent circumstances.
2. **“Special procedure”**: content and time limits of the procedure.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 100 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.SpecialArbitrationProcedure` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SpecialArbitrationProcedure.lean --check-downstream` generated 8 candidates (8 valid, 0 invalid), killed 8/8 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
