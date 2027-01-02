# Professional sports development: Sports Law Art. 40

[中文](../../../topics/administrative/sports-professional-sports.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/ProfessionalSports.lean) · [Mapping](../../mapping/administrative/sports-professional-sports.md)

Article 40 of the Sports Law provides: 国家促进和规范职业体育市场化、职业化发展，提高职业体育赛事能力和竞技水平。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of marketization/professionalization, event capability and competitive level.

## Boundaries proved by the model

- **Article 40**: State promotes and regulates market-oriented and professional development of professional sports ∧ improves capability and competitive level of professional sports events.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Promote and regulate”**: boundary between marketization and regulation.
2. **“Professional sports event capability”**: standards of measurement.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 40 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.ProfessionalSports` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.ProfessionalSports.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
