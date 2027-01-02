# Liability of sports organizations: Sports Law Art. 110

[中文](../../../topics/administrative/sports-organization-liability.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/SportsOrganizationLiability.lean) · [Mapping](../../mapping/administrative/sports-organization-liability.md)

Article 110 of the Sports Law provides: 体育组织违反本法规定的，由相关部门责令改正，给予警告，对负有责任的领导人员和直接责任人员依法给予处分；可以限期停止活动，并可责令撤换直接负责的主管人员；情节严重的，予以撤销登记。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: assessment of discretionary measures (limited suspension, replacement of the person in charge) and revocation of registration in serious circumstances.

## Boundaries proved by the model

- **Article 110**: sports organization violates Law ∧ relevant department orders correction ∧ warning given ∧ responsible leaders and direct personnel sanctioned according to law.

## Examples and boundaries

- Four-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“May order suspension for a limited period”**: discretion standards and duration.
2. **“Serious circumstances, registration revoked”**: criteria for serious circumstances.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 110 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.SportsOrganizationLiability` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsOrganizationLiability.lean --check-downstream` generated 14 candidates (14 valid, 0 invalid), killed 14/14 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
