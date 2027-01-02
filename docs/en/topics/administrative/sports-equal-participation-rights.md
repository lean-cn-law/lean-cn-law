# Equal right to participate in sports activities and special protection: Sports Law Art. 5

[中文](../../../topics/administrative/sports-equal-participation-rights.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/EqualParticipationRights.lean) · [Mapping](../../mapping/administrative/sports-equal-participation-rights.md)

Article 5 of the Sports Law provides: 国家依法保障公民平等参与体育活动的权利，对未成年人、妇女、老年人、残疾人等参加体育活动的权利给予特别保障。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of equal participation and special protection.

## Boundaries proved by the model

- **Article 5**: State guarantees citizens' equal right to participate ∧ special protection for minors, women, the elderly, persons with disabilities and others.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“And others”**: whether the list of specially protected groups is open-ended.
2. **“Special protection”**: forms and degree of measures.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 5 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.EqualParticipationRights` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.EqualParticipationRights.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
