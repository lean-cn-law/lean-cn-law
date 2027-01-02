# Chinese Olympic Committee: Sports Law Art. 63

[中文](../../../topics/administrative/sports-chinese-olympic-committee.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/ChineseOlympicCommittee.lean) · [Mapping](../../mapping/administrative/sports-chinese-olympic-committee.md)

Article 63 of the Sports Law provides: 中国奥林匹克委员会是以发展体育和推动奥林匹克运动为主要任务的体育组织，代表中国参与国际奥林匹克事务。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of main tasks and representation in international Olympic affairs.

## Boundaries proved by the model

- **Article 63**: sports organization for developing sports and promoting the Olympic Movement ∧ represents China in international Olympic affairs.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Represents China in international Olympic affairs”**: qualification and authorization.
2. **“Promoting the Olympic Movement”**: boundary of main tasks.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 63 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.ChineseOlympicCommittee` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.ChineseOlympicCommittee.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
