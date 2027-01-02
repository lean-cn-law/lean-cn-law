# National single-sport associations: Sports Law Art. 65

[中文](../../../topics/administrative/sports-national-associations.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/NationalSportsAssociations.lean) · [Mapping](../../mapping/administrative/sports-national-associations.md)

Article 65 of the Sports Law provides: 全国性单项体育协会是依法登记的体育社会组织，代表中国参加相应的国际单项体育组织，根据章程加入中华全国体育总会、派代表担任中国奥林匹克委员会委员。全国性单项体育协会负责相应项目的普及与提高，制定相应项目技术规范、竞赛规则、团体标准，规范体育赛事活动。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of registration, international representation, charter-based membership, popularization/improvement and standards.

## Boundaries proved by the model

- **Article 65**: lawfully registered sports social organization ∧ represent China in international single-sport organizations ∧ join federation/COC per charter ∧ responsible for popularization and improvement ∧ formulate technical specs, rules and group standards ∧ regulate sports event activities.

## Examples and boundaries

- Six-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Join in accordance with the charter”**: association autonomy and compulsory membership.
2. **“Group standards”**: effect and formulation procedure of standards.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 65 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.NationalSportsAssociations` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.NationalSportsAssociations.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
