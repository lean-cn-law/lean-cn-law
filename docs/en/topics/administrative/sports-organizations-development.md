# Sports organization development and international exchanges: Sports Law Art. 61

[中文](../../../topics/administrative/sports-organizations-development.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/SportsOrganizationsDevelopment.lean) · [Mapping](../../mapping/administrative/sports-organizations-development.md)

Article 61 of the Sports Law provides: 国家鼓励、支持体育组织依照法律法规和章程开展体育活动，推动体育事业发展。国家鼓励体育组织积极参加国际体育交流合作，参与国际体育运动规则的制定。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of encouragement/support, international exchanges and rule-making.

## Boundaries proved by the model

- **Article 61**: encourage/support sports organizations' lawful activities ∧ promote sports development ∧ encourage international sports exchange/cooperation ∧ participate in international sports rule-making.

## Examples and boundaries

- Four-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“In accordance with laws, regulations and charters”**: effect of charters and boundary of autonomy.
2. **“Participate in international sports rule-making”**: methods and subjects of participation.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 61 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.SportsOrganizationsDevelopment` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsOrganizationsDevelopment.lean --check-downstream` generated 16 candidates (16 valid, 0 invalid), killed 16/16 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
