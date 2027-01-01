# Donations, volunteer services and commendation/rewards: Family Education Promotion Law Art. 12

[中文](../../../topics/social/family-education-donation-commendation.md) · [Lean model](../../../../CnLaw/Semantics/Social/FamilyEducation/DonationAndCommendation.lean) · [Mapping](../../mapping/social/family-education-donation-commendation.md)

Article 12 of the Family Education Promotion Law provides: 国家鼓励和支持自然人、法人和非法人组织为家庭教育事业进行捐赠或者提供志愿服务，对符合条件的，依法给予税收优惠。国家对在家庭教育工作中做出突出贡献的组织和个人，按照有关规定给予表彰、奖励。

## Sources and scope

- The Family Education Promotion Law of the PRC (`cn_06_028`, adopted 2021-10-23, effective 2022-01-01).
- Distinct from the existing `FamilyEducation` modules; no duplication.
- Not covered: specific assessment of donations/volunteer service, tax preference conditions, outstanding contributions and commendation/rewards.

## Boundaries proved by the model

- **Article 12(1)**: State encourages and supports donations or volunteer service ∧ qualifying entities receive tax preferences according to law.
- **Article 12(2)**: organizations and individuals make outstanding contributions to family education work ∧ commended and rewarded according to relevant provisions.

## Examples and boundaries

- Two paragraphs modelled separately, each a two-way conjunction.

## Questions for legal review

1. **“Meeting conditions”**: eligibility conditions for tax preferences.
2. **“Outstanding contributions”**: criteria for commendation and rewards.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 12 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Social.FamilyEducation.DonationAndCommendation` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Social.FamilyEducation.DonationAndCommendation.lean --check-downstream` generated 12 candidates (12 valid, 0 invalid), killed 12/12 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
