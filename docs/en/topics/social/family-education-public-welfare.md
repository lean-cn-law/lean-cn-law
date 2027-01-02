# Public welfare family education service activities: Family Education Promotion Law Art. 10

[中文](../../../topics/social/family-education-public-welfare.md) · [Lean model](../../../../CnLaw/Semantics/Social/FamilyEducation/PublicWelfareServicesPromotion.lean) · [Mapping](../../mapping/social/family-education-public-welfare.md)

Article 10 of the Family Education Promotion Law provides: 国家鼓励和支持企业事业单位、社会组织及个人依法开展公益性家庭教育服务活动。

## Sources and scope

- The Family Education Promotion Law of the PRC (`cn_06_028`, adopted 2021-10-23, effective 2022-01-01).
- Distinct from the existing `FamilyEducation` modules; no duplication.
- Not covered: specific assessment of eligible entities, public welfare activities and state encouragement/support.

## Boundaries proved by the model

- **Article 10**: enterprises, public institutions, social organizations and individuals carry out public welfare family education service activities according to law ∧ the State encourages and supports.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Public welfare”**: criteria for public welfare status.
2. **“Carrying out according to law”**: licensing and supervision requirements.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 10 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Social.FamilyEducation.PublicWelfareServicesPromotion` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Social.FamilyEducation.PublicWelfareServicesPromotion.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
