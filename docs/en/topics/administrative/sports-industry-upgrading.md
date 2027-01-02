# Upgrading sports goods manufacturing, cultivating sports services and industry incentives: Sports Law Art. 71

[中文](../../../topics/administrative/sports-industry-upgrading.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/SportsIndustryUpgrading.lean) · [Mapping](../../mapping/administrative/sports-industry-upgrading.md)

Article 71 of the Sports Law provides: 国家支持体育用品制造业创新发展，鼓励企业加大研发投入，采用新技术、新工艺、新材料，促进体育用品制造业转型升级。国家培育健身休闲、竞赛表演、场馆服务、体育经纪、体育培训等服务业态，提高体育服务业水平和质量。符合条件的体育产业，依法享受财政、税收、土地等优惠政策。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of innovation, R&D investment, upgrading, service sectors, quality and incentives.

## Boundaries proved by the model

- **Article 71**: support manufacturing innovation ∧ encourage R&D and new tech/process/materials ∧ promote transformation and upgrading ∧ cultivate service sectors ∧ improve service level and quality ∧ qualified industries enjoy preferential policies.

## Examples and boundaries

- Six-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Qualified”**: list of conditions and determining procedure.
2. **“And other preferential policies”**: forms and duration of incentives.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 71 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.SportsIndustryUpgrading` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsIndustryUpgrading.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
