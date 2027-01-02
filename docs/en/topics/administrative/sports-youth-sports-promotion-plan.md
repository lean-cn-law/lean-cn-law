# Youth and school sports activity promotion plan: Sports Law Art. 24

[中文](../../../topics/administrative/sports-youth-sports-promotion-plan.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/YouthSportsPromotionPlan.lean) · [Mapping](../../mapping/administrative/sports-youth-sports-promotion-plan.md)

Article 24 of the Sports Law provides: 国家实行青少年和学校体育活动促进计划，健全青少年和学校体育工作制度，培育、增强青少年体育健身意识，推动青少年和学校体育活动的开展和普及，促进青少年身心健康和体魄强健。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of the requirements and youth physical and mental health.

## Boundaries proved by the model

- **Article 24**: implement youth and school sports promotion plan ∧ improve work system ∧ cultivate and strengthen fitness awareness ∧ promote development and popularization ∧ promote physical and mental health and strong physique.

## Examples and boundaries

- Five-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Promotion plan”**: level and content of the plan.
2. **“Sports fitness awareness”**: standard for evaluating cultivation results.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 24 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.YouthSportsPromotionPlan` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.YouthSportsPromotionPlan.lean --check-downstream` generated 18 candidates (18 valid, 0 invalid), killed 18/18 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
