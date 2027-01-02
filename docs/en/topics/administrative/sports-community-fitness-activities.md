# Community organizations organizing national fitness activities: Sports Law Art. 22

[中文](../../../topics/administrative/sports-community-fitness-activities.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/CommunityFitnessActivities.lean) · [Mapping](../../mapping/administrative/sports-community-fitness-activities.md)

Article 22 of the Sports Law provides: 居民委员会、村民委员会以及其他社区组织应当结合实际，组织开展全民健身活动。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of community organization scope and actual conditions.

## Boundaries proved by the model

- **Article 22**: residents'/villagers' committee or other community organization ∧ in light of actual conditions ∧ organize national fitness activities.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Other community organizations”**: scope.
2. **“In light of actual conditions”**: standards of judgment.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 22 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.CommunityFitnessActivities` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.CommunityFitnessActivities.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
