# Commendation and rewards: Sports Law Art. 13

[中文](../../../topics/administrative/sports-commendation-rewards.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/CommendationAndRewards.lean) · [Mapping](../../mapping/administrative/sports-commendation-rewards.md)

Article 13 of the Sports Law provides: 国家对在体育事业发展中做出突出贡献的组织和个人，按照有关规定给予表彰和奖励。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of outstanding contribution, relevant provisions, and commendation and rewards.

## Boundaries proved by the model

- **Article 13**: organization or individual ∧ outstanding contribution to sports development ∧ in accordance with relevant provisions ∧ grants commendation and rewards.

## Examples and boundaries

- Four-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Outstanding contribution”**: standard of assessment.
2. **“Relevant provisions”**: scope of referred norms; forms of commendation and rewards.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 13 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.CommendationAndRewards` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.CommendationAndRewards.lean --check-downstream` generated 14 candidates (14 valid, 0 invalid), killed 14/14 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
