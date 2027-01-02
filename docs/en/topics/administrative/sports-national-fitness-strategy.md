# National fitness strategy: Sports Law Art. 16

[中文](../../../topics/administrative/sports-national-fitness-strategy.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/NationalFitnessStrategy.lean) · [Mapping](../../mapping/administrative/sports-national-fitness-strategy.md)

Article 16 of the Sports Law provides: 国家实施全民健身战略，构建全民健身公共服务体系，鼓励和支持公民参加健身活动，促进全民健身与全民健康深度融合。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of measures and deep integration.

## Boundaries proved by the model

- **Article 16**: implement national fitness strategy ∧ build national fitness public service system ∧ encourage/support citizens' fitness activities ∧ promote deep integration of national fitness and national health.

## Examples and boundaries

- Four-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“National fitness public service system”**: scope of composition.
2. **“Deep integration”**: standards and interdepartmental coordination mechanisms.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 16 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.NationalFitnessStrategy` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.NationalFitnessStrategy.lean --check-downstream` generated 14 candidates (14 valid, 0 invalid), killed 14/14 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
