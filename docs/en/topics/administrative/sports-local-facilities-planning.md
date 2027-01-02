# Local coordinated planning and allocation of sports venues and facilities: Sports Law Art. 81

[中文](../../../topics/administrative/sports-local-facilities-planning.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/LocalSportsFacilitiesPlanning.lean) · [Mapping](../../mapping/administrative/sports-local-facilities-planning.md)

Article 81 of the Sports Law provides: 县级以上地方人民政府应当按照国家有关规定，根据本行政区域经济社会发展水平、人口结构、环境条件以及体育事业发展需要，统筹兼顾，优化配置各级各类体育场地设施，优先保障全民健身体育场地设施的建设和配置。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of planning factors, coordinated optimization and priority guarantees.

## Boundaries proved by the model

- **Article 81**: county-level-or-above local government per state rules ∧ based on economic/social development, population structure, environmental conditions and sports needs ∧ overall planning and balance ∧ optimize allocation of venues/facilities ∧ prioritize national fitness venue construction and allocation.

## Examples and boundaries

- Five-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Relevant state provisions”**: scope of state provisions.
2. **“Priority guarantee”**: quantified requirement of priority.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 81 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.LocalSportsFacilitiesPlanning` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.LocalSportsFacilitiesPlanning.lean --check-downstream` generated 18 candidates (18 valid, 0 invalid), killed 18/18 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
